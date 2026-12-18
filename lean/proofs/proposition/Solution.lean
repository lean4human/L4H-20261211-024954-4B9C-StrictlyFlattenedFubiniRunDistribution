import Mathlib
import Target

private def isLeader {n : ℕ} {α : Type*} [LinearOrder α] (w : Fin n → α) (i : Fin n) : Prop :=
  ∀ p : Fin n, p.val + 1 = i.val → w i ≤ w p

private def isFlat {n : ℕ} {α : Type*} [LinearOrder α] (w : Fin n → α) : Prop :=
  ∀ i j : Fin n, i < j → isLeader w i → isLeader w j → w i < w j

private noncomputable def leaderCount {n : ℕ} {α : Type*} [LinearOrder α] (w : Fin n → α) : ℕ := by
  classical
  exact (Finset.univ.filter (isLeader w)).card

private lemma isLeader_congr {n : ℕ} {α β : Type*} [LinearOrder α] [LinearOrder β]
    {w₁ : Fin n → α} {w₂ : Fin n → β}
    (h : ∀ i j : Fin n, w₁ i < w₁ j ↔ w₂ i < w₂ j) (i : Fin n) :
    isLeader w₁ i ↔ isLeader w₂ i := by
  have hle : ∀ a b : Fin n, w₁ a ≤ w₁ b ↔ w₂ a ≤ w₂ b := fun a b => by
    rw [← not_lt, ← not_lt, h b a]
  constructor
  · intro h1 p hp
    exact (hle i p).mp (h1 p hp)
  · intro h2 p hp
    exact (hle i p).mpr (h2 p hp)

private lemma isFlat_congr {n : ℕ} {α β : Type*} [LinearOrder α] [LinearOrder β]
    {w₁ : Fin n → α} {w₂ : Fin n → β}
    (h : ∀ i j : Fin n, w₁ i < w₁ j ↔ w₂ i < w₂ j) :
    isFlat w₁ ↔ isFlat w₂ := by
  constructor
  · intro hf i j hij hi hj
    exact (h i j).mp (hf i j hij ((isLeader_congr h i).mpr hi) ((isLeader_congr h j).mpr hj))
  · intro hf i j hij hi hj
    exact (h i j).mpr (hf i j hij ((isLeader_congr h i).mp hi) ((isLeader_congr h j).mp hj))

private lemma leaderCount_congr {n : ℕ} {α β : Type*} [LinearOrder α] [LinearOrder β]
    {w₁ : Fin n → α} {w₂ : Fin n → β}
    (h : ∀ i j : Fin n, w₁ i < w₁ j ↔ w₂ i < w₂ j) :
    leaderCount w₁ = leaderCount w₂ := by
  classical
  unfold leaderCount
  congr 1
  ext i
  simp [isLeader_congr h i]

private lemma isLeader_zero {n : ℕ} {α : Type*} [LinearOrder α] (w : Fin n → α) (hn : 0 < n) :
    isLeader w ⟨0, hn⟩ := by
  intro p hp
  dsimp only at hp
  omega

private lemma flat_zero_lt {n : ℕ} {α : Type*} [LinearOrder α]
    (w : Fin n → α) (hn : 0 < n) (hf : isFlat w) :
    ∀ p : Fin n, p ≠ ⟨0, hn⟩ → w ⟨0, hn⟩ < w p := by
  intro p
  induction hval : p.val using Nat.strong_induction_on generalizing p with
  | h m ih =>
    intro hp
    have hm : 0 < m := by
      by_contra h0
      have hm0 : m = 0 := by omega
      apply hp
      ext
      dsimp only
      omega
    by_cases hl : isLeader w p
    · exact hf ⟨0, hn⟩ p (by change 0 < p.val; omega) (isLeader_zero w hn) hl
    · unfold isLeader at hl
      push Not at hl
      rcases hl with ⟨q, hq, hlt⟩
      have hqm : q.val < m := by omega
      by_cases hq0 : q = ⟨0, hn⟩
      · subst hq0
        exact hlt
      · exact lt_trans (ih q.val hqm q rfl hq0) hlt

private noncomputable def toRanking {n r : ℕ} (w : Fin n → Fin (r + 1)) : Fin n → Fin n := by
  classical
  exact fun i =>
    ⟨(Finset.univ.filter fun p : Fin n => w p < w i).card, by
      have hss : (Finset.univ.filter fun p : Fin n => w p < w i) ⊂ Finset.univ := by
        rw [Finset.ssubset_univ_iff]
        intro hEq
        have hi : i ∈ Finset.univ.filter (fun p : Fin n => w p < w i) := by
          rw [hEq]; exact Finset.mem_univ i
        simp at hi
      simpa using Finset.card_lt_card hss⟩

private lemma toRanking_lt_iff {n r : ℕ} (w : Fin n → Fin (r + 1)) (i j : Fin n) :
    toRanking w i < toRanking w j ↔ w i < w j := by
  classical
  have hlt : ∀ a b : Fin n, w a < w b → toRanking w a < toRanking w b := by
    intro a b hab
    change (Finset.univ.filter fun p : Fin n => w p < w a).card <
           (Finset.univ.filter fun p : Fin n => w p < w b).card
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨?_, ?_⟩
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact lt_trans hp hab
    · intro hEq
      have ha : a ∈ Finset.univ.filter (fun p : Fin n => w p < w b) := by
        simp [hab]
      rw [← hEq] at ha
      simp at ha
  constructor
  · intro hij
    rcases lt_trichotomy (w i) (w j) with h | h | h
    · exact h
    · exfalso
      have hEq : toRanking w i = toRanking w j := by
        ext
        simp [toRanking, h]
      exact (ne_of_lt hij) hEq
    · exact absurd (lt_trans hij (hlt j i h)) (lt_irrefl _)
  · exact hlt i j

private lemma toRanking_isRanking {n r : ℕ} (w : Fin n → Fin (r + 1)) :
    strictFubiniIsRanking (toRanking w) := by
  classical
  intro i
  change (Finset.univ.filter fun p : Fin n => w p < w i).card =
         (Finset.univ.filter fun p : Fin n => toRanking w p < toRanking w i).card
  congr 1
  ext p
  simp [toRanking_lt_iff]

private lemma toRanking_eq_iff {n r : ℕ} (w : Fin n → Fin (r + 1)) (i j : Fin n) :
    toRanking w i = toRanking w j ↔ w i = w j := by
  constructor
  · intro h
    rcases lt_trichotomy (w i) (w j) with hlt | heq | hgt
    · exact absurd ((toRanking_lt_iff w i j).mpr hlt) (by rw [h]; exact lt_irrefl _)
    · exact heq
    · exact absurd ((toRanking_lt_iff w j i).mpr hgt) (by rw [h]; exact lt_irrefl _)
  · intro h
    ext
    simp [toRanking, h]

private lemma toRanking_image_card {n r : ℕ} (w : Fin n → Fin (r + 1)) (hsurj : Function.Surjective w) :
    (Finset.univ.image (toRanking w)).card = r + 1 := by
  classical
  have hcard : (Finset.univ.image (toRanking w)).card = (Finset.univ.image w).card := by
    apply Finset.card_bij (fun y hy => w (Classical.choose (Finset.mem_image.mp hy)))
    · intro y hy
      exact Finset.mem_image_of_mem w (Finset.mem_univ _)
    · intro y₁ hy₁ y₂ hy₂ hEq
      have h1 := (Classical.choose_spec (Finset.mem_image.mp hy₁)).2
      have h2 := (Classical.choose_spec (Finset.mem_image.mp hy₂)).2
      rw [← h1, ← h2]
      exact (toRanking_eq_iff w _ _).mpr hEq
    · intro z hz
      rcases Finset.mem_image.mp hz with ⟨i, -, rfl⟩
      refine ⟨toRanking w i, Finset.mem_image_of_mem _ (Finset.mem_univ i), ?_⟩
      have hspec := (Classical.choose_spec (Finset.mem_image.mp (Finset.mem_image_of_mem (toRanking w) (Finset.mem_univ i)))).2
      exact (toRanking_eq_iff w _ _).mp hspec
  rw [hcard]
  have himg : Finset.univ.image w = Finset.univ := by
    ext z
    simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
    exact hsurj z
  rw [himg, Finset.card_univ, Fintype.card_fin]

private lemma toRanking_inj_of_surj {n r : ℕ} {w₁ w₂ : Fin n → Fin (r + 1)}
    (hs1 : Function.Surjective w₁) (hs2 : Function.Surjective w₂)
    (hEq : toRanking w₁ = toRanking w₂) : w₁ = w₂ := by
  classical
  have hlt : ∀ i j : Fin n, w₁ i < w₁ j ↔ w₂ i < w₂ j := by
    intro i j
    rw [← toRanking_lt_iff w₁ i j, hEq, toRanking_lt_iff w₂ i j]
  funext i
  have hval : ∀ (w : Fin n → Fin (r + 1)),
      ∀ a : Fin n, (w a).val = (Finset.univ.filter fun y : Fin (r + 1) => y < w a).card := by
    intro w a
    have hset : (Finset.univ.filter fun y : Fin (r + 1) => y < w a) =
        (Finset.range (w a).val).attach.image (fun x => ⟨x.1, lt_trans (Finset.mem_range.mp x.2) (w a).2⟩) := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_attach, true_and]
      constructor
      · intro hy
        exact ⟨⟨y.val, Finset.mem_range.mpr hy⟩, Fin.ext rfl⟩
      · rintro ⟨⟨m, hm⟩, rfl⟩
        exact Finset.mem_range.mp hm
    rw [hset, Finset.card_image_of_injective]
    · simp
    · intro x y hxy
      exact Subtype.ext (congrArg Fin.val hxy)
  ext
  rw [hval w₁ i, hval w₂ i]
  have hcard1 : (Finset.univ.filter fun y : Fin (r + 1) => y < w₁ i).card =
      ((Finset.univ.filter fun p : Fin n => w₁ p < w₁ i).image w₁).card := by
    congr 1
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hy
      rcases hs1 y with ⟨p, rfl⟩
      exact ⟨p, hy, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact hp
  have hcard2 : (Finset.univ.filter fun y : Fin (r + 1) => y < w₂ i).card =
      ((Finset.univ.filter fun p : Fin n => w₂ p < w₂ i).image w₂).card := by
    congr 1
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hy
      rcases hs2 y with ⟨p, rfl⟩
      exact ⟨p, hy, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact hp
  rw [hcard1, hcard2]
  have hfilt : (Finset.univ.filter fun p : Fin n => w₁ p < w₁ i) =
      (Finset.univ.filter fun p : Fin n => w₂ p < w₂ i) := by
    ext p
    simp [hlt p i]
  rw [hfilt]
  apply Finset.card_bij (fun y hy => w₂ (Classical.choose (Finset.mem_image.mp hy)))
  · intro y hy
    exact Finset.mem_image_of_mem w₂ (Classical.choose_spec (Finset.mem_image.mp hy)).1
  · intro y₁ hy₁ y₂ hy₂ hEq2
    have h1 := (Classical.choose_spec (Finset.mem_image.mp hy₁)).2
    have h2 := (Classical.choose_spec (Finset.mem_image.mp hy₂)).2
    rw [← h1, ← h2]
    have htr : toRanking w₂ (Classical.choose (Finset.mem_image.mp hy₁)) =
        toRanking w₂ (Classical.choose (Finset.mem_image.mp hy₂)) :=
      (toRanking_eq_iff w₂ _ _).mpr hEq2
    rw [← hEq] at htr
    exact (toRanking_eq_iff w₁ _ _).mp htr
  · intro z hz
    rcases Finset.mem_image.mp hz with ⟨p, hp, rfl⟩
    refine ⟨w₁ p, Finset.mem_image_of_mem w₁ hp, ?_⟩
    have hspec := (Classical.choose_spec (Finset.mem_image.mp (Finset.mem_image_of_mem w₁ hp))).2
    have htr : toRanking w₁ (Classical.choose (Finset.mem_image.mp (Finset.mem_image_of_mem w₁ hp))) =
        toRanking w₁ p := (toRanking_eq_iff w₁ _ _).mpr hspec
    rw [hEq] at htr
    exact (toRanking_eq_iff w₂ _ _).mp htr

private noncomputable def surjFlatWords (n r k : ℕ) : Finset (Fin n → Fin (r + 1)) := by
  classical
  exact Finset.univ.filter fun w =>
    Function.Surjective w ∧ isFlat w ∧ leaderCount w = k

private lemma strictFubiniRunCount_eq_sum_surj (n k : ℕ) (hn : 1 ≤ n) :
    strictFubiniRunCount n k = ∑ r ∈ Finset.range n, (surjFlatWords n r k).card := by
  classical
  have hsigma :
      ∑ r ∈ Finset.range n, (surjFlatWords n r k).card =
      ((Finset.range n).sigma (fun r => surjFlatWords n r k)).card := by
    rw [Finset.card_sigma]
  rw [hsigma]
  unfold strictFubiniRunCount
  symm
  apply Finset.card_bij (fun x _ => toRanking x.2)
  · intro x hx
    simp only [Finset.mem_sigma, Finset.mem_range, surjFlatWords, Finset.mem_filter,
      Finset.mem_univ, true_and] at hx
    rcases hx with ⟨-, -, hflat, hcnt⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨toRanking_isRanking x.2, ?_, ?_⟩
    · exact (isFlat_congr (toRanking_lt_iff x.2)).mpr hflat
    · exact (leaderCount_congr (toRanking_lt_iff x.2)).trans hcnt
  · intro x₁ hx₁ x₂ hx₂ hEq
    simp only [Finset.mem_sigma, Finset.mem_range, surjFlatWords, Finset.mem_filter,
      Finset.mem_univ, true_and] at hx₁ hx₂
    have hr : x₁.1 = x₂.1 := by
      have h1 := toRanking_image_card x₁.2 hx₁.2.1
      have h2 := toRanking_image_card x₂.2 hx₂.2.1
      rw [hEq] at h1
      omega
    rcases x₁ with ⟨r₁, w₁⟩
    rcases x₂ with ⟨r₂, w₂⟩
    dsimp only at hr hEq hx₁ hx₂
    subst hr
    congr 1
    exact toRanking_inj_of_surj hx₁.2.1 hx₂.2.1 hEq
  · intro ranking hrank
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hrank
    rcases hrank with ⟨hisr, hflat, hcnt⟩
    set S : Finset (Fin n) := Finset.univ.image ranking
    have hSne : S.Nonempty := ⟨ranking ⟨0, hn⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
    have hScard_pos : 1 ≤ S.card := Finset.one_le_card.mpr hSne
    have hScard_le : S.card ≤ n := by
      calc S.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ S
        _ = n := by simp
    set r : ℕ := S.card - 1
    have hr_lt : r < n := by omega
    have hr_eq : S.card = r + 1 := by omega
    let e : Fin (r + 1) ≃o S := S.orderIsoOfFin hr_eq
    let w : Fin n → Fin (r + 1) := fun i =>
      e.symm ⟨ranking i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
    have hw_lt : ∀ i j : Fin n, w i < w j ↔ ranking i < ranking j := by
      intro i j
      change e.symm ⟨ranking i, _⟩ < e.symm ⟨ranking j, _⟩ ↔ ranking i < ranking j
      rw [OrderIso.lt_iff_lt]
      rfl
    have hw_surj : Function.Surjective w := by
      intro y
      have hmem : (e y).1 ∈ S := (e y).2
      rcases Finset.mem_image.mp hmem with ⟨i, -, hi⟩
      refine ⟨i, ?_⟩
      change e.symm ⟨ranking i, _⟩ = y
      apply e.injective
      rw [OrderIso.apply_symm_apply]
      exact Subtype.ext hi
    have hto : toRanking w = ranking := by
      funext i
      ext
      rw [hisr i]
      change (Finset.univ.filter fun p : Fin n => w p < w i).card =
             (Finset.univ.filter fun p : Fin n => ranking p < ranking i).card
      congr 1
      ext p
      simp [hw_lt p i]
    refine ⟨⟨r, w⟩, ?_, hto⟩
    simp only [Finset.mem_sigma, Finset.mem_range, surjFlatWords, Finset.mem_filter,
      Finset.mem_univ, true_and]
    refine ⟨hr_lt, hw_surj, ?_, ?_⟩
    · exact (isFlat_congr hw_lt).mpr hflat
    · exact (leaderCount_congr hw_lt).trans hcnt

private noncomputable def zeroFlatWords (n j k : ℕ) (hn : 1 ≤ n) : Finset (Fin n → Fin (j + 1)) := by
  classical
  exact Finset.univ.filter fun w =>
    w ⟨0, hn⟩ = 0 ∧ isFlat w ∧ leaderCount w = k

private lemma surj_flat_zero {n r : ℕ} (hn : 1 ≤ n) {w : Fin n → Fin (r + 1)}
    (hs : Function.Surjective w) (hf : isFlat w) : w ⟨0, hn⟩ = 0 := by
  rcases hs 0 with ⟨p, hp⟩
  by_cases h0 : p = ⟨0, hn⟩
  · subst h0; exact hp
  · exfalso
    have hlt := flat_zero_lt w hn hf p h0
    rw [hp] at hlt
    exact Nat.not_lt_zero _ hlt

private lemma sum_powerset_neg_one_pow {α : Type*} [DecidableEq α] (A : Finset α) :
    ∑ D ∈ A.powerset, (-1 : ℤ) ^ (A.card - D.card) = if A = ∅ then 1 else 0 := by
  by_cases hA : A = ∅
  · subst hA; simp
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hA)]
    have hcard : 0 < A.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hA)
    have hprod : ∑ D ∈ A.powerset, ((-1 : ℤ) ^ (A.card - D.card)) =
        ∏ _x ∈ A, ((1 : ℤ) + (-1 : ℤ)) := by
      rw [Finset.prod_add]
      apply Finset.sum_congr rfl
      intro D hD
      have hsub : D ⊆ A := Finset.mem_powerset.mp hD
      simp only [Finset.prod_const_one, one_mul, Finset.prod_const]
      rw [Finset.card_sdiff_of_subset hsub]
    rw [hprod]
    simp [Finset.prod_const, hcard.ne']

private lemma surjFlatWords_incl_excl (n r k : ℕ) (hn : 1 ≤ n) :
    ((surjFlatWords n r k).card : ℤ) =
    ∑ j ∈ Finset.range (r + 1),
      (-1 : ℤ) ^ (r - j) * (Nat.choose r j : ℤ) * ((zeroFlatWords n j k hn).card : ℤ) := by
  classical
  let subWords : Finset (Fin r) → Finset (Fin n → Fin (r + 1)) := fun S =>
    (zeroFlatWords n r k hn).filter fun w =>
      ∀ p : Fin n, p ≠ ⟨0, hn⟩ → ∃ x ∈ S, w p = x.succ
  let eqWords : Finset (Fin r) → Finset (Fin n → Fin (r + 1)) := fun S =>
    (zeroFlatWords n r k hn).filter fun w =>
      ∀ x : Fin r, x ∈ S ↔ ∃ p : Fin n, p ≠ ⟨0, hn⟩ ∧ w p = x.succ
  have heq_univ : eqWords Finset.univ = surjFlatWords n r k := by
    ext w
    simp only [eqWords, zeroFlatWords, surjFlatWords, Finset.mem_filter, Finset.mem_univ,
      true_and, true_iff]
    constructor
    · rintro ⟨⟨hw0, hflat, hcnt⟩, hall⟩
      refine ⟨?_, hflat, hcnt⟩
      intro y
      refine Fin.cases ?_ ?_ y
      · exact ⟨⟨0, hn⟩, hw0⟩
      · intro x
        rcases hall x with ⟨p, -, hp⟩
        exact ⟨p, hp⟩
    · rintro ⟨hsurj, hflat, hcnt⟩
      have hw0 := surj_flat_zero hn hsurj hflat
      refine ⟨⟨hw0, hflat, hcnt⟩, ?_⟩
      intro x
      rcases hsurj x.succ with ⟨p, hp⟩
      refine ⟨p, ?_, hp⟩
      intro hp0
      subst hp0
      rw [hw0] at hp
      exact Fin.succ_ne_zero x hp.symm
  have hsub_sum : ∀ S : Finset (Fin r),
      ((subWords S).card : ℤ) = ∑ T ∈ S.powerset, ((eqWords T).card : ℤ) := by
    intro S
    norm_cast
    have hfib := Finset.card_eq_sum_card_fiberwise
      (f := fun (w : Fin n → Fin (r + 1)) =>
        Finset.univ.filter fun x : Fin r => ∃ p : Fin n, p ≠ ⟨0, hn⟩ ∧ w p = x.succ)
      (s := subWords S) (t := S.powerset)
      (by
        intro w hw
        simp only [Finset.mem_coe, subWords, Finset.mem_filter] at hw
        simp only [Finset.mem_coe, Finset.mem_powerset]
        intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        rcases hx with ⟨p, hp0, hwp⟩
        rcases hw.2 p hp0 with ⟨y, hyS, hwy⟩
        have hxy : x = y := Fin.succ_injective _ (hwp.symm.trans hwy)
        rwa [hxy])
    rw [hfib]
    apply Finset.sum_congr rfl
    intro T hT
    congr 1
    ext w
    simp only [Finset.mem_filter, subWords, eqWords]
    constructor
    · rintro ⟨⟨hwz, -⟩, hTeq⟩
      refine ⟨hwz, ?_⟩
      intro x
      rw [← hTeq]
      simp
    · rintro ⟨hwz, hTeq⟩
      have hwz' := hwz
      simp only [zeroFlatWords, Finset.mem_filter, Finset.mem_univ, true_and] at hwz'
      refine ⟨⟨hwz, ?_⟩, ?_⟩
      · intro p hp0
        have hlt : (0 : Fin (r + 1)) < w p := by
          have := flat_zero_lt w hn hwz'.2.1 p hp0
          rwa [hwz'.1] at this
        let x : Fin r := ⟨(w p).val - 1, by omega⟩
        have hxs : w p = x.succ := by
          ext
          simp only [x, Fin.val_succ]
          have : 0 < (w p).val := hlt
          omega
        have hxT : x ∈ T := (hTeq x).mpr ⟨p, hp0, hxs⟩
        exact ⟨x, Finset.mem_powerset.mp hT hxT, hxs⟩
      · ext x
        simp [hTeq x]
  have hsub_card : ∀ S : Finset (Fin r),
      (subWords S).card = (zeroFlatWords n S.card k hn).card := by
    intro S
    let e : Fin S.card ≃o S := S.orderIsoOfFin rfl
    let emb : Fin (S.card + 1) → Fin (r + 1) :=
      Fin.cases 0 (fun i => (e i).1.succ)
    have hemb_lt : ∀ a b : Fin (S.card + 1), emb a < emb b ↔ a < b := by
      intro a b
      refine Fin.cases ?_ ?_ a <;> refine Fin.cases ?_ ?_ b
      · simp [emb]
      · intro j; simp [emb]
      · intro i; simp [emb, Fin.succ_pos]
      · intro i j
        simp only [emb, Fin.cases_succ, Fin.succ_lt_succ_iff]
        exact e.lt_iff_lt
    symm
    apply Finset.card_bij (fun w _ => fun p => emb (w p))
    · intro w hw
      simp only [zeroFlatWords, Finset.mem_filter, Finset.mem_univ, true_and] at hw
      simp only [subWords, zeroFlatWords, Finset.mem_filter, Finset.mem_univ, true_and]
      have hlt : ∀ p q : Fin n, emb (w p) < emb (w q) ↔ w p < w q := fun p q => hemb_lt _ _
      refine ⟨⟨?_, (isFlat_congr hlt).mpr hw.2.1, (leaderCount_congr hlt).trans hw.2.2⟩, ?_⟩
      · rw [hw.1]; rfl
      · intro p hp0
        have hpos : (0 : Fin (S.card + 1)) < w p := by
          have := flat_zero_lt w hn hw.2.1 p hp0
          rwa [hw.1] at this
        let idx : Fin S.card := ⟨(w p).val - 1, by omega⟩
        have hidx : w p = idx.succ := by
          ext; simp only [idx, Fin.val_succ]; have : 0 < (w p).val := hpos; omega
        refine ⟨(e idx).1, (e idx).2, ?_⟩
        rw [hidx]
        rfl
    · intro w₁ _ w₂ _ hEq
      funext p
      have hp : emb (w₁ p) = emb (w₂ p) := congrFun hEq p
      rcases lt_trichotomy (w₁ p) (w₂ p) with h | h | h
      · exact absurd ((hemb_lt _ _).mpr h) (by rw [hp]; exact lt_irrefl _)
      · exact h
      · exact absurd ((hemb_lt _ _).mpr h) (by rw [hp]; exact lt_irrefl _)
    · intro w hw
      simp only [subWords, zeroFlatWords, Finset.mem_filter, Finset.mem_univ, true_and] at hw
      rcases hw with ⟨⟨hw0, hflat, hcnt⟩, hmemS⟩
      let w' : Fin n → Fin (S.card + 1) := fun p =>
        if hp0 : p = ⟨0, hn⟩ then 0
        else (e.symm ⟨Classical.choose (hmemS p hp0), (Classical.choose_spec (hmemS p hp0)).1⟩).succ
      have hw'_eq : ∀ p : Fin n, emb (w' p) = w p := by
        intro p
        by_cases hp0 : p = ⟨0, hn⟩
        · simp [w', hp0, emb, hw0]
        · simp only [w', hp0, ↓reduceDIte, emb, Fin.cases_succ]
          have hspec := (Classical.choose_spec (hmemS p hp0)).2
          rw [OrderIso.apply_symm_apply]
          exact hspec.symm
      have hlt : ∀ p q : Fin n, w' p < w' q ↔ w p < w q := by
        intro p q
        rw [← hemb_lt, hw'_eq p, hw'_eq q]
      refine ⟨w', ?_, funext hw'_eq⟩
      simp only [zeroFlatWords, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨by simp [w'], (isFlat_congr hlt).mpr hflat, (leaderCount_congr hlt).trans hcnt⟩
  have hmob :
      ∑ S : Finset (Fin r), (-1 : ℤ) ^ (r - S.card) * ((subWords S).card : ℤ) =
      ((eqWords Finset.univ).card : ℤ) := by
    calc ∑ S : Finset (Fin r), (-1 : ℤ) ^ (r - S.card) * ((subWords S).card : ℤ)
        = ∑ S : Finset (Fin r), ∑ T ∈ S.powerset, (-1 : ℤ) ^ (r - S.card) * ((eqWords T).card : ℤ) := by
          apply Finset.sum_congr rfl
          intro S _
          rw [hsub_sum S, Finset.mul_sum]
      _ = ∑ T : Finset (Fin r), ((eqWords T).card : ℤ) *
            ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin r) => T ⊆ S), (-1 : ℤ) ^ (r - S.card) := by
          have hrewrite :
              ∀ S : Finset (Fin r),
              ∑ T ∈ S.powerset, (-1 : ℤ) ^ (r - S.card) * ((eqWords T).card : ℤ) =
              ∑ T : Finset (Fin r), if T ⊆ S then (-1 : ℤ) ^ (r - S.card) * ((eqWords T).card : ℤ) else 0 := by
            intro S
            rw [← Finset.sum_filter]
            apply Finset.sum_congr _ (fun _ _ => rfl)
            ext T
            simp
          simp_rw [hrewrite]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro T _
          rw [Finset.mul_sum, ← Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro S _
          ring
      _ = ∑ T : Finset (Fin r), ((eqWords T).card : ℤ) * (if T = Finset.univ then 1 else 0) := by
          apply Finset.sum_congr rfl
          intro T _
          congr 1
          have hbij :
              ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin r) => T ⊆ S), (-1 : ℤ) ^ (r - S.card) =
              ∑ D ∈ (Finset.univ \ T).powerset, (-1 : ℤ) ^ ((Finset.univ \ T).card - D.card) := by
            symm
            apply Finset.sum_bij (fun D _ => T ∪ D)
            · intro D _
              simp [Finset.subset_union_left]
            · intro D₁ hD₁ D₂ hD₂ hEq
              have hd1 : Disjoint T D₁ :=
                Finset.disjoint_sdiff.mono_right (Finset.mem_powerset.mp hD₁)
              have hd2 : Disjoint T D₂ :=
                Finset.disjoint_sdiff.mono_right (Finset.mem_powerset.mp hD₂)
              ext x
              have hx := Finset.ext_iff.mp hEq x
              simp only [Finset.mem_union] at hx
              constructor
              · intro hx1
                have hnotT : x ∉ T := Finset.disjoint_right.mp hd1 hx1
                exact (hx.mp (Or.inr hx1)).resolve_left hnotT
              · intro hx2
                have hnotT : x ∉ T := Finset.disjoint_right.mp hd2 hx2
                exact (hx.mpr (Or.inr hx2)).resolve_left hnotT
            · intro S hS
              have hTS : T ⊆ S := (Finset.mem_filter.mp hS).2
              refine ⟨S \ T, Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff (Finset.subset_univ S) subset_rfl), ?_⟩
              exact Finset.union_sdiff_of_subset hTS
            · intro D hD
              have hd : Disjoint T D :=
                Finset.disjoint_sdiff.mono_right (Finset.mem_powerset.mp hD)
              rw [Finset.card_union_of_disjoint hd, Finset.card_sdiff_of_subset (Finset.subset_univ T)]
              simp only [Finset.card_univ, Fintype.card_fin]
              congr 1
              omega
          rw [hbij, sum_powerset_neg_one_pow]
          have hiff : (Finset.univ \ T = ∅) ↔ T = Finset.univ := by
            rw [Finset.sdiff_eq_empty_iff_subset, Finset.univ_subset_iff]
          simp [hiff]
      _ = ((eqWords Finset.univ).card : ℤ) := by
          simp
  rw [← heq_univ, ← hmob]
  have hgroup :
      ∑ S : Finset (Fin r), (-1 : ℤ) ^ (r - S.card) * ((subWords S).card : ℤ) =
      ∑ j ∈ Finset.range (r + 1),
        ∑ S ∈ (Finset.univ : Finset (Fin r)).powersetCard j,
          (-1 : ℤ) ^ (r - j) * ((zeroFlatWords n j k hn).card : ℤ) := by
    have hfib := Finset.sum_fiberwise_of_maps_to
      (g := fun S : Finset (Fin r) => S.card)
      (s := (Finset.univ : Finset (Finset (Fin r))))
      (t := Finset.range (r + 1))
      (f := fun S : Finset (Fin r) => (-1 : ℤ) ^ (r - S.card) * ((subWords S).card : ℤ))
      (by
        intro S _
        rw [Finset.mem_range]
        have : S.card ≤ r := by simpa using Finset.card_le_univ S
        omega)
    rw [← hfib]
    apply Finset.sum_congr rfl
    intro j _
    have hset : (Finset.univ.filter fun S : Finset (Fin r) => S.card = j) =
        (Finset.univ : Finset (Fin r)).powersetCard j := by
      ext S
      simp [Finset.mem_powersetCard]
    rw [hset]
    apply Finset.sum_congr rfl
    intro S hS
    have hj : S.card = j := (Finset.mem_powersetCard.mp hS).2
    rw [hsub_card S, hj]
  rw [hgroup]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_const, Finset.card_powersetCard]
  simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

private abbrev TailSet (j : ℕ) (c : Fin j) :=
  { S : Finset (Fin j) // S.Nonempty ∧ ∀ x ∈ S, c ≤ x }

private abbrev FlatChoice (j : ℕ) (c : Fin j) := Bool ⊕ TailSet j c

private abbrev FlatCode (j : ℕ) := ∀ c : Fin j, FlatChoice j c

private def choiceWeightX {j : ℕ} {c : Fin j} : FlatChoice j c → ℕ
  | Sum.inl false => 0
  | Sum.inl true  => 1
  | Sum.inr S     => 1 + S.1.card

private def choiceWeightY {j : ℕ} {c : Fin j} : FlatChoice j c → ℕ
  | Sum.inl _ => 0
  | Sum.inr _ => 1

private def totalX {j : ℕ} (f : FlatCode j) : ℕ :=
  ∑ c : Fin j, choiceWeightX (f c)

private def totalY {j : ℕ} (f : FlatCode j) : ℕ :=
  ∑ c : Fin j, choiceWeightY (f c)

private lemma sum_powerset_nonempty_X_pow {α : Type*} [DecidableEq α] (B : Finset α) :
    ∑ S ∈ B.powerset.erase ∅, (Polynomial.X : Polynomial (Polynomial ℤ)) ^ S.card =
    (1 + Polynomial.X) ^ B.card - 1 := by
  have hfull : ∑ S ∈ B.powerset, (Polynomial.X : Polynomial (Polynomial ℤ)) ^ S.card =
      (1 + Polynomial.X) ^ B.card := by
    have hprod : (1 + Polynomial.X : Polynomial (Polynomial ℤ)) ^ B.card =
        ∏ _x ∈ B, (Polynomial.X + 1) := by
      rw [Finset.prod_const, add_comm]
    rw [hprod, Finset.prod_add]
    apply Finset.sum_congr rfl
    intro S _
    simp
  have hmem : (∅ : Finset α) ∈ B.powerset := Finset.empty_mem_powerset B
  have hsplit := Finset.add_sum_erase B.powerset
    (fun S => (Polynomial.X : Polynomial (Polynomial ℤ)) ^ S.card) hmem
  simp only [Finset.card_empty, pow_zero] at hsplit
  rw [hfull] at hsplit
  exact eq_sub_of_add_eq' hsplit

private lemma choice_gf {j : ℕ} (c : Fin j) :
    ∑ ch : FlatChoice j c,
      (Polynomial.X : Polynomial (Polynomial ℤ)) ^ (choiceWeightX ch) *
      (Polynomial.C (Polynomial.X : Polynomial ℤ)) ^ (choiceWeightY ch) =
    1 + Polynomial.X *
      (1 + Polynomial.C (Polynomial.X : Polynomial ℤ) *
        ((1 + Polynomial.X) ^ (j - c.val) - 1)) := by
  classical
  rw [Fintype.sum_sum_type, Fintype.sum_bool]
  simp only [choiceWeightX, choiceWeightY, pow_zero, pow_one, mul_one]
  let B : Finset (Fin j) := Finset.univ.filter (fun x : Fin j => c ≤ x)
  have hBcard : B.card = j - c.val := by
    have hbij : B = (Finset.Ico c.val j).attach.image
        (fun x => ⟨x.1, (Finset.mem_Ico.mp x.2).2⟩) := by
      ext x
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_attach, true_and]
      constructor
      · intro hx
        exact ⟨⟨x.val, Finset.mem_Ico.mpr ⟨hx, x.2⟩⟩, Fin.ext rfl⟩
      · rintro ⟨⟨m, hm⟩, rfl⟩
        exact (Finset.mem_Ico.mp hm).1
    rw [hbij, Finset.card_image_of_injective]
    · simp [Nat.card_Ico]
    · intro x y hxy
      exact Subtype.ext (congrArg Fin.val hxy)
  have hsum_inr :
      ∑ S : TailSet j c,
        (Polynomial.X : Polynomial (Polynomial ℤ)) ^ (1 + S.1.card) *
        Polynomial.C (Polynomial.X : Polynomial ℤ) =
      Polynomial.X * Polynomial.C (Polynomial.X : Polynomial ℤ) *
        ((1 + Polynomial.X) ^ B.card - 1) := by
    rw [← sum_powerset_nonempty_X_pow B, Finset.mul_sum]
    apply Finset.sum_bij (fun (S : TailSet j c) _ => S.1)
    · intro S _
      rw [Finset.mem_erase, Finset.mem_powerset]
      refine ⟨Finset.nonempty_iff_ne_empty.mp S.2.1, ?_⟩
      intro x hx
      simp [B, S.2.2 x hx]
    · intro S₁ _ S₂ _ hEq
      exact Subtype.ext hEq
    · intro S hS
      rw [Finset.mem_erase, Finset.mem_powerset] at hS
      refine ⟨⟨S, Finset.nonempty_iff_ne_empty.mpr hS.1, fun x hx => ?_⟩, Finset.mem_univ _, rfl⟩
      exact (Finset.mem_filter.mp (hS.2 hx)).2
    · intro S _
      rw [pow_add, pow_one]
      ring
  rw [hsum_inr, hBcard]
  ring

private lemma strictFubiniRankPoly_eq_sum_code (j : ℕ) :
    strictFubiniRankPoly j =
    ∑ f : FlatCode j,
      (Polynomial.X : Polynomial (Polynomial ℤ)) ^ (totalX f) *
      (Polynomial.C (Polynomial.X : Polynomial ℤ)) ^ (totalY f) := by
  classical
  unfold strictFubiniRankPoly
  have hrev :
      ∏ i ∈ Finset.range j,
        (1 + Polynomial.X *
          (1 + Polynomial.C (Polynomial.X : Polynomial ℤ) *
            ((1 + Polynomial.X) ^ (i + 1) - 1))) =
      ∏ c : Fin j,
        (1 + Polynomial.X *
          (1 + Polynomial.C (Polynomial.X : Polynomial ℤ) *
            ((1 + Polynomial.X) ^ (j - c.val) - 1))) := by
    rw [← Fin.prod_univ_eq_prod_range]
    apply Fintype.prod_equiv (Equiv.ofBijective Fin.rev ⟨Fin.rev_injective, Fin.rev_surjective⟩)
    intro i
    change 1 + Polynomial.X * (1 + Polynomial.C (Polynomial.X : Polynomial ℤ) *
      ((1 + Polynomial.X) ^ (i.val + 1) - 1)) =
      1 + Polynomial.X * (1 + Polynomial.C (Polynomial.X : Polynomial ℤ) *
      ((1 + Polynomial.X) ^ (j - (Fin.rev i).val) - 1))
    rw [Fin.val_rev]
    have hhi : i.val < j := i.2
    have heq : j - (j - (i.val + 1)) = i.val + 1 := by omega
    rw [heq]
  rw [hrev]
  simp_rw [← choice_gf]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro f _
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum]
  rfl

private lemma poly_coeff_eq_code_card (j m l : ℕ) :
    ((strictFubiniRankPoly j).coeff m).coeff l =
    ((Finset.univ.filter fun f : FlatCode j => totalX f = m ∧ totalY f = l).card : ℤ) := by
  classical
  rw [strictFubiniRankPoly_eq_sum_code j, Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff]
  have hterm : ∀ f : FlatCode j,
      (((Polynomial.X : Polynomial (Polynomial ℤ)) ^ (totalX f) *
        (Polynomial.C (Polynomial.X : Polynomial ℤ)) ^ (totalY f)).coeff m).coeff l =
      if totalX f = m ∧ totalY f = l then 1 else 0 := by
    intro f
    rw [← Polynomial.C_pow, mul_comm, Polynomial.coeff_C_mul_X_pow]
    by_cases hx : totalX f = m
    · subst hx
      simp only [↓reduceIte, true_and, Polynomial.coeff_X_pow]
      by_cases hy : totalY f = l
      · simp [hy]
      · simp [hy, Ne.symm hy]
    · have hx' : m ≠ totalX f := Ne.symm hx
      simp [hx, hx']
  simp_rw [hterm]
  rw [Finset.sum_boole]

private def splitRuns {α : Type*} [LinearOrder α] : List α → List (List α)
  | [] => []
  | a :: t =>
    match splitRuns t with
    | [] => [[a]]
    | [] :: _ => [[a]]
    | (b :: bs) :: rs => if a < b then (a :: b :: bs) :: rs else [a] :: (b :: bs) :: rs

private lemma splitRuns_mem_ne_nil {α : Type*} [LinearOrder α] (L : List α) :
    ∀ R ∈ splitRuns L, R ≠ [] := by
  induction L with
  | nil => intro R hR; simp [splitRuns] at hR
  | cons a t ih =>
    intro R hR
    unfold splitRuns at hR
    cases h : splitRuns t with
    | nil => rw [h] at hR; simp at hR; subst hR; simp
    | cons r rs =>
      rw [h] at hR
      cases r with
      | nil => simp at hR; subst hR; simp
      | cons b bs =>
        dsimp only at hR
        by_cases hab : a < b
        · simp only [hab, ↓reduceIte] at hR
          rcases List.mem_cons.mp hR with rfl | hR
          · simp
          · exact ih R (by rw [h]; exact List.mem_cons_of_mem _ hR)
        · simp only [hab, ↓reduceIte] at hR
          rcases List.mem_cons.mp hR with rfl | hR
          · simp
          · exact ih R (by rw [h]; exact hR)

private lemma splitRuns_flatten {α : Type*} [LinearOrder α] (L : List α) :
    (splitRuns L).flatten = L := by
  induction L with
  | nil => rfl
  | cons a t ih =>
    unfold splitRuns
    cases h : splitRuns t with
    | nil =>
      rw [h] at ih
      simp only [List.flatten_nil] at ih
      subst ih
      simp
    | cons r rs =>
      cases r with
      | nil =>
        exact absurd rfl (splitRuns_mem_ne_nil t [] (by rw [h]; exact List.mem_cons_self ..))
      | cons b bs =>
        rw [h] at ih
        simp only [List.flatten_cons] at ih
        dsimp only
        by_cases hab : a < b
        · simp only [hab, ↓reduceIte]; simp [ih]
        · simp only [hab, ↓reduceIte]; simp [ih]

private lemma splitRuns_mem_pairwise {α : Type*} [LinearOrder α] (L : List α) :
    ∀ R ∈ splitRuns L, R.Pairwise (· < ·) := by
  induction L with
  | nil => intro R hR; simp [splitRuns] at hR
  | cons a t ih =>
    intro R hR
    unfold splitRuns at hR
    cases h : splitRuns t with
    | nil => rw [h] at hR; simp at hR; subst hR; simp
    | cons r rs =>
      rw [h] at hR
      cases r with
      | nil => simp at hR; subst hR; simp
      | cons b bs =>
        have hbb : (b :: bs).Pairwise (· < ·) :=
          ih (b :: bs) (by rw [h]; exact List.mem_cons_self ..)
        dsimp only at hR
        by_cases hab : a < b
        · simp only [hab, ↓reduceIte] at hR
          rcases List.mem_cons.mp hR with rfl | hR
          · rw [List.pairwise_cons]
            refine ⟨?_, hbb⟩
            intro x hx
            rcases List.mem_cons.mp hx with rfl | hx
            · exact hab
            · exact lt_trans hab ((List.pairwise_cons.mp hbb).1 x hx)
          · exact ih R (by rw [h]; exact List.mem_cons_of_mem _ hR)
        · simp only [hab, ↓reduceIte] at hR
          rcases List.mem_cons.mp hR with rfl | hR
          · simp
          · exact ih R (by rw [h]; exact hR)

private def isRunDecomp {α : Type*} [LinearOrder α] : List (List α) → Prop
  | [] => True
  | [r] => r ≠ [] ∧ r.Pairwise (· < ·)
  | r₁ :: r₂ :: rs =>
    ∃ (h1 : r₁ ≠ []) (h2 : r₂ ≠ []),
      r₁.Pairwise (· < ·) ∧ r₂.head h2 ≤ r₁.getLast h1 ∧ isRunDecomp (r₂ :: rs)

private lemma splitRuns_isRunDecomp {α : Type*} [LinearOrder α] (L : List α) :
    isRunDecomp (splitRuns L) := by
  induction L with
  | nil => trivial
  | cons a t ih =>
    unfold splitRuns
    cases h : splitRuns t with
    | nil => simp [isRunDecomp]
    | cons r rs =>
      rw [h] at ih
      cases r with
      | nil =>
        exact absurd rfl (splitRuns_mem_ne_nil t [] (by rw [h]; exact List.mem_cons_self ..))
      | cons b bs =>
        have hbb : (b :: bs).Pairwise (· < ·) :=
          splitRuns_mem_pairwise t (b :: bs) (by rw [h]; exact List.mem_cons_self ..)
        dsimp only
        by_cases hab : a < b
        · simp only [hab, ↓reduceIte]
          cases rs with
          | nil =>
            refine ⟨by simp, ?_⟩
            rw [List.pairwise_cons]
            refine ⟨?_, hbb⟩
            intro x hx
            rcases List.mem_cons.mp hx with rfl | hx
            · exact hab
            · exact lt_trans hab ((List.pairwise_cons.mp hbb).1 x hx)
          | cons r₂ rs' =>
            rcases ih with ⟨h1, h2, -, hlast, hrest⟩
            refine ⟨by simp, h2, ?_, ?_, hrest⟩
            · rw [List.pairwise_cons]
              refine ⟨?_, hbb⟩
              intro x hx
              rcases List.mem_cons.mp hx with rfl | hx
              · exact hab
              · exact lt_trans hab ((List.pairwise_cons.mp hbb).1 x hx)
            · simpa [List.getLast_cons h1] using hlast
        · simp only [hab, ↓reduceIte]
          refine ⟨by simp, by simp, by simp, not_lt.mp hab, ih⟩

private lemma splitRuns_flatten_eq {α : Type*} [LinearOrder α] (runs : List (List α))
    (hdec : isRunDecomp runs) : splitRuns runs.flatten = runs := by
  induction hlen : runs.flatten.length using Nat.strong_induction_on generalizing runs with
  | h m ih =>
    cases runs with
    | nil => rfl
    | cons r rs =>
      cases r with
      | nil =>
        cases rs with
        | nil => exact absurd rfl hdec.1
        | cons r₂ rs' => exact absurd rfl hdec.1
      | cons a as =>
        cases as with
        | nil =>
          cases rs with
          | nil => rfl
          | cons r₂ rs' =>
            rcases hdec with ⟨h1, h2, -, hlast, hrest⟩
            have hlt : (r₂ :: rs').flatten.length < m := by
              rw [← hlen]; simp
            have ih' := ih _ hlt (r₂ :: rs') hrest rfl
            change splitRuns (a :: (r₂ :: rs').flatten) = [a] :: r₂ :: rs'
            unfold splitRuns
            rw [ih']
            cases r₂ with
            | nil => exact absurd rfl h2
            | cons b bs =>
              simp only [List.head_cons, List.getLast_singleton] at hlast
              simp [not_lt.mpr hlast]
        | cons b bs =>
          have hpw : (a :: b :: bs).Pairwise (· < ·) := by
            cases rs with
            | nil => exact hdec.2
            | cons r₂ rs' => exact hdec.2.2.1
          have hab : a < b := (List.pairwise_cons.mp hpw).1 b (List.mem_cons_self ..)
          have hsub : isRunDecomp ((b :: bs) :: rs) := by
            cases rs with
            | nil => exact ⟨by simp, (List.pairwise_cons.mp hpw).2⟩
            | cons r₂ rs' =>
              rcases hdec with ⟨h1, h2, -, hlast, hrest⟩
              refine ⟨by simp, h2, (List.pairwise_cons.mp hpw).2, ?_, hrest⟩
              simpa [List.getLast_cons (List.cons_ne_nil b bs)] using hlast
          have hlt : ((b :: bs) :: rs).flatten.length < m := by
            rw [← hlen]; simp
          have ih' := ih _ hlt ((b :: bs) :: rs) hsub rfl
          change splitRuns (a :: ((b :: bs) :: rs).flatten) = (a :: b :: bs) :: rs
          unfold splitRuns
          rw [ih']
          simp [hab]

private def runStarts {α : Type*} : List (List α) → List ℕ
  | [] => []
  | r :: rs => 0 :: (runStarts rs).map (· + r.length)

private def runHeads {α : Type*} : List (List α) → List α
  | [] => []
  | [] :: rs => runHeads rs
  | (a :: _) :: rs => a :: runHeads rs

private lemma runStarts_length {α : Type*} (runs : List (List α)) :
    (runStarts runs).length = runs.length := by
  induction runs with
  | nil => rfl
  | cons r rs ih => simp [runStarts, ih]

private lemma runStarts_lt_flatten_length {α : Type*} [LinearOrder α] (runs : List (List α))
    (hdec : isRunDecomp runs) :
    ∀ s ∈ runStarts runs, s < runs.flatten.length := by
  induction runs with
  | nil => intro s hs; simp [runStarts] at hs
  | cons r rs ih =>
    have hrne : r ≠ [] := by
      cases rs with
      | nil => exact hdec.1
      | cons r₂ rs' => exact hdec.1
    have hrpos : 0 < r.length := List.length_pos_of_ne_nil hrne
    intro s hs
    simp only [runStarts, List.mem_cons, List.mem_map] at hs
    rcases hs with rfl | ⟨t, ht, rfl⟩
    · simp only [List.flatten_cons, List.length_append]
      omega
    · have hrest : isRunDecomp rs := by
        cases rs with
        | nil => trivial
        | cons r₂ rs' => exact hdec.2.2.2.2
      have htlt := ih hrest t ht
      simp only [List.flatten_cons, List.length_append]
      omega

private lemma runStarts_pairwise {α : Type*} [LinearOrder α] (runs : List (List α))
    (hdec : isRunDecomp runs) :
    (runStarts runs).Pairwise (· < ·) := by
  induction runs with
  | nil => simp [runStarts]
  | cons r rs ih =>
    have hrne : r ≠ [] := by
      cases rs with
      | nil => exact hdec.1
      | cons r₂ rs' => exact hdec.1
    have hrpos : 0 < r.length := List.length_pos_of_ne_nil hrne
    have hrest : isRunDecomp rs := by
      cases rs with
      | nil => trivial
      | cons r₂ rs' => exact hdec.2.2.2.2
    simp only [runStarts, List.pairwise_cons, List.mem_map]
    refine ⟨?_, ?_⟩
    · rintro _ ⟨t, -, rfl⟩
      omega
    · rw [List.pairwise_map]
      exact (ih hrest).imp (fun h => by omega)

private lemma list_pairwise_lt_getElem {α : Type*} [LinearOrder α] {L : List α}
    (hpw : L.Pairwise (· < ·)) {i j : ℕ} (hij : i < j) (hj : j < L.length) :
    L[i] < L[j] :=
  List.pairwise_iff_getElem.mp hpw i j (lt_trans hij hj) hj hij

private lemma mem_runStarts_iff_leader {α : Type*} [LinearOrder α] (runs : List (List α))
    (hdec : isRunDecomp runs) (i : ℕ) (hi : i < runs.flatten.length) :
    i ∈ runStarts runs ↔
    ∀ p : ℕ, p + 1 = i → ∀ hp : p < runs.flatten.length,
      runs.flatten[i]'hi ≤ runs.flatten[p]'hp := by
  induction runs generalizing i with
  | nil => simp at hi
  | cons r rs ih =>
    cases rs with
    | nil =>
      rcases hdec with ⟨hrne, hpw⟩
      simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at hi ⊢
      simp only [runStarts, List.map_nil, List.mem_singleton]
      constructor
      · rintro rfl p hp
        omega
      · intro hall
        by_contra hi0
        have hp : i - 1 < r.length := by omega
        have hle := hall (i - 1) (by omega) hp
        have hlt : r[i - 1]'hp < r[i]'hi := list_pairwise_lt_getElem hpw (by omega) hi
        exact not_lt.mpr hle hlt
    | cons r₂ rs' =>
      rcases hdec with ⟨h1, h2, hpw1, hlast, hrest⟩
      have hrpos : 0 < r.length := List.length_pos_of_ne_nil h1
      by_cases hi0 : i = 0
      · subst hi0
        simp only [runStarts, List.mem_cons, true_or, true_iff]
        intro p hp; omega
      · by_cases hilt : i < r.length
        · have hnot : i ∉ runStarts (r :: r₂ :: rs') := by
            simp only [runStarts, List.mem_cons, List.mem_map, not_or, not_exists, not_and]
            exact ⟨hi0, fun t _ ht => by omega⟩
          simp only [hnot, false_iff, not_forall]
          refine ⟨i - 1, by omega, by omega, ?_⟩
          have hp1 : i - 1 < r.length := by omega
          have hget_i : (r :: r₂ :: rs').flatten[i]'hi = r[i]'hilt := by
            simp [List.flatten_cons, List.getElem_append_left hilt]
          have hget_p : (r :: r₂ :: rs').flatten[i - 1]'(by omega) = r[i - 1]'hp1 := by
            simp [List.flatten_cons, List.getElem_append_left hp1]
          rw [hget_i, hget_p]
          exact not_le.mpr (list_pairwise_lt_getElem hpw1 (by omega) hilt)
        · by_cases hieq : i = r.length
          · subst hieq
            have hmem : r.length ∈ runStarts (r :: r₂ :: rs') := by
              simp only [runStarts, List.mem_cons, List.mem_map]
              exact Or.inr ⟨0, by simp, by omega⟩
            simp only [hmem, true_iff]
            intro p hp hplt
            have hpeq : p = r.length - 1 := by omega
            subst hpeq
            have hp1 : r.length - 1 < r.length := by omega
            have hget_p : (r :: r₂ :: rs').flatten[r.length - 1]'hplt = r.getLast h1 := by
              simp only [List.flatten_cons, List.getElem_append_left hp1]
              rw [List.getLast_eq_getElem]
            have hget_i : (r :: r₂ :: rs').flatten[r.length]'hi = r₂.head h2 := by
              simp only [List.flatten_cons, List.getElem_append_right (le_refl r.length), Nat.sub_self]
              have hr2pos : 0 < r₂.length := List.length_pos_of_ne_nil h2
              rw [List.getElem_append_left hr2pos, List.head_eq_getElem]
            rw [hget_p, hget_i]
            exact hlast
          · have higt : r.length < i := by omega
            have hfl_len : (r :: r₂ :: rs').flatten.length = r.length + (r₂ :: rs').flatten.length :=
              List.length_append
            have hj : i - r.length < (r₂ :: rs').flatten.length := by omega
            have hmem_iff : i ∈ runStarts (r :: r₂ :: rs') ↔ (i - r.length) ∈ runStarts (r₂ :: rs') := by
              simp only [runStarts, List.mem_cons, List.mem_map]
              constructor
              · rintro (rfl | ⟨t, ht, rfl⟩)
                · omega
                · simpa [Nat.add_sub_cancel] using ht
              · intro ht
                exact Or.inr ⟨i - r.length, ht, Nat.sub_add_cancel (le_of_lt higt)⟩
            rw [hmem_iff, ih hrest (i - r.length) hj]
            have hget_i : (r :: r₂ :: rs').flatten[i]'hi =
                (r₂ :: rs').flatten[i - r.length]'hj := by
              change (r ++ (r₂ :: rs').flatten)[i]'hi = (r₂ :: rs').flatten[i - r.length]'hj
              exact List.getElem_append_right (le_of_lt higt)
            constructor
            · intro hsub p hp hplt
              have hpge : r.length ≤ p := by omega
              have hpj : p - r.length < (r₂ :: rs').flatten.length := by omega
              have hget_p : (r :: r₂ :: rs').flatten[p]'hplt =
                  (r₂ :: rs').flatten[p - r.length]'hpj := by
                change (r ++ (r₂ :: rs').flatten)[p]'hplt = (r₂ :: rs').flatten[p - r.length]'hpj
                exact List.getElem_append_right hpge
              rw [hget_i, hget_p]
              exact hsub (p - r.length) (by omega) hpj
            · intro hall q hq hqlt
              have hplt : q + r.length < (r :: r₂ :: rs').flatten.length := by omega
              have hget_p : (r :: r₂ :: rs').flatten[q + r.length]'hplt =
                  (r₂ :: rs').flatten[q]'hqlt := by
                change (r ++ (r₂ :: rs').flatten)[q + r.length]'hplt = (r₂ :: rs').flatten[q]'hqlt
                rw [List.getElem_append_right (Nat.le_add_left r.length q)]
                simp
              rw [← hget_i, ← hget_p]
              exact hall (q + r.length) (by omega) hplt

private lemma runHeads_length {α : Type*} [LinearOrder α] (runs : List (List α))
    (hdec : isRunDecomp runs) : (runHeads runs).length = runs.length := by
  induction runs with
  | nil => rfl
  | cons r rs ih =>
    cases r with
    | nil =>
      cases rs with
      | nil => exact absurd rfl hdec.1
      | cons r₂ rs' => exact absurd rfl hdec.1
    | cons a as =>
      have hrest : isRunDecomp rs := by
        cases rs with
        | nil => trivial
        | cons r₂ rs' => exact hdec.2.2.2.2
      simp [runHeads, ih hrest]

private lemma flatten_getElem_runStarts {α : Type*} [LinearOrder α] (runs : List (List α))
    (hdec : isRunDecomp runs) (m : ℕ) (hm : m < runs.length) :
    have hs : (runStarts runs)[m]'(by rw [runStarts_length]; exact hm) < runs.flatten.length :=
      runStarts_lt_flatten_length runs hdec _ (List.getElem_mem _)
    have hh : m < (runHeads runs).length := by rw [runHeads_length runs hdec]; exact hm
    runs.flatten[(runStarts runs)[m]'(by rw [runStarts_length]; exact hm)]'hs =
      (runHeads runs)[m]'hh := by
  induction runs generalizing m with
  | nil => simp at hm
  | cons r rs ih =>
    cases r with
    | nil =>
      cases rs with
      | nil => exact absurd rfl hdec.1
      | cons r₂ rs' => exact absurd rfl hdec.1
    | cons a as =>
      have hrest : isRunDecomp rs := by
        cases rs with
        | nil => trivial
        | cons r₂ rs' => exact hdec.2.2.2.2
      cases m with
      | zero =>
        simp [runStarts, runHeads, List.flatten_cons]
      | succ m' =>
        have hm' : m' < rs.length := by simpa using hm
        have ih' := ih hrest m' hm'
        simp only [runStarts, runHeads, List.getElem_cons_succ, List.getElem_map,
          List.flatten_cons]
        rw [List.getElem_append_right (Nat.le_add_left _ _)]
        simpa [Nat.add_sub_cancel] using ih'

private lemma runDecomp_word_props {n : ℕ} {α : Type*} [LinearOrder α]
    (runs : List (List α)) (hdec : isRunDecomp runs)
    (w : Fin n → α) (hw : List.ofFn w = runs.flatten) :
    leaderCount w = runs.length ∧
    (isFlat w ↔ (runHeads runs).Pairwise (· < ·)) := by
  classical
  have hlen : n = runs.flatten.length := by
    have := congrArg List.length hw
    simpa using this
  have hw_get : ∀ i : Fin n, w i = runs.flatten[i.val]'(by omega) := by
    intro i
    have h1 : (List.ofFn w)[i.val]'(by simp) = w i := List.getElem_ofFn _
    rw [← h1]
    simp [hw]
  have hlead_iff : ∀ i : Fin n, isLeader w i ↔ i.val ∈ runStarts runs := by
    intro i
    rw [mem_runStarts_iff_leader runs hdec i.val (by omega)]
    constructor
    · intro hi p hp hplt
      rw [← hw_get i, ← hw_get ⟨p, by omega⟩]
      exact hi ⟨p, by omega⟩ hp
    · intro hi p hp
      rw [hw_get i, hw_get p]
      exact hi p.val hp (by omega)
  constructor
  · unfold leaderCount
    have hlt_start : ∀ (k : ℕ) (hk : k < runs.length),
        (runStarts runs)[k]'(by rw [runStarts_length]; exact hk) < n := by
      intro k hk
      have h1 := runStarts_lt_flatten_length runs hdec
        ((runStarts runs)[k]'(by rw [runStarts_length]; exact hk)) (List.getElem_mem _)
      omega
    have hcard : (Finset.univ.filter (isLeader w)).card = (Finset.univ : Finset (Fin runs.length)).card := by
      symm
      apply Finset.card_bij (fun (m : Fin runs.length) _ => (⟨(runStarts runs)[m.val]'(by rw [runStarts_length]; exact m.2),
        hlt_start m.val m.2⟩ : Fin n))
      · intro m _
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hlead_iff]
        exact List.getElem_mem _
      · intro m₁ _ m₂ _ hEq
        have hv : (runStarts runs)[m₁.val]'(by rw [runStarts_length]; exact m₁.2) =
            (runStarts runs)[m₂.val]'(by rw [runStarts_length]; exact m₂.2) := congrArg Fin.val hEq
        have hpw := runStarts_pairwise runs hdec
        ext
        rcases lt_trichotomy m₁.val m₂.val with hlt | heq | hgt
        · exact absurd (list_pairwise_lt_getElem hpw hlt (by rw [runStarts_length]; exact m₂.2))
            (by rw [hv]; exact lt_irrefl _)
        · exact heq
        · exact absurd (list_pairwise_lt_getElem hpw hgt (by rw [runStarts_length]; exact m₁.2))
            (by rw [hv]; exact lt_irrefl _)
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hlead_iff] at hi
        rcases List.mem_iff_getElem.mp hi with ⟨m, hm, hmeq⟩
        have hm' : m < runs.length := by rwa [runStarts_length] at hm
        refine ⟨⟨m, hm'⟩, Finset.mem_univ _, ?_⟩
        ext
        exact hmeq
    rw [hcard, Finset.card_univ, Fintype.card_fin]
  · rw [List.pairwise_iff_getElem]
    have hhl := runHeads_length runs hdec
    have hsl := runStarts_length runs
    have hspw := runStarts_pairwise runs hdec
    constructor
    · intro hflat m₁ m₂ hm₁ hm₂ hlt
      have hm₁' : m₁ < runs.length := by omega
      have hm₂' : m₂ < runs.length := by omega
      have hlt1 : (runStarts runs)[m₁]'(by omega) < runs.flatten.length :=
        runStarts_lt_flatten_length runs hdec ((runStarts runs)[m₁]'(by omega)) (List.getElem_mem _)
      have hlt2 : (runStarts runs)[m₂]'(by omega) < runs.flatten.length :=
        runStarts_lt_flatten_length runs hdec ((runStarts runs)[m₂]'(by omega)) (List.getElem_mem _)
      let i₁ : Fin n := ⟨(runStarts runs)[m₁]'(by omega), by omega⟩
      let i₂ : Fin n := ⟨(runStarts runs)[m₂]'(by omega), by omega⟩
      have hi12 : i₁ < i₂ := list_pairwise_lt_getElem hspw hlt (by omega)
      have hl1 : isLeader w i₁ := (hlead_iff i₁).mpr (List.getElem_mem _)
      have hl2 : isLeader w i₂ := (hlead_iff i₂).mpr (List.getElem_mem _)
      have hwlt := hflat i₁ i₂ hi12 hl1 hl2
      rw [hw_get i₁, hw_get i₂] at hwlt
      have hg1 := flatten_getElem_runStarts runs hdec m₁ hm₁'
      have hg2 := flatten_getElem_runStarts runs hdec m₂ hm₂'
      change runs.flatten[(runStarts runs)[m₁]'(by omega)]'hlt1 <
        runs.flatten[(runStarts runs)[m₂]'(by omega)]'hlt2 at hwlt
      rwa [hg1, hg2] at hwlt
    · intro hpw i₁ i₂ hi12 hl1 hl2
      rcases List.mem_iff_getElem.mp ((hlead_iff i₁).mp hl1) with ⟨m₁, hm₁, hmeq1⟩
      rcases List.mem_iff_getElem.mp ((hlead_iff i₂).mp hl2) with ⟨m₂, hm₂, hmeq2⟩
      have hm₁' : m₁ < runs.length := by omega
      have hm₂' : m₂ < runs.length := by omega
      have hm12 : m₁ < m₂ := by
        rcases lt_trichotomy m₁ m₂ with hlt | heq | hgt
        · exact hlt
        · subst heq
          exfalso
          have hvaleq : i₁.val = i₂.val := by rw [← hmeq1, hmeq2]
          exact (ne_of_lt hi12) (Fin.ext hvaleq)
        · exfalso
          have := list_pairwise_lt_getElem hspw hgt hm₁
          rw [hmeq1, hmeq2] at this
          exact not_lt.mpr (le_of_lt hi12) this
      have hheadlt := hpw m₁ m₂ (by omega) (by omega) hm12
      rw [hw_get i₁, hw_get i₂]
      have hg1 : runs.flatten[i₁.val]'(by omega) = (runHeads runs)[m₁]'(by omega) := by
        simpa [hmeq1] using flatten_getElem_runStarts runs hdec m₁ hm₁'
      have hg2 : runs.flatten[i₂.val]'(by omega) = (runHeads runs)[m₂]'(by omega) := by
        simpa [hmeq2] using flatten_getElem_runStarts runs hdec m₂ hm₂'
      rw [hg1, hg2]
      exact hheadlt

private noncomputable def codeA {j : ℕ} (f : FlatCode j) : Finset (Fin j) := by
  classical
  exact Finset.univ.filter fun c => (f c).isRight

private noncomputable def codeU {j : ℕ} (f : FlatCode j) : Finset (Fin j) := by
  classical
  exact Finset.univ.filter fun c => f c = Sum.inl true

private def codeV {j : ℕ} (f : FlatCode j) (c : Fin j) : Finset (Fin j) :=
  match f c with
  | Sum.inl _ => ∅
  | Sum.inr S => S.1

private lemma codeA_disjoint_codeU {j : ℕ} (f : FlatCode j) :
    Disjoint (codeA f) (codeU f) := by
  classical
  rw [Finset.disjoint_left]
  intro c hcA hcU
  simp only [codeA, codeU, Finset.mem_filter, Finset.mem_univ, true_and] at hcA hcU
  rw [hcU] at hcA
  simp at hcA

private lemma codeA_card_eq_totalY {j : ℕ} (f : FlatCode j) :
    (codeA f).card = totalY f := by
  classical
  unfold totalY codeA
  rw [Finset.card_filter]
  apply Finset.sum_congr rfl
  intro c _
  cases f c <;> simp [choiceWeightY]

private lemma totalX_eq_sum_parts {j : ℕ} (f : FlatCode j) :
    totalX f = (codeA f).card + (codeU f).card + ∑ c ∈ codeA f, (codeV f c).card := by
  classical
  unfold totalX
  have hsplit : ∀ c : Fin j, choiceWeightX (f c) =
      (if c ∈ codeA f then 1 else 0) + (if c ∈ codeU f then 1 else 0) +
      (if c ∈ codeA f then (codeV f c).card else 0) := by
    intro c
    simp only [codeA, codeU, codeV, Finset.mem_filter, Finset.mem_univ, true_and]
    cases hf : f c with
    | inl b => cases b <;> simp [choiceWeightX]
    | inr S => simp [choiceWeightX]
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  simp only [Finset.sum_boole, Finset.sum_ite_mem, Finset.univ_inter]
  congr 1
  simp

private lemma codeV_props {j : ℕ} (f : FlatCode j) {c : Fin j} (hc : c ∈ codeA f) :
    (codeV f c).Nonempty ∧ ∀ x ∈ codeV f c, c ≤ x := by
  classical
  simp only [codeA, Finset.mem_filter, Finset.mem_univ, true_and] at hc
  cases hf : f c with
  | inl b => rw [hf] at hc; simp at hc
  | inr S => simpa [codeV, hf] using S.2

private noncomputable def buildRuns {j : ℕ} (f : FlatCode j) (a : Fin (j + 1)) :
    List (Fin j) → List (List (Fin (j + 1)))
  | [] =>
    [(insert a (((codeU f).filter fun x => a < x.succ).image Fin.succ)).sort (· ≤ ·)]
  | b :: rest =>
    (insert a ((((codeU f).filter fun x => a < x.succ ∧ x < b) ∪ codeV f b).image Fin.succ)).sort (· ≤ ·) ::
      buildRuns f b.succ rest

private lemma sort_pairwise_lt {α : Type*} [LinearOrder α] (S : Finset α) :
    (S.sort (· ≤ ·)).Pairwise (· < ·) := by
  have hle : (S.sort (· ≤ ·)).Pairwise (· ≤ ·) := S.pairwise_sort (· ≤ ·)
  have hnd : (S.sort (· ≤ ·)).Nodup := S.sort_nodup (· ≤ ·)
  exact (hle.and hnd).imp (fun ⟨h1, h2⟩ => lt_of_le_of_ne h1 h2)

private lemma sort_head_eq_of_min {α : Type*} [LinearOrder α] (S : Finset α) (a : α)
    (ha : a ∈ S) (hmin : ∀ x ∈ S, a ≤ x) :
    ∃ (h : S.sort (· ≤ ·) ≠ []), (S.sort (· ≤ ·)).head h = a := by
  have hne : S.sort (· ≤ ·) ≠ [] := by
    intro h
    have : a ∈ S.sort (· ≤ ·) := (Finset.mem_sort (· ≤ ·)).mpr ha
    rw [h] at this
    simp at this
  refine ⟨hne, ?_⟩
  rcases List.exists_cons_of_ne_nil hne with ⟨x, xs, h⟩
  simp only [h, List.head_cons]
  have hxS : x ∈ S := (Finset.mem_sort (· ≤ ·)).mp (by rw [h]; exact List.mem_cons_self ..)
  have hax : a ≤ x := hmin x hxS
  have hpw : (x :: xs).Pairwise (· ≤ ·) := by rw [← h]; exact S.pairwise_sort (· ≤ ·)
  have ha_mem : a ∈ x :: xs := by rw [← h]; exact (Finset.mem_sort (· ≤ ·)).mpr ha
  rcases List.mem_cons.mp ha_mem with rfl | haxs
  · rfl
  · exact le_antisymm ((List.pairwise_cons.mp hpw).1 a haxs) hax

private lemma sort_getLast_ge {α : Type*} [LinearOrder α] (S : Finset α) (x : α)
    (hx : x ∈ S) (hne : S.sort (· ≤ ·) ≠ []) :
    x ≤ (S.sort (· ≤ ·)).getLast hne := by
  have hmem : x ∈ S.sort (· ≤ ·) := (Finset.mem_sort (· ≤ ·)).mpr hx
  have hpw : (S.sort (· ≤ ·)).Pairwise (· ≤ ·) := S.pairwise_sort (· ≤ ·)
  rcases List.mem_iff_getElem.mp hmem with ⟨idx, hidx, rfl⟩
  rw [List.getLast_eq_getElem]
  have hle_idx : idx ≤ (S.sort (· ≤ ·)).length - 1 := by omega
  rcases lt_or_eq_of_le hle_idx with hlt | heq
  · exact List.pairwise_iff_getElem.mp hpw idx _ hidx (by omega) hlt
  · simp [heq]

private lemma buildRuns_length {j : ℕ} (f : FlatCode j) (a : Fin (j + 1)) (rest : List (Fin j)) :
    (buildRuns f a rest).length = rest.length + 1 := by
  induction rest generalizing a with
  | nil => simp [buildRuns]
  | cons b rest' ih => simp [buildRuns, ih]

private lemma buildRuns_heads {j : ℕ} (f : FlatCode j) (a : Fin (j + 1)) (rest : List (Fin j))
    (hpw : rest.Pairwise (· < ·)) (hgt : ∀ b ∈ rest, a < b.succ) (hA : ∀ b ∈ rest, b ∈ codeA f) :
    runHeads (buildRuns f a rest) = a :: rest.map Fin.succ := by
  classical
  induction rest generalizing a with
  | nil =>
    simp only [buildRuns, List.map_nil]
    set S := insert a (((codeU f).filter fun x => a < x.succ).image Fin.succ)
    have hmin : ∀ y ∈ S, a ≤ y := by
      intro y hy
      simp only [S, Finset.mem_insert, Finset.mem_image, Finset.mem_filter] at hy
      rcases hy with rfl | ⟨x, ⟨-, hax⟩, rfl⟩
      · exact le_refl _
      · exact le_of_lt hax
    rcases sort_head_eq_of_min S a (Finset.mem_insert_self ..) hmin with ⟨hne, hhead⟩
    cases h : S.sort (· ≤ ·) with
    | nil => exact absurd h hne
    | cons x xs =>
      simp only [h, List.head_cons] at hhead
      rw [hhead]
      rfl
  | cons b rest' ih =>
    simp only [buildRuns, List.map_cons]
    set S := insert a ((((codeU f).filter fun x => a < x.succ ∧ x < b) ∪ codeV f b).image Fin.succ)
    have hab : a < b.succ := hgt b (List.mem_cons_self ..)
    have hV := codeV_props f (hA b (List.mem_cons_self ..))
    have hmin : ∀ y ∈ S, a ≤ y := by
      intro y hy
      simp only [S, Finset.mem_insert, Finset.mem_image, Finset.mem_union, Finset.mem_filter] at hy
      rcases hy with rfl | ⟨x, ⟨-, hax, -⟩ | hxV, rfl⟩
      · exact le_refl _
      · exact le_of_lt hax
      · exact le_of_lt (lt_of_lt_of_le hab (Fin.succ_le_succ_iff.mpr (hV.2 x hxV)))
    rcases sort_head_eq_of_min S a (Finset.mem_insert_self ..) hmin with ⟨hne, hhead⟩
    cases h : S.sort (· ≤ ·) with
    | nil => exact absurd h hne
    | cons x xs =>
      simp only [h, List.head_cons] at hhead
      rw [hhead]
      simp only [runHeads]
      congr 1
      exact ih b.succ (List.pairwise_cons.mp hpw).2
        (fun c hc => Fin.succ_lt_succ_iff.mpr ((List.pairwise_cons.mp hpw).1 c hc))
        (fun c hc => hA c (List.mem_cons_of_mem _ hc))

private lemma buildRuns_isRunDecomp {j : ℕ} (f : FlatCode j) (a : Fin (j + 1)) (rest : List (Fin j))
    (hpw : rest.Pairwise (· < ·)) (hgt : ∀ b ∈ rest, a < b.succ) (hA : ∀ b ∈ rest, b ∈ codeA f) :
    isRunDecomp (buildRuns f a rest) := by
  classical
  induction rest generalizing a with
  | nil =>
    simp only [buildRuns, isRunDecomp]
    set S := insert a (((codeU f).filter fun x => a < x.succ).image Fin.succ)
    refine ⟨?_, sort_pairwise_lt S⟩
    intro h
    have : a ∈ S.sort (· ≤ ·) := (Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_insert_self ..)
    rw [h] at this; simp at this
  | cons b rest' ih =>
    simp only [buildRuns]
    set S := insert a ((((codeU f).filter fun x => a < x.succ ∧ x < b) ∪ codeV f b).image Fin.succ)
    have hrest_dec := ih b.succ (List.pairwise_cons.mp hpw).2
      (fun c hc => Fin.succ_lt_succ_iff.mpr ((List.pairwise_cons.mp hpw).1 c hc))
      (fun c hc => hA c (List.mem_cons_of_mem _ hc))
    have hrest_heads := buildRuns_heads f b.succ rest' (List.pairwise_cons.mp hpw).2
      (fun c hc => Fin.succ_lt_succ_iff.mpr ((List.pairwise_cons.mp hpw).1 c hc))
      (fun c hc => hA c (List.mem_cons_of_mem _ hc))
    cases hbr : buildRuns f b.succ rest' with
    | nil =>
      have := buildRuns_length f b.succ rest'
      rw [hbr] at this; simp at this
    | cons r₂ rs' =>
      rw [hbr] at hrest_dec hrest_heads
      have hr2ne : r₂ ≠ [] := by
        cases rs' with
        | nil => exact hrest_dec.1
        | cons r₃ rs'' => exact hrest_dec.1
      have hr2head : r₂.head hr2ne = b.succ := by
        cases r₂ with
        | nil => exact absurd rfl hr2ne
        | cons y ys =>
          simp only [runHeads, List.cons.injEq] at hrest_heads
          exact hrest_heads.1
      have hSne : S.sort (· ≤ ·) ≠ [] := by
        intro h
        have : a ∈ S.sort (· ≤ ·) := (Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_insert_self ..)
        rw [h] at this; simp at this
      have hV := codeV_props f (hA b (List.mem_cons_self ..))
      rcases hV.1 with ⟨v, hv⟩
      have hvS : v.succ ∈ S := Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem Fin.succ (Finset.mem_union_right _ hv))
      have hlast : b.succ ≤ (S.sort (· ≤ ·)).getLast hSne :=
        le_trans (Fin.succ_le_succ_iff.mpr (hV.2 v hv)) (sort_getLast_ge S v.succ hvS hSne)
      refine ⟨hSne, hr2ne, sort_pairwise_lt S, ?_, hrest_dec⟩
      rw [hr2head]
      exact hlast

private lemma buildRuns_flatten_length {j : ℕ} (f : FlatCode j) (a : Fin (j + 1)) (rest : List (Fin j))
    (hpw : rest.Pairwise (· < ·)) (hgt : ∀ b ∈ rest, a < b.succ) (hA : ∀ b ∈ rest, b ∈ codeA f) :
    (buildRuns f a rest).flatten.length =
    1 + rest.length + ((codeU f).filter fun x => a < x.succ).card +
      (rest.map fun b => (codeV f b).card).sum := by
  classical
  induction rest generalizing a with
  | nil =>
    simp only [buildRuns, List.flatten_cons, List.flatten_nil, List.append_nil, Finset.length_sort,
      List.length_nil, List.map_nil, List.sum_nil, add_zero]
    have hnot : a ∉ ((codeU f).filter fun x => a < x.succ).image Fin.succ := by
      simp only [Finset.mem_image, Finset.mem_filter, not_exists, not_and]
      rintro x ⟨-, hax⟩ hEq
      rw [hEq] at hax
      exact lt_irrefl _ hax
    rw [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injective _ (Fin.succ_injective _)]
    omega
  | cons b rest' ih =>
    simp only [buildRuns, List.flatten_cons, List.length_append, Finset.length_sort,
      List.length_cons, List.map_cons, List.sum_cons]
    have hab : a < b.succ := hgt b (List.mem_cons_self ..)
    have hV := codeV_props f (hA b (List.mem_cons_self ..))
    have hnot : a ∉ (((codeU f).filter fun x => a < x.succ ∧ x < b) ∪ codeV f b).image Fin.succ := by
      simp only [Finset.mem_image, Finset.mem_union, Finset.mem_filter, not_exists, not_and]
      rintro x (⟨-, hax, -⟩ | hxV) hEq
      · rw [hEq] at hax; exact lt_irrefl _ hax
      · have hax : a < x.succ := lt_of_lt_of_le hab (Fin.succ_le_succ_iff.mpr (hV.2 x hxV))
        rw [hEq] at hax; exact lt_irrefl _ hax
    have hdisj : Disjoint ((codeU f).filter fun x => a < x.succ ∧ x < b) (codeV f b) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      have hlt : x < b := (Finset.mem_filter.mp hx1).2.2
      have hge : b ≤ x := hV.2 x hx2
      exact not_lt.mpr hge hlt
    rw [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injective _ (Fin.succ_injective _),
      Finset.card_union_of_disjoint hdisj]
    have ih' := ih b.succ (List.pairwise_cons.mp hpw).2
      (fun c hc => Fin.succ_lt_succ_iff.mpr ((List.pairwise_cons.mp hpw).1 c hc))
      (fun c hc => hA c (List.mem_cons_of_mem _ hc))
    rw [ih']
    have hUsplit : ((codeU f).filter fun x => a < x.succ).card =
        ((codeU f).filter fun x => a < x.succ ∧ x < b).card +
        ((codeU f).filter fun x => b.succ < x.succ).card := by
      have hunion : ((codeU f).filter fun x => a < x.succ) =
          ((codeU f).filter fun x => a < x.succ ∧ x < b) ∪
          ((codeU f).filter fun x => b.succ < x.succ) := by
        ext x
        simp only [Finset.mem_union, Finset.mem_filter, Fin.succ_lt_succ_iff]
        constructor
        · rintro ⟨hxU, hax⟩
          rcases lt_trichotomy x b with hlt | rfl | hgt'
          · exact Or.inl ⟨hxU, hax, hlt⟩
          · exact absurd hxU (Finset.disjoint_left.mp (codeA_disjoint_codeU f) (hA x (List.mem_cons_self ..)))
          · exact Or.inr ⟨hxU, hgt'⟩
        · rintro (⟨hxU, hax, -⟩ | ⟨hxU, hbx⟩)
          · exact ⟨hxU, hax⟩
          · exact ⟨hxU, lt_trans hab (Fin.succ_lt_succ_iff.mpr hbx)⟩
      have hdisjU : Disjoint ((codeU f).filter fun x => a < x.succ ∧ x < b)
          ((codeU f).filter fun x => b.succ < x.succ) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        have h1 : x < b := (Finset.mem_filter.mp hx1).2.2
        have h2 : b < x := Fin.succ_lt_succ_iff.mp (Finset.mem_filter.mp hx2).2
        exact lt_asymm h1 h2
      rw [hunion, Finset.card_union_of_disjoint hdisjU]
    omega

private lemma buildRuns_inj {j : ℕ} (f₁ f₂ : FlatCode j) (a : Fin (j + 1)) (rest : List (Fin j))
    (hpw : rest.Pairwise (· < ·)) (hgt : ∀ b ∈ rest, a < b.succ)
    (hA1 : ∀ b ∈ rest, b ∈ codeA f₁) (hA2 : ∀ b ∈ rest, b ∈ codeA f₂)
    (hEq : buildRuns f₁ a rest = buildRuns f₂ a rest) :
    ((codeU f₁).filter fun x => a < x.succ) = ((codeU f₂).filter fun x => a < x.succ) ∧
    (∀ b ∈ rest, codeV f₁ b = codeV f₂ b) := by
  classical
  induction rest generalizing a with
  | nil =>
    simp only [buildRuns, List.cons.injEq, and_true] at hEq
    refine ⟨?_, fun b hb => by simp at hb⟩
    ext x
    have hmem := congrArg (fun L => x.succ ∈ L) hEq
    simp only [Finset.mem_sort, Finset.mem_insert, Finset.mem_image, Finset.mem_filter] at hmem
    by_cases hax : a < x.succ
    · have hne : x.succ ≠ a := ne_of_gt hax
      simp only [hne, false_or, Fin.succ_inj, exists_eq_right, hax, and_true] at hmem
      simp [hax, hmem]
    · simp [hax]
  | cons b rest' ih =>
    simp only [buildRuns, List.cons.injEq] at hEq
    rcases hEq with ⟨hS, hrest⟩
    have hab : a < b.succ := hgt b (List.mem_cons_self ..)
    have hV1 := codeV_props f₁ (hA1 b (List.mem_cons_self ..))
    have hV2 := codeV_props f₂ (hA2 b (List.mem_cons_self ..))
    have hih := ih b.succ (List.pairwise_cons.mp hpw).2
      (fun c hc => Fin.succ_lt_succ_iff.mpr ((List.pairwise_cons.mp hpw).1 c hc))
      (fun c hc => hA1 c (List.mem_cons_of_mem _ hc))
      (fun c hc => hA2 c (List.mem_cons_of_mem _ hc)) hrest
    have hVb : codeV f₁ b = codeV f₂ b := by
      ext x
      have hmem := congrArg (fun L => x.succ ∈ L) hS
      simp only [Finset.mem_sort, Finset.mem_insert, Finset.mem_image, Finset.mem_union,
        Finset.mem_filter, Fin.succ_inj, exists_eq_right] at hmem
      by_cases hbx : b ≤ x
      · have hne : x.succ ≠ a := ne_of_gt (lt_of_lt_of_le hab (Fin.succ_le_succ_iff.mpr hbx))
        have hnotlt : ¬ x < b := not_lt.mpr hbx
        simp only [hne, hnotlt, and_false, false_or] at hmem
        exact eq_iff_iff.mp hmem
      · constructor
        · intro hx; exact absurd (hV1.2 x hx) hbx
        · intro hx; exact absurd (hV2.2 x hx) hbx
    refine ⟨?_, ?_⟩
    · ext x
      simp only [Finset.mem_filter]
      by_cases hax : a < x.succ
      · rcases lt_trichotomy x b with hlt | rfl | hgt'
        · have hmem := congrArg (fun L => x.succ ∈ L) hS
          simp only [Finset.mem_sort, Finset.mem_insert, Finset.mem_image, Finset.mem_union,
            Finset.mem_filter, Fin.succ_inj, exists_eq_right] at hmem
          have hne : x.succ ≠ a := ne_of_gt hax
          have hnv1 : x ∉ codeV f₁ b := fun hx => not_lt.mpr (hV1.2 x hx) hlt
          have hnv2 : x ∉ codeV f₂ b := fun hx => not_lt.mpr (hV2.2 x hx) hlt
          simp only [hne, hax, hlt, and_true, hnv1, hnv2, or_false, false_or] at hmem
          simp [hax, hmem]
        · have h1 : x ∉ codeU f₁ :=
            Finset.disjoint_left.mp (codeA_disjoint_codeU f₁) (hA1 x (List.mem_cons_self ..))
          have h2 : x ∉ codeU f₂ :=
            Finset.disjoint_left.mp (codeA_disjoint_codeU f₂) (hA2 x (List.mem_cons_self ..))
          simp [h1, h2]
        · have hxmem := Finset.ext_iff.mp hih.1 x
          simp only [Finset.mem_filter, Fin.succ_lt_succ_iff, hgt', and_true] at hxmem
          simp [hax, hxmem]
      · simp [hax]
    · intro c hc
      rcases List.mem_cons.mp hc with rfl | hc'
      · exact hVb
      · exact hih.2 c hc'

private lemma sort_toFinset_eq_of_pairwise {α : Type*} [LinearOrder α] (L : List α)
    (hpw : L.Pairwise (· < ·)) :
    L.toFinset.sort (· ≤ ·) = L := by
  have h1 : (L.toFinset.sort (· ≤ ·)).Pairwise (· ≤ ·) := L.toFinset.pairwise_sort (· ≤ ·)
  have h2 : L.Pairwise (· ≤ ·) := hpw.imp le_of_lt
  have hnd1 : (L.toFinset.sort (· ≤ ·)).Nodup := L.toFinset.sort_nodup (· ≤ ·)
  have hnd2 : L.Nodup := hpw.imp ne_of_lt
  have hperm : List.Perm (L.toFinset.sort (· ≤ ·)) L := by
    rw [List.perm_ext_iff_of_nodup hnd1 hnd2]
    intro x
    simp
  exact hperm.eq_of_pairwise (fun _ _ _ _ hle1 hle2 => le_antisymm hle1 hle2) h1 h2

private lemma exists_code_of_runs {j : ℕ} (runs : List (List (Fin (j + 1))))
    (hdec : isRunDecomp runs) (a : Fin (j + 1)) (rest : List (Fin j))
    (hheads : runHeads runs = a :: rest.map Fin.succ)
    (hpw : rest.Pairwise (· < ·)) (hgt : ∀ b ∈ rest, a < b.succ) :
    ∃ f : FlatCode j,
      (∀ c : Fin j, c ∈ codeA f ↔ c ∈ rest) ∧
      (∀ c : Fin j, c ∈ codeU f → a < c.succ) ∧
      buildRuns f a rest = runs := by
  classical
  induction runs generalizing a rest with
  | nil => simp [runHeads] at hheads
  | cons r rs ih =>
    cases rs with
    | nil =>
      rcases hdec with ⟨hrne, hrpw⟩
      have hlen : (runHeads [r]).length = 1 := runHeads_length [r] ⟨hrne, hrpw⟩
      rw [hheads] at hlen
      simp only [List.length_cons, List.length_map] at hlen
      have hrest_nil : rest = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hrest_nil
      have hrhead : r.head hrne = a := by
        cases r with
        | nil => exact absurd rfl hrne
        | cons x xs =>
          simp only [runHeads, List.map_nil, List.cons.injEq] at hheads
          exact hheads.1
      let f : FlatCode j := fun c => Sum.inl (decide (a < c.succ ∧ c.succ ∈ r))
      refine ⟨f, ?_, ?_, ?_⟩
      · intro c; simp [codeA, f]
      · intro c hc
        simp only [codeU, f, Finset.mem_filter, Finset.mem_univ, true_and, Sum.inl.injEq,
          decide_eq_true_eq] at hc
        exact hc.1
      · simp only [buildRuns, List.cons.injEq, and_true]
        have hS : insert a (((codeU f).filter fun x => a < x.succ).image Fin.succ) = r.toFinset := by
          ext y
          simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_filter, codeU, f,
            Finset.mem_univ, true_and, Sum.inl.injEq, decide_eq_true_eq, List.mem_toFinset]
          constructor
          · rintro (rfl | ⟨x, ⟨⟨-, hxr⟩, -⟩, rfl⟩)
            · rw [← hrhead]; exact List.head_mem hrne
            · exact hxr
          · intro hy
            cases r with
            | nil => exact absurd rfl hrne
            | cons x xs =>
              simp only [List.head_cons] at hrhead
              subst x
              rcases List.mem_cons.mp hy with rfl | hyxs
              · exact Or.inl rfl
              · have hay : a < y := (List.pairwise_cons.mp hrpw).1 y hyxs
                have hypos : 0 < y.val := by
                  have : a.val < y.val := hay; omega
                let c : Fin j := ⟨y.val - 1, by omega⟩
                have hcs : c.succ = y := by ext; simp [c]; omega
                exact Or.inr ⟨c, ⟨⟨by rw [hcs]; exact hay, by rw [hcs]; exact List.mem_cons_of_mem _ hyxs⟩,
                  by rw [hcs]; exact hay⟩, hcs⟩
        rw [hS]
        exact sort_toFinset_eq_of_pairwise r hrpw
    | cons r₂ rs' =>
      rcases hdec with ⟨h1, h2, hpw1, hlast, hrest_dec⟩
      cases rest with
      | nil =>
        have hlen := runHeads_length (r :: r₂ :: rs') ⟨h1, h2, hpw1, hlast, hrest_dec⟩
        rw [hheads] at hlen
        simp at hlen
      | cons b rest' =>
        have hr1head : r.head h1 = a := by
          cases r with
          | nil => exact absurd rfl h1
          | cons x xs =>
            simp only [runHeads, List.map_cons, List.cons.injEq] at hheads
            exact hheads.1
        have hheads_tail : runHeads (r₂ :: rs') = b.succ :: rest'.map Fin.succ := by
          cases r with
          | nil => exact absurd rfl h1
          | cons x xs =>
            simp only [runHeads, List.map_cons, List.cons.injEq] at hheads
            exact hheads.2
        have hpw' : rest'.Pairwise (· < ·) := (List.pairwise_cons.mp hpw).2
        have hgt' : ∀ c ∈ rest', b.succ < c.succ :=
          fun c hc => Fin.succ_lt_succ_iff.mpr ((List.pairwise_cons.mp hpw).1 c hc)
        rcases ih hrest_dec b.succ rest' hheads_tail hpw' hgt' with ⟨f', hf'A, hf'U, hf'build⟩
        have hr2head : r₂.head h2 = b.succ := by
          cases r₂ with
          | nil => exact absurd rfl h2
          | cons y ys =>
            simp only [runHeads, List.cons.injEq] at hheads_tail
            exact hheads_tail.1
        have hVb_ne : (Finset.univ.filter fun x : Fin j => b ≤ x ∧ x.succ ∈ r).Nonempty := by
          have hge : b.succ ≤ r.getLast h1 := by rwa [← hr2head]
          have hpos : 0 < (r.getLast h1).val := by
            have : b.val + 1 ≤ (r.getLast h1).val := hge; omega
          let x : Fin j := ⟨(r.getLast h1).val - 1, by omega⟩
          have hxs : x.succ = r.getLast h1 := by ext; simp [x]; omega
          refine ⟨x, ?_⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨Fin.succ_le_succ_iff.mp (by rwa [hxs]), ?_⟩
          rw [hxs]
          exact List.getLast_mem h1
        let Vb : TailSet j b :=
          ⟨Finset.univ.filter fun x : Fin j => b ≤ x ∧ x.succ ∈ r,
            hVb_ne, fun x hx => (Finset.mem_filter.mp hx).2.1⟩
        let f : FlatCode j := fun c =>
          if hcb : c = b then
            hcb ▸ Sum.inr Vb
          else if a < c.succ ∧ c < b then
            Sum.inl (decide (c.succ ∈ r))
          else
            f' c
        have hf_eq_gt : ∀ c : Fin j, b < c → f c = f' c := by
          intro c hbc
          have hne : c ≠ b := ne_of_gt hbc
          have hnotlt : ¬ (a < c.succ ∧ c < b) := fun h => lt_asymm hbc h.2
          simp [f, hne, hnotlt]
        have hfA : ∀ c : Fin j, c ∈ codeA f ↔ c ∈ b :: rest' := by
          intro c
          simp only [List.mem_cons]
          by_cases hcb : c = b
          · subst hcb
            simp [codeA, f]
          · by_cases hlt : a < c.succ ∧ c < b
            · have hnotrest : c ∉ rest' := fun hc =>
                lt_asymm hlt.2 ((List.pairwise_cons.mp hpw).1 c hc)
              simp [codeA, f, hcb, hlt, hnotrest]
            · have hfc : f c = f' c := by simp [f, hcb, hlt]
              simp only [codeA, Finset.mem_filter, Finset.mem_univ, true_and, hfc]
              have := hf'A c
              simp only [codeA, Finset.mem_filter, Finset.mem_univ, true_and] at this
              simp [hcb, this]
        have hfU : ∀ c : Fin j, c ∈ codeU f → a < c.succ := by
          intro c hc
          simp only [codeU, Finset.mem_filter, Finset.mem_univ, true_and] at hc
          by_cases hcb : c = b
          · subst hcb; simp [f] at hc
          · by_cases hlt : a < c.succ ∧ c < b
            · exact hlt.1
            · simp only [f, hcb, hlt, ↓reduceDIte, ↓reduceIte] at hc
              have hc' : c ∈ codeU f' := by simp [codeU, hc]
              exact lt_trans (hgt b (List.mem_cons_self ..)) (hf'U c hc')
        have hbuild_eq : ∀ (a' : Fin (j + 1)) (l : List (Fin j)),
            b.succ ≤ a' → (∀ c ∈ l, b < c) →
            buildRuns f a' l = buildRuns f' a' l := by
          intro a' l
          induction l generalizing a' with
          | nil =>
            intro ha' _
            simp only [buildRuns, List.cons.injEq, and_true]
            congr 3
            ext c
            simp only [Finset.mem_filter, codeU, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨hc1, hc2⟩
              have hbc : b < c := Fin.succ_lt_succ_iff.mp (lt_of_le_of_lt ha' hc2)
              rw [hf_eq_gt c hbc] at hc1
              exact ⟨hc1, hc2⟩
            · rintro ⟨hc1, hc2⟩
              have hbc : b < c := Fin.succ_lt_succ_iff.mp (lt_of_le_of_lt ha' hc2)
              rw [hf_eq_gt c hbc]
              exact ⟨hc1, hc2⟩
          | cons d l' ihl =>
            intro ha' hlgt
            simp only [buildRuns, List.cons.injEq]
            have hbd : b < d := hlgt d (List.mem_cons_self ..)
            refine ⟨?_, ihl d.succ (le_of_lt (Fin.succ_lt_succ_iff.mpr hbd))
              (fun c hc => hlgt c (List.mem_cons_of_mem _ hc))⟩
            congr 2
            have hUf : ((codeU f).filter fun x => a' < x.succ ∧ x < d) =
                ((codeU f').filter fun x => a' < x.succ ∧ x < d) := by
              ext c
              simp only [Finset.mem_filter, codeU, Finset.mem_univ, true_and]
              constructor
              · rintro ⟨hc1, hc2, hc3⟩
                have hbc : b < c := Fin.succ_lt_succ_iff.mp (lt_of_le_of_lt ha' hc2)
                rw [hf_eq_gt c hbc] at hc1
                exact ⟨hc1, hc2, hc3⟩
              · rintro ⟨hc1, hc2, hc3⟩
                have hbc : b < c := Fin.succ_lt_succ_iff.mp (lt_of_le_of_lt ha' hc2)
                rw [hf_eq_gt c hbc]
                exact ⟨hc1, hc2, hc3⟩
            have hVd : codeV f d = codeV f' d := by
              simp only [codeV, hf_eq_gt d hbd]
            rw [hUf, hVd]
        refine ⟨f, hfA, hfU, ?_⟩
        simp only [buildRuns, List.cons.injEq]
        refine ⟨?_, ?_⟩
        · have hS : insert a ((((codeU f).filter fun x => a < x.succ ∧ x < b) ∪ codeV f b).image Fin.succ) =
              r.toFinset := by
            ext y
            simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_union, Finset.mem_filter,
              List.mem_toFinset]
            constructor
            · rintro (rfl | ⟨x, ⟨hxU, hax, hxb⟩ | hxV, rfl⟩)
              · rw [← hr1head]; exact List.head_mem h1
              · simp only [codeU, Finset.mem_filter, Finset.mem_univ, true_and] at hxU
                have hne : x ≠ b := ne_of_lt hxb
                simp only [f, hne, hax, hxb, and_self, ↓reduceDIte, ↓reduceIte, Sum.inl.injEq,
                  decide_eq_true_eq] at hxU
                exact hxU
              · simp only [codeV, f, ↓reduceDIte, Vb, Finset.mem_filter, Finset.mem_univ,
                  true_and] at hxV
                exact hxV.2
            · intro hy
              cases r with
              | nil => exact absurd rfl h1
              | cons x xs =>
                simp only [List.head_cons] at hr1head
                subst x
                rcases List.mem_cons.mp hy with rfl | hyxs
                · exact Or.inl rfl
                · have hay : a < y := (List.pairwise_cons.mp hpw1).1 y hyxs
                  have hypos : 0 < y.val := by have : a.val < y.val := hay; omega
                  let c : Fin j := ⟨y.val - 1, by omega⟩
                  have hcs : c.succ = y := by ext; simp [c]; omega
                  refine Or.inr ⟨c, ?_, hcs⟩
                  by_cases hcb : c < b
                  · left
                    have hne : c ≠ b := ne_of_lt hcb
                    have hac : a < c.succ := by rwa [hcs]
                    refine ⟨?_, hac, hcb⟩
                    simp only [codeU, Finset.mem_filter, Finset.mem_univ, true_and]
                    change (if h : c = b then _ else if a < c.succ ∧ c < b then Sum.inl (decide (c.succ ∈ a :: xs)) else f' c) = Sum.inl true
                    simp only [hne, hac, hcb, and_self, ↓reduceDIte, ↓reduceIte]
                    simp [hcs, List.mem_cons_of_mem _ hyxs]
                  · right
                    simp only [codeV, f, ↓reduceDIte, Vb, Finset.mem_filter, Finset.mem_univ,
                      true_and]
                    exact ⟨not_lt.mp hcb, by rw [hcs]; exact List.mem_cons_of_mem _ hyxs⟩
          rw [hS]
          exact sort_toFinset_eq_of_pairwise r hpw1
        · rw [hbuild_eq b.succ rest' (le_refl _) (fun c hc => (List.pairwise_cons.mp hpw).1 c hc)]
          exact hf'build

private lemma runStarts_zero_eq {α : Type*} (runs : List (List α)) (h : 0 < (runStarts runs).length) :
    (runStarts runs)[0]'h = 0 := by
  cases runs with
  | nil => simp [runStarts] at h
  | cons r rs => rfl

private lemma zeroFlatWords_card_eq_code_card (n j k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) :
    (zeroFlatWords n j k hn).card =
    (Finset.univ.filter fun f : FlatCode j => totalX f = n - 1 ∧ totalY f = k - 1).card := by
  classical
  symm
  let codeToRuns : FlatCode j → List (List (Fin (j + 1))) :=
    fun f => buildRuns f 0 ((codeA f).sort (· ≤ ·))
  have hcode_props : ∀ f : FlatCode j,
      isRunDecomp (codeToRuns f) ∧
      (codeToRuns f).length = totalY f + 1 ∧
      (codeToRuns f).flatten.length = totalX f + 1 ∧
      runHeads (codeToRuns f) = 0 :: ((codeA f).sort (· ≤ ·)).map Fin.succ := by
    intro f
    have hpw : ((codeA f).sort (· ≤ ·)).Pairwise (· < ·) := sort_pairwise_lt (codeA f)
    have hgt : ∀ b ∈ (codeA f).sort (· ≤ ·), (0 : Fin (j + 1)) < b.succ := fun b _ => Fin.succ_pos b
    have hA : ∀ b ∈ (codeA f).sort (· ≤ ·), b ∈ codeA f :=
      fun b hb => (Finset.mem_sort (· ≤ ·)).mp hb
    refine ⟨buildRuns_isRunDecomp f 0 _ hpw hgt hA, ?_, ?_,
      buildRuns_heads f 0 _ hpw hgt hA⟩
    · rw [buildRuns_length, Finset.length_sort, codeA_card_eq_totalY]
    · rw [buildRuns_flatten_length f 0 _ hpw hgt hA, Finset.length_sort]
      have hUf : ((codeU f).filter fun x : Fin j => (0 : Fin (j + 1)) < x.succ) = codeU f := by
        ext x; simp [Fin.succ_pos]
      have hVsum : (((codeA f).sort (· ≤ ·)).map fun b => (codeV f b).card).sum =
          ∑ b ∈ codeA f, (codeV f b).card := by
        rw [← List.sum_toFinset _ ((codeA f).sort_nodup (· ≤ ·))]
        congr 1
        ext b
        simp
      rw [hUf, hVsum, totalX_eq_sum_parts]
      omega
  apply Finset.card_bij
    (fun f hf =>
      have hlen : (codeToRuns f).flatten.length = n := by
        have hx : totalX f = n - 1 := (Finset.mem_filter.mp hf).2.1
        have := (hcode_props f).2.2.1
        omega
      fun i : Fin n => (codeToRuns f).flatten[i.val]'(by omega))
  · intro f hf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
    rcases hcode_props f with ⟨hdec, hrl, hfl, hheads⟩
    have hlen : (codeToRuns f).flatten.length = n := by omega
    set w : Fin n → Fin (j + 1) := fun i => (codeToRuns f).flatten[i.val]'(by omega)
    have hofFn : List.ofFn w = (codeToRuns f).flatten := by
      apply List.ext_getElem (by simp [hlen])
      intro i hi1 hi2
      simp [w]
    rcases runDecomp_word_props (codeToRuns f) hdec w hofFn with ⟨hlc, hflat_iff⟩
    simp only [zeroFlatWords, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨?_, ?_, ?_⟩
    · have h0 := flatten_getElem_runStarts (codeToRuns f) hdec 0 (by omega)
      have hr0 : (runStarts (codeToRuns f))[0]'(by rw [runStarts_length]; omega) = 0 :=
        runStarts_zero_eq _ _
      have hh0 : (runHeads (codeToRuns f))[0]'(by rw [runHeads_length _ hdec]; omega) = 0 := by
        simp [hheads]
      change (codeToRuns f).flatten[0]'(by omega) = 0
      simpa [hr0, hh0] using h0
    · rw [hflat_iff, hheads, List.pairwise_cons]
      refine ⟨?_, ?_⟩
      · intro y hy
        rcases List.mem_map.mp hy with ⟨b, -, rfl⟩
        exact Fin.succ_pos b
      · rw [List.pairwise_map]
        exact (sort_pairwise_lt (codeA f)).imp (fun h => Fin.succ_lt_succ_iff.mpr h)
    · rw [hlc, hrl, hf.2]
      omega
  · intro f₁ hf₁ f₂ hf₂ hEq
    rcases hcode_props f₁ with ⟨hdec1, -, hfl1, hheads1⟩
    rcases hcode_props f₂ with ⟨hdec2, -, hfl2, hheads2⟩
    have hlen1 : (codeToRuns f₁).flatten.length = n := by
      have := (Finset.mem_filter.mp hf₁).2.1; omega
    have hlen2 : (codeToRuns f₂).flatten.length = n := by
      have := (Finset.mem_filter.mp hf₂).2.1; omega
    have hflat_eq : (codeToRuns f₁).flatten = (codeToRuns f₂).flatten := by
      apply List.ext_getElem (by omega)
      intro i hi1 hi2
      exact congrFun hEq ⟨i, by omega⟩
    have hruns_eq : codeToRuns f₁ = codeToRuns f₂ := by
      rw [← splitRuns_flatten_eq (codeToRuns f₁) hdec1,
          ← splitRuns_flatten_eq (codeToRuns f₂) hdec2, hflat_eq]
    have hheads_eq : runHeads (codeToRuns f₁) = runHeads (codeToRuns f₂) :=
      congrArg runHeads hruns_eq
    rw [hheads1, hheads2] at hheads_eq
    simp only [List.cons.injEq, true_and] at hheads_eq
    have hsort_eq : (codeA f₁).sort (· ≤ ·) = (codeA f₂).sort (· ≤ ·) :=
      List.map_injective_iff.mpr (Fin.succ_injective j) hheads_eq
    have hAeq : codeA f₁ = codeA f₂ := by
      ext c
      rw [← Finset.mem_sort (· ≤ ·), hsort_eq, Finset.mem_sort (· ≤ ·)]
    have hbuild_eq : buildRuns f₁ 0 ((codeA f₁).sort (· ≤ ·)) =
        buildRuns f₂ 0 ((codeA f₁).sort (· ≤ ·)) := by
      simpa [codeToRuns, hsort_eq] using hruns_eq
    have hinj := buildRuns_inj f₁ f₂ 0 ((codeA f₁).sort (· ≤ ·))
      (sort_pairwise_lt (codeA f₁))
      (fun b _ => Fin.succ_pos b)
      (fun b hb => (Finset.mem_sort (· ≤ ·)).mp hb)
      (fun b hb => by rw [← hAeq]; exact (Finset.mem_sort (· ≤ ·)).mp hb)
      hbuild_eq
    have hUeq : codeU f₁ = codeU f₂ := by
      have h1 : ((codeU f₁).filter fun x : Fin j => (0 : Fin (j + 1)) < x.succ) = codeU f₁ := by
        ext x; simp [Fin.succ_pos]
      have h2 : ((codeU f₂).filter fun x : Fin j => (0 : Fin (j + 1)) < x.succ) = codeU f₂ := by
        ext x; simp [Fin.succ_pos]
      rw [← h1, ← h2, hinj.1]
    funext c
    by_cases hcA : c ∈ codeA f₁
    · have hcA2 : c ∈ codeA f₂ := by rwa [← hAeq]
      have hVc : codeV f₁ c = codeV f₂ c := hinj.2 c ((Finset.mem_sort (· ≤ ·)).mpr hcA)
      simp only [codeA, Finset.mem_filter, Finset.mem_univ, true_and] at hcA hcA2
      cases h1 : f₁ c with
      | inl b => rw [h1] at hcA; simp at hcA
      | inr S₁ =>
        cases h2 : f₂ c with
        | inl b => rw [h2] at hcA2; simp at hcA2
        | inr S₂ =>
          simp only [codeV, h1, h2] at hVc
          exact congrArg Sum.inr (Subtype.ext hVc)
    · have hcA2 : c ∉ codeA f₂ := by rwa [← hAeq]
      simp only [codeA, Finset.mem_filter, Finset.mem_univ, true_and] at hcA hcA2
      cases h1 : f₁ c with
      | inr S => rw [h1] at hcA; simp at hcA
      | inl b₁ =>
        cases h2 : f₂ c with
        | inr S => rw [h2] at hcA2; simp at hcA2
        | inl b₂ =>
          have hUc : c ∈ codeU f₁ ↔ c ∈ codeU f₂ := by rw [hUeq]
          simp only [codeU, Finset.mem_filter, Finset.mem_univ, true_and, h1, h2, Sum.inl.injEq] at hUc
          cases b₁ <;> cases b₂ <;> simp_all
  · intro w hw
    simp only [zeroFlatWords, Finset.mem_filter, Finset.mem_univ, true_and] at hw
    rcases hw with ⟨hw0, hflat, hcnt⟩
    set L := List.ofFn w
    set runs := splitRuns L
    have hflat_L : runs.flatten = L := splitRuns_flatten L
    have hdec : isRunDecomp runs := splitRuns_isRunDecomp L
    rcases runDecomp_word_props runs hdec w hflat_L.symm with ⟨hlc, hflat_iff⟩
    have hhead_pw : (runHeads runs).Pairwise (· < ·) := hflat_iff.mp hflat
    have hrl : runs.length = k := by omega
    have hhlen : (runHeads runs).length = k := by rw [runHeads_length runs hdec, hrl]
    have hhead0 : (runHeads runs)[0]'(by omega) = 0 := by
      have h0 := flatten_getElem_runStarts runs hdec 0 (by omega)
      have hr0 : (runStarts runs)[0]'(by rw [runStarts_length]; omega) = 0 :=
        runStarts_zero_eq _ _
      have hL0 : runs.flatten[0]'(by rw [hflat_L]; simp [L]; exact hn) = w ⟨0, hn⟩ := by
        simp [hflat_L, L]
      rw [← h0]
      simpa [hr0, hL0] using hw0
    cases hh : runHeads runs with
    | nil => rw [hh] at hhlen; simp at hhlen; omega
    | cons h0 hrest =>
      have hh0_eq : h0 = 0 := by
        have := hhead0; simp [hh] at this; exact this
      subst hh0_eq
      rw [hh] at hhead_pw
      have hrest_pos : ∀ y ∈ hrest, (0 : Fin (j + 1)) < y := (List.pairwise_cons.mp hhead_pw).1
      let rest : List (Fin j) := hrest.pmap (fun y (hy : (0 : Fin (j + 1)) < y) => ⟨y.val - 1, by
        have hpos : 0 < y.val := hy; omega⟩) hrest_pos
      have hrest_map : rest.map Fin.succ = hrest := by
        apply List.ext_getElem (by simp [rest])
        intro idx h1 h2
        simp only [rest, List.getElem_map, List.getElem_pmap]
        ext
        simp only [Fin.val_succ]
        have hpos : 0 < hrest[idx].val := hrest_pos hrest[idx] (List.getElem_mem _)
        omega
      have hrest_pw : rest.Pairwise (· < ·) := by
        have hp := (List.pairwise_cons.mp hhead_pw).2
        rw [← hrest_map, List.pairwise_map] at hp
        exact hp.imp (fun h => Fin.succ_lt_succ_iff.mp h)
      have hheads_eq : runHeads runs = 0 :: rest.map Fin.succ := by rw [hh, hrest_map]
      rcases exists_code_of_runs runs hdec 0 rest hheads_eq hrest_pw (fun b _ => Fin.succ_pos b)
        with ⟨f, hfA, -, hfbuild⟩
      have hsort_eq : (codeA f).sort (· ≤ ·) = rest := by
        have htofin : rest.toFinset = codeA f := by
          ext c; simp [hfA c]
        rw [← htofin]
        exact sort_toFinset_eq_of_pairwise rest hrest_pw
      have hcr : codeToRuns f = runs := by
        simp only [codeToRuns, hsort_eq, hfbuild]
      rcases hcode_props f with ⟨-, hfrl, hffl, -⟩
      rw [hcr] at hfrl hffl
      have htx : totalX f = n - 1 := by
        have : runs.flatten.length = n := by rw [hflat_L]; simp [L]
        omega
      have hty : totalY f = k - 1 := by omega
      refine ⟨f, by simp [htx, hty], ?_⟩
      funext i
      simp only [hcr]
      simp [hflat_L, L]

theorem wishpool_solution : wishpool_target_prop := by
  intro n k hn hk
  rw [strictFubiniRunCount_eq_sum_surj n k hn]
  unfold strictFubiniRunFormula
  push_cast
  apply Finset.sum_congr rfl
  intro r _
  rw [surjFlatWords_incl_excl n r k hn]
  apply Finset.sum_congr rfl
  intro j _
  rw [zeroFlatWords_card_eq_code_card n j k hn hk, poly_coeff_eq_code_card j (n - 1) (k - 1)]
