import Mathlib

def strictFubiniIsRanking {n : ℕ} (ranking : Fin n → Fin n) : Prop :=
  ∀ i : Fin n,
    (ranking i).val = (Finset.univ.filter fun p : Fin n => ranking p < ranking i).card

def strictFubiniIsRunLeader {n : ℕ} (ranking : Fin n → Fin n) (i : Fin n) : Prop :=
  ∀ p : Fin n, p.val + 1 = i.val → ranking i ≤ ranking p

noncomputable def strictFubiniRunCount (n k : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter fun ranking : Fin n → Fin n =>
    strictFubiniIsRanking ranking ∧
    (∀ i j : Fin n, i < j →
      strictFubiniIsRunLeader ranking i → strictFubiniIsRunLeader ranking j →
      ranking i < ranking j) ∧
    (Finset.univ.filter (strictFubiniIsRunLeader ranking)).card = k).card

noncomputable def strictFubiniRankPoly (j : ℕ) : Polynomial (Polynomial ℤ) :=
  Finset.prod (Finset.range j) (fun i =>
    1 + Polynomial.X *
      (1 + Polynomial.C (Polynomial.X : Polynomial ℤ) *
        ((1 + Polynomial.X) ^ (i + 1) - 1)))

noncomputable def strictFubiniRunFormula (n k : ℕ) : ℤ :=
  Finset.sum (Finset.range n) (fun r =>
    Finset.sum (Finset.range (r + 1)) (fun j =>
      (-1 : ℤ) ^ (r - j) * (Nat.choose r j : ℤ) *
        ((strictFubiniRankPoly j).coeff (n - 1)).coeff (k - 1)))

def wishpool_target_prop : Prop :=
  ∀ n k : ℕ, 1 ≤ n → 1 ≤ k →
    (strictFubiniRunCount n k : ℤ) = strictFubiniRunFormula n k
