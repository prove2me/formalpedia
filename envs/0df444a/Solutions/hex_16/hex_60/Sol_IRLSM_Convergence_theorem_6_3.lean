-- Prove2me | solution 1 for IRLSM.Convergence.theorem_6_3
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:38:10.777168+00:00
-- url     : https://prove2.me/submissions/d0986a93-5ae2-4426-8ff3-31dad5fe20c2

import Mathlib
import Definitions.hex_74.hex_04.Def_IRLSM_Convergence_Basic

/-!
# Exact recovery and the rank null space property

Fornasier–Rauhut–Ward, arXiv:1010.2471v4, 6.3: exact recovery of every matrix of rank at most `k`
by nuclear norm minimization is equivalent to the rank null space property of order `k`.

The rank null space property is stated for arbitrary decompositions `H = H₁ + H₂` of a nonzero
kernel element, so the two conditions correspond to each other under the change of variables
`H = -X + Y`, `H₁ = -X`, `H₂ = Y`.  The proof only uses that the observation operator is additive
and odd (Step 1), and that the rank (Step 2) and the nuclear norm (Step 3) do not change under
`X ↦ -X`.  Steps 4 and 5 are the two directions of the equivalence.
-/

open HighDimStat.MatrixRank Matrix

open IRLSM.Convergence

/-- Step 1a: the observation operator is additive. -/
private lemma rnsp_observationOp_add {n p m : ℕ} (A : Fin m → Matrix (Fin n) (Fin p) ℝ)
    (X Y : Matrix (Fin n) (Fin p) ℝ) :
    observationOp A (X + Y) = observationOp A X + observationOp A Y := by
  funext l
  simp only [observationOp, traceInner, Matrix.add_apply, Pi.add_apply, mul_add,
    Finset.sum_add_distrib]

/-- Step 1b: the observation operator is odd. -/
private lemma rnsp_observationOp_neg {n p m : ℕ} (A : Fin m → Matrix (Fin n) (Fin p) ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) :
    observationOp A (-X) = -observationOp A X := by
  funext l
  simp only [observationOp, traceInner, Matrix.neg_apply, Pi.neg_apply, mul_neg,
    Finset.sum_neg_distrib]

/-- Step 2a: negation does not increase the rank, because `-X = X * (-1)` and the rank of a
product is at most the rank of its left factor. -/
private lemma rnsp_rank_neg_le {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) :
    (-X).rank ≤ X.rank := by
  have hmul : -X = X * (-1 : Matrix (Fin p) (Fin p) ℝ) := by
    rw [Matrix.mul_neg, Matrix.mul_one]
  rw [hmul]
  exact Matrix.rank_mul_le_left X (-1 : Matrix (Fin p) (Fin p) ℝ)

/-- Step 2b: negation does not change the rank. -/
private lemma rnsp_rank_neg {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) :
    (-X).rank = X.rank := by
  apply le_antisymm (rnsp_rank_neg_le X)
  have h : (- -X).rank ≤ (-X).rank := rnsp_rank_neg_le (-X)
  rw [neg_neg] at h
  exact h

/-- Step 3a: the ordered eigenvalues of a Hermitian matrix depend only on the matrix, not on the
proof that it is Hermitian. -/
private lemma rnsp_eigenvalues₀_congr {d : ℕ} {M N : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.IsHermitian) (hN : N.IsHermitian) (h : M = N) :
    hM.eigenvalues₀ = hN.eigenvalues₀ := by
  subst h
  rfl

/-- Step 3b: the nuclear norm is even, because `-X` and `X` have the same Gram matrix and hence
the same singular values. -/
private lemma rnsp_nuclearNorm_neg {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) :
    nuclearNorm (-X) = nuclearNorm X := by
  have hgram : (-X)ᴴ * (-X) = Xᴴ * X := by
    rw [Matrix.conjTranspose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
  have hev : (Matrix.posSemidef_conjTranspose_mul_self (-X)).1.eigenvalues₀ =
      (Matrix.posSemidef_conjTranspose_mul_self X).1.eigenvalues₀ :=
    rnsp_eigenvalues₀_congr _ _ hgram
  unfold nuclearNorm singularValues
  rw [hev]

theorem solution {n p m : ℕ} (A : Fin m → Matrix (Fin n) (Fin p) ℝ) (k : ℕ) :
    (∀ X : Matrix (Fin n) (Fin p) ℝ, X.rank ≤ k →
      ∀ Y : Matrix (Fin n) (Fin p) ℝ, observationOp A Y = observationOp A X → Y ≠ X →
        nuclearNorm X < nuclearNorm Y) ↔ RNSP A k := by
  unfold RNSP
  constructor
  · -- Step 4: exact recovery implies the rank null space property; take `X = -H₁`, `Y = H₂`.
    intro hrec H hker hH H₁ H₂ hdec hrank
    have hrank' : (-H₁).rank ≤ k := by
      rw [rnsp_rank_neg]
      exact hrank
    have hsum : observationOp A H₁ + observationOp A H₂ = 0 := by
      rw [← rnsp_observationOp_add, ← hdec, hker]
    have hobs : observationOp A H₂ = observationOp A (-H₁) := by
      rw [rnsp_observationOp_neg]
      exact eq_neg_of_add_eq_zero_right hsum
    have hne : H₂ ≠ -H₁ := by
      intro h
      apply hH
      rw [hdec, h, add_neg_cancel]
    have hlt : nuclearNorm (-H₁) < nuclearNorm H₂ := hrec (-H₁) hrank' H₂ hobs hne
    rw [rnsp_nuclearNorm_neg] at hlt
    exact hlt
  · -- Step 5: the rank null space property implies exact recovery; take `H = -X + Y`.
    intro hR X hX Y hobs hne
    have hker : observationOp A (-X + Y) = 0 := by
      rw [rnsp_observationOp_add, rnsp_observationOp_neg, hobs, neg_add_cancel]
    have hH : -X + Y ≠ 0 := by
      intro h
      apply hne
      exact (neg_add_eq_zero.mp h).symm
    have hrank' : (-X).rank ≤ k := by
      rw [rnsp_rank_neg]
      exact hX
    have hlt : nuclearNorm (-X) < nuclearNorm Y := hR (-X + Y) hker hH (-X) Y rfl hrank'
    rw [rnsp_nuclearNorm_neg] at hlt
    exact hlt
