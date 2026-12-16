-- Prove2me | solution 1 for KroneckerNorm.l2_opNorm_kronecker_one
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-16T02:46:28.60225+00:00
-- url     : https://prove2.me/submissions/73257d06-d526-48f7-8b99-74a06e400707

import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 2000000

open scoped Matrix ComplexConjugate Kronecker Matrix.Norms.L2Operator

namespace LIBKR

variable {m m' o : Type} [Fintype m] [Fintype m'] [DecidableEq m'] [Fintype o] [DecidableEq o]

/-- The `k`-slice of a vector indexed by a product. -/
noncomputable def slice (w : m' × o → ℂ) (k : o) : EuclideanSpace ℂ m' := WithLp.toLp 2 (fun i => w (i, k))

/-- Matrix-vector product packaged back into Euclidean space. -/
noncomputable def mv (A : Matrix m m' ℂ) (x : EuclideanSpace ℂ m') : EuclideanSpace ℂ m :=
  (EuclideanSpace.equiv m ℂ).symm (A *ᵥ WithLp.ofLp x)

theorem norm_mv_le (A : Matrix m m' ℂ) (x : EuclideanSpace ℂ m') :
    ‖mv A x‖ ≤ ‖A‖ * ‖x‖ := Matrix.l2_opNorm_mulVec A x

theorem mv_apply (A : Matrix m m' ℂ) (x : EuclideanSpace ℂ m') (i : m) :
    mv A x i = (A *ᵥ WithLp.ofLp x) i := rfl

theorem mulVec_kronecker_one (A : Matrix m m' ℂ) (w : m' × o → ℂ) (i : m) (k : o) :
    ((A ⊗ₖ (1 : Matrix o o ℂ)) *ᵥ w) (i, k) = (A *ᵥ WithLp.ofLp (slice w k)) i := by
  rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun i' _ => ?_)
  rw [Finset.sum_eq_single k]
  · simp [Matrix.kronecker_apply, slice]
  · intro b _ hb
    simp [Matrix.kronecker_apply, Matrix.one_apply, Ne.symm hb]
  · intro h; exact absurd (Finset.mem_univ k) h

/-- **Tensoring with an identity does not increase the L2 operator norm.** -/
theorem specNorm_kronecker_one (A : Matrix m m' ℂ) :
    ‖A ⊗ₖ (1 : Matrix o o ℂ)‖ ≤ ‖A‖ := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) ?_
  intro v
  have hap : ((Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap)
      (A ⊗ₖ (1 : Matrix o o ℂ))) v
      = (EuclideanSpace.equiv (m × o) ℂ).symm
          ((A ⊗ₖ (1 : Matrix o o ℂ)) *ᵥ WithLp.ofLp v) := rfl
  rw [hap, EuclideanSpace.norm_eq]
  have hsplit : (∑ p : m × o, ‖((EuclideanSpace.equiv (m × o) ℂ).symm
      ((A ⊗ₖ (1 : Matrix o o ℂ)) *ᵥ WithLp.ofLp v)) p‖ ^ 2)
      = ∑ k : o, ‖mv A (slice (WithLp.ofLp v) k)‖ ^ 2 := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    conv_rhs => rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [mv_apply, ← mulVec_kronecker_one A (WithLp.ofLp v) i k]
    rfl
  rw [hsplit]
  have hsum : (∑ k : o, ‖mv A (slice (WithLp.ofLp v) k)‖ ^ 2) ≤ ‖A‖ ^ 2 * ‖v‖ ^ 2 := by
    have hterm : ∀ k : o, ‖mv A (slice (WithLp.ofLp v) k)‖ ^ 2
        ≤ ‖A‖ ^ 2 * ‖slice (WithLp.ofLp v) k‖ ^ 2 := by
      intro k
      calc ‖mv A (slice (WithLp.ofLp v) k)‖ ^ 2
          ≤ (‖A‖ * ‖slice (WithLp.ofLp v) k‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (norm_mv_le A _) 2
        _ = ‖A‖ ^ 2 * ‖slice (WithLp.ofLp v) k‖ ^ 2 := by ring
    refine le_trans (Finset.sum_le_sum (fun k _ => hterm k)) ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left (le_of_eq ?_) (by positivity)
    conv_rhs => rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
    rfl
  calc Real.sqrt (∑ k : o, ‖mv A (slice (WithLp.ofLp v) k)‖ ^ 2)
      ≤ Real.sqrt (‖A‖ ^ 2 * ‖v‖ ^ 2) := Real.sqrt_le_sqrt hsum
    _ = ‖A‖ * ‖v‖ := by
        rw [show ‖A‖ ^ 2 * ‖v‖ ^ 2 = (‖A‖ * ‖v‖) ^ 2 by ring, Real.sqrt_sq (by positivity)]

end LIBKR

theorem solution {m m' o : Type} [Fintype m] [Fintype m'] [DecidableEq m'] [Fintype o]
    [DecidableEq o] (A : Matrix m m' ℂ) :
    ‖A ⊗ₖ (1 : Matrix o o ℂ)‖ ≤ ‖A‖ :=
  LIBKR.specNorm_kronecker_one A
