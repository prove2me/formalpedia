-- Prove2me | solution 1 for PI.HwFix.UnitaryGroupMassFormula.coeffs_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T02:26:59.875115+00:00
-- url     : https://prove2.me/submissions/f39ddb38-fa40-4cfa-9a00-183e3cd0740b

import Mathlib
import Definitions.hex_96.hex_cc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightFixedVectors_MonomialMemGe

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open PI PI.HwFix PI.HwFix.UnitaryGroupMassFormula
variable {σ : Type*} {K : Type*} [Field K]
namespace PI.HwFix.UnitaryGroupMassFormula
theorem _root_.solution [Infinite K] {V : Type*} [AddCommGroup V] [Module K V] (S : Submodule K V) (N : ℕ) (f : ℕ → V)
    (h : ∀ s : K, s ≠ 0 → ∑ k ∈ Finset.range N, s ^ k • f k ∈ S) (k : ℕ) (hk : k < N) : f k ∈ S := by
  rw [← Submodule.Quotient.mk_eq_zero, ← Module.forall_dual_apply_eq_zero_iff K]
  intro ψ
  let p : Polynomial K := ∑ j ∈ Finset.range N, Polynomial.C (ψ (Submodule.Quotient.mk (f j))) * Polynomial.X ^ j
  have hp : p = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply Set.Infinite.mono _ ((Set.finite_singleton (0 : K)).infinite_compl)
    intro s hs
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hs
    have h1 : S.mkQ (∑ k ∈ Finset.range N, s ^ k • f k) = 0 := (Submodule.Quotient.mk_eq_zero S).2 (h s hs)
    have h2 := congrArg ψ h1
    rw [map_sum, map_sum, map_zero] at h2
    simp only [map_smul, Submodule.mkQ_apply, smul_eq_mul] at h2
    show Polynomial.IsRoot p s
    rw [Polynomial.IsRoot.def]
    simp only [p, Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X]
    rw [← h2]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_comm]
  have h3 := congrArg (fun q => Polynomial.coeff q k) hp
  simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one,
    mul_zero, Polynomial.coeff_zero] at h3
  rw [Finset.sum_ite_eq] at h3
  simpa [Finset.mem_range.mpr hk] using h3
end PI.HwFix.UnitaryGroupMassFormula
