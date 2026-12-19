-- Prove2me | solution 1 for CVQKD.Discrete.rankSum_le
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:19:51.386952+00:00
-- url     : https://prove2.me/submissions/bee23ebc-ab2c-4a7e-99c8-38c462a5981d

import Definitions.hex_3e.hex_c9.Def_CVQKD_Discrete_Gaussian_Input
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory Filter TopologicalSpace InnerProductSpace ContinuousLinearMap
open CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Components CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Operator CVQKD.Resolution
open CVQKD
open CVQKD.Discrete
variable {m n : ℕ} {M H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]
variable {I : Type*} [Fintype I]

theorem solution (q : I → H) (W : Space (Fin n) →L[ℂ] H)
    (c : ℝ) (hb : ∀ x, ∑ i, ‖inner ℂ (q i) x‖^2 ≤ c * ‖adjoint W x‖^2) :
    (∑ i, rankOne ℂ (q i) (q i)) ≤ c • (W ∘L adjoint W) := by
  rw [ContinuousLinearMap.le_def,isPositive_iff_complex]
  intro x
  have he (i : I) : inner ℂ ((rankOne ℂ (q i) (q i)) x) x =
      ((‖inner ℂ (q i) x‖^2 : ℝ) : ℂ) := by
    rw [rankOne_apply,inner_smul_left, mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  have hw : inner ℂ ((W ∘L adjoint W) x) x = ((‖adjoint W x‖^2 : ℝ) : ℂ) := by
    rw [comp_apply,← adjoint_inner_right,inner_self_eq_norm_sq_to_K]
    push_cast
    rfl
  let T := c • (W ∘L adjoint W) - ∑ i, rankOne ℂ (q i) (q i)
  have heq : inner ℂ (T x) x =
      ((c * ‖adjoint W x‖^2 - ∑ i, ‖inner ℂ (q i) x‖^2 : ℝ) : ℂ) := by
    change inner ℂ (((c:ℂ) • ((W ∘L adjoint W) x)) - (∑ i, rankOne ℂ (q i) (q i)) x) x = _
    rw [inner_sub_left,inner_smul_left,Complex.conj_ofReal,hw,sum_apply,
      sum_inner,Complex.ofReal_sub,Complex.ofReal_sum,Complex.ofReal_mul]
    simp_rw [he]
  change ((inner ℂ (T x) x).re : ℂ) = inner ℂ (T x) x ∧ 0 ≤ (inner ℂ (T x) x).re
  rw [heq,Complex.ofReal_re]
  exact ⟨rfl,sub_nonneg.mpr (hb x)⟩
