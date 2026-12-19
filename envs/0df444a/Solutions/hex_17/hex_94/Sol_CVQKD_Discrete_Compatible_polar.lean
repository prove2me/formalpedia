-- Prove2me | solution 1 for CVQKD.Discrete.Compatible.polar
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:27:33.43457+00:00
-- url     : https://prove2.me/submissions/0600f380-f408-4ee6-a574-badaee5ac29f

import Definitions.hex_6d.hex_f6.Def_CVQKD_Discrete_Projection_Pair
import Definitions.hex_44.hex_7a.Def_CVQKD_Discrete_Projection_Shrink
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Theorems.hex_bc.hex_c9.Thm_CVQKD_Discrete_pair_trace
import Theorems.hex_2d.hex_bb.Thm_CVQKD_Energy_norm_le_trace_of_positive_add_sub

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory Filter TopologicalSpace InnerProductSpace ContinuousLinearMap
open CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Components CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Operator CVQKD.Resolution
open CVQKD
open CVQKD.Discrete
variable {I J : Type*} {G H : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [CompleteSpace G] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
open CVQKD.Invariant CVQKD.Parallel.Reconciliation
variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [MeasurableSpace X] {μ : Measure X} [Fintype J] {n m l : ℕ}
open CVQKD.Energy
variable {x y d : HermitianTC H}
open CVQKD.Discrete.Compatible

theorem solution (h : Compatible x y d) (a b : ℝ) {t : ℝ} (ht : 0 < t) :
    2 * ‖a^2 • x - b^2 • y‖ ≤
      t * (2 * (a^2 * realTrace x + b^2 * realTrace y)) +
        t⁻¹ * realTrace (pairForm x y d a b) := by
  let D := pairForm x y d a b + t^2 • pairForm x y d a (-b)
  let N := a^2 • x - b^2 • y
  have hp : Positive (D + (2*t) • N) := by
    have he : D + (2*t) • N = pairForm x y d (a*(1+t)) (b*(1-t)) := by
      unfold D N pairForm
      module
    rw [he]
    exact h _ _
  have hm : Positive (D - (2*t) • N) := by
    have he : D - (2*t) • N = pairForm x y d (a*(1-t)) (b*(1+t)) := by
      unfold D N pairForm
      module
    rw [he]
    exact h _ _
  have hh := norm_le_trace_of_positive_add_sub hp hm
  rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ 2*t)] at hh
  have hz : realTrace (pairForm x y d a (-b)) ≤
      2*(a^2*realTrace x + b^2*realTrace y) := by
    have hf := (h a b).trace_nonneg
    rw [pair_trace] at hf ⊢
    linarith
  unfold D at hh
  rw [map_add,map_smul,smul_eq_mul] at hh
  apply (mul_le_mul_iff_right₀ ht).mp
  rw [mul_add,← mul_assoc t t⁻¹,mul_inv_cancel₀ ht.ne',one_mul]
  change t * (2 * ‖N‖) ≤ _
  linarith [mul_le_mul_of_nonneg_left hz (sq_nonneg t)]
