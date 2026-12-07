-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.branching_remainder_compensated
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T13:50:21.201596+00:00
-- url     : https://prove2.me/submissions/da941258-0c88-4e44-8623-382a9f51de2a

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Theorems.hex_26.hex_18.Thm_Kyprianou_Ch10_Grey_branching_psi_continuous_convex
import Theorems.hex_cd.hex_56.Thm_Kyprianou_Ch10_Grey_finite_slope_value

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

theorem solution (T : Mechanism.Parameters) (hk : T.killing = 0)
    (hM : FiniteLargeJumpFirstMoment T) (ρ : ℝ)
    (hr : HasRightSlope (Mechanism.psi T) (ρ : EReal)) (q : Time) :
    let f := fun z : Time => Real.exp (-((q : ℝ)*(z : ℝ))) - 1 + (q : ℝ)*(z : ℝ)
    Integrable f T.jumps ∧
      Mechanism.psi T q - ρ*(q : ℝ) =
        (T.gaussianVariance : ℝ)*(q : ℝ)^2/2 + ∫ z, f z ∂T.jumps ∧
      0 ≤ Mechanism.psi T q - ρ*(q : ℝ) := by
  let f := fun z : Time => Real.exp (-((q : ℝ)*(z : ℝ))) - 1 + (q : ℝ)*(z : ℝ)
  let A := Ici (1 : Time)
  let k := fun z : Time => (z : ℝ)
  have hkI : Integrable k (T.jumps.restrict A) := by
    apply (lintegral_ofReal_ne_top_iff_integrable NNReal.continuous_coe.measurable.aestronglyMeasurable
      (Eventually.of_forall fun z : Time => z.coe_nonneg)).mp
    simpa [A,k] using hM.ne
  have H : f = fun z => Mechanism.jumpIntegrand q z + A.indicator (fun z => (q : ℝ)*k z) z := by
    funext z
    by_cases hz : z < 1
    · have hz' : z ∉ A := by simpa [A] using hz
      simp [f,k,Mechanism.jumpIntegrand,hz,indicator_of_notMem hz']
    · have hz' : z ∈ A := le_of_not_gt hz
      simp [f,k,Mechanism.jumpIntegrand,hz,indicator_of_mem hz']
  have hcomp := (Kyprianou.Ch10.Grey.branching_psi_continuous_convex T).1 q
  have hTail : Integrable (A.indicator fun z => (q : ℝ)*k z) T.jumps :=
    (integrable_indicator_iff measurableSet_Ici).mpr (hkI.const_mul _)
  have hf : Integrable f T.jumps := by rw [H]; exact hcomp.add hTail
  have hE : Mechanism.psi T q - ρ*(q : ℝ) =
      (T.gaussianVariance : ℝ)*(q : ℝ)^2/2 + ∫ z, f z ∂T.jumps := by
    unfold Mechanism.psi
    rw [hk,Kyprianou.Ch10.Grey.finite_slope_value T hM ρ hr,H,integral_add hcomp hTail,
      integral_indicator measurableSet_Ici,integral_const_mul]
    change -(↑(0 : Time) : ℝ) - T.drift * (q : ℝ) + _ + _ -
      (-T.drift - ∫ z in A, k z ∂T.jumps) * (q : ℝ) = _
    simp only [NNReal.coe_zero,neg_zero,zero_sub]
    ring
  refine ⟨hf,hE,?_⟩
  rw [hE]
  refine add_nonneg (by positivity) (integral_nonneg fun z => ?_)
  dsimp [f]
  linarith [Real.add_one_le_exp (-((q : ℝ)*(z : ℝ)))]
