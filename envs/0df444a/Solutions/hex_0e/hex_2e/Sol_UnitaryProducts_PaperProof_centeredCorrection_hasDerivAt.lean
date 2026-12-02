-- Prove2me | solution 1 for UnitaryProducts.PaperProof.centeredCorrection_hasDerivAt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:29:54.171248+00:00
-- url     : https://prove2.me/submissions/28ced60f-1447-416a-bb90-44f21ced2760

module
public import Definitions.hex_ae.hex_f5.Def_UnitaryProducts_PaperProof_ClosedCellCorrector
public import Definitions.hex_09.hex_34.Def_UnitaryProducts_Comparison_EndpointComparison
public import Definitions.hex_bf.hex_0a.Def_UnitaryProducts_PaperProof_GeneralSeries
public import Definitions.hex_e1.hex_1c.Def_UnitaryProducts_Corrector_PartialFractions
public import Definitions.hex_50.hex_14.Def_UnitaryProducts_PaperProof_IntegralCell
public import Theorems.hex_99.hex_a6.Thm_UnitaryProducts_commute_evol
public import Theorems.hex_c2.hex_5b.Thm_UnitaryProducts_continuous_evol
public import Theorems.hex_13.hex_71.Thm_UnitaryProducts_evol_add
public import Theorems.hex_3a.hex_90.Thm_UnitaryProducts_evol_zero
public import Theorems.hex_5f.hex_d2.Thm_UnitaryProducts_hasDerivAt_evol
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Dressed
open UnitaryProducts.Paper UnitaryProducts.Paper.UnitStepsProse
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
attribute [local instance] matrixCStarAlgebra
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.PaperProof
theorem _root_.solution (Ω D C : 𝕄) (t : ℝ) :
    HasDerivAt (centeredCorrection Ω D C)
      (t • D - I • (Ω * centeredCorrection Ω D C t - centeredCorrection Ω D C t * Ω)) t := by
  have hc : Continuous (fun s : ℝ ↦ s • (evol Ω (-s) * D * evol Ω s)) := by
    exact continuous_id.smul
      ((((continuous_evol Ω).comp continuous_neg).mul continuous_const).mul (continuous_evol Ω))
  have hp := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have hn : HasDerivAt (fun s : ℝ ↦ evol Ω (-s)) (I • (Ω * evol Ω (-t))) t := by
    refine (((hasDerivAt_evol Ω (-t)).scomp t (hasDerivAt_neg t)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
    simp only [smul_mul_assoc, neg_smul, neg_neg, one_smul, neg_mul]
  have hinv : evol Ω t * evol Ω (-t) = 1 := by rw [← evol_add, add_neg_cancel, evol_zero]
  have hcomm := ((Commute.smul_left_iff₀ (neg_ne_zero.mpr I_ne_zero)).mp
    (commute_evol Ω (-t))).eq.symm
  have he : evol Ω t * (t • (evol Ω (-t) * D * evol Ω t)) * evol Ω (-t) = t • D := by
    simp only [mul_smul_comm, smul_mul_assoc, ← mul_assoc, hinv, one_mul]
    rw [mul_assoc D, hinv, mul_one]
  refine ((((hasDerivAt_evol Ω t).mul
    ((hasDerivAt_const t C).add hp)).mul hn).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
  try dsimp only [Pi.add_apply, Pi.mul_apply]
  rw [zero_add, add_mul, mul_add, he, centeredCorrection]
  simp only [mul_smul_comm, smul_sub, neg_smul, mul_assoc]
  rw [← hcomm]
  simp only [mul_add, add_mul, smul_add, smul_mul_assoc, neg_mul, mul_assoc]
  abel
end UnitaryProducts.PaperProof
