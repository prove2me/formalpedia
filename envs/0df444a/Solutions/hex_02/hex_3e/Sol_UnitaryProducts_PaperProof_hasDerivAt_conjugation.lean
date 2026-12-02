-- Prove2me | solution 1 for UnitaryProducts.PaperProof.hasDerivAt_conjugation
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:55:08.696155+00:00
-- url     : https://prove2.me/submissions/80c01a01-d390-4968-a67e-e53ed08632f9

module
public import Definitions.hex_73.hex_7e.Def_UnitaryProducts_Prose_UnitStepsCorrector
public import Definitions.hex_28.hex_7e.Def_UnitaryProducts_Prose_UnitStepsWalks
public import Definitions.hex_9b.hex_4a.Def_UnitaryProducts_PaperProof_FactAdjoint
public import Theorems.hex_2b.hex_c4.Thm_UnitaryProducts_adL_apply
public import Theorems.hex_99.hex_a6.Thm_UnitaryProducts_commute_evol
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
open scoped Matrix.Norms.L2Operator
open Real Complex Set UnitaryProducts.Corrector
open UnitaryProducts.Paper UnitaryProducts.Paper.UnitStepsProse UnitaryProducts.Prose
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.PaperProof
theorem _root_.solution (Ω : 𝕄) {Y : ℝ → 𝕄} {Y' : 𝕄} {t : ℝ}
    (hY : HasDerivAt Y Y' t) :
    HasDerivAt (fun s ↦ evol Ω (-s) * Y s * evol Ω s)
      (evol Ω (-t) * (Y' + I • adL Ω (Y t)) * evol Ω t) t := by
  have hn : HasDerivAt (fun s : ℝ ↦ evol Ω (-s)) (I • (Ω * evol Ω (-t))) t := by
    refine ((hasDerivAt_evol Ω (-t)).scomp t (hasDerivAt_neg t)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv ?_
    simp only [smul_mul_assoc, neg_smul, neg_neg, one_smul, neg_mul]
  have hc : Ω * evol Ω (-t) = evol Ω (-t) * Ω := by
    have hh := (commute_evol Ω (-t)).eq
    simp only [smul_mul_assoc, mul_smul_comm] at hh
    exact (smul_right_injective 𝕄 (neg_ne_zero.mpr I_ne_zero)) hh
  refine (((hn.mul hY).mul (hasDerivAt_evol Ω t)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
  simp only [adL_apply, Pi.mul_apply, sub_mul, mul_sub, add_mul, mul_add,
    smul_mul_assoc, mul_smul_comm, smul_sub, neg_smul, neg_mul, mul_neg]
  rw [hc]
  simp only [mul_assoc]
  abel
end UnitaryProducts.PaperProof
