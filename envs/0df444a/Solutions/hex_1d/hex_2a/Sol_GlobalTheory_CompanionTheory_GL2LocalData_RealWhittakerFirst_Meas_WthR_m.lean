-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GL2LocalData.RealWhittakerFirst.Meas.WthR_m
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T15:29:44.535414+00:00
-- url     : https://prove2.me/submissions/6315404b-875c-4dcb-961d-ad90fb6607ae

import Mathlib
import Definitions.hex_1e.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Sec2
import Definitions.hex_2a.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MeasurableRealIntegrands
import Theorems.hex_f2.hex_72.Thm_GlobalTheory_CompanionTheory_GL2LocalData_RealWhittakerFirst_Meas_cR
import Theorems.hex_13.hex_78.Thm_GlobalTheory_CompanionTheory_GL2LocalData_RealWhittakerFirst_Meas_det_m
import Theorems.hex_43.hex_54.Thm_GroundTheory_Automorphic_Reduction_IsUnitriangular_mul
import Theorems.hex_96.hex_0f.Thm_GroundTheory_Automorphic_Spherical_Bdd_add
import Theorems.hex_ca.hex_2c.Thm_GroundTheory_Automorphic_Spherical_Bdd_mul
import Theorems.hex_5a.hex_0f.Thm_GroundTheory_Automorphic_Spherical_MBdd_mul
import Theorems.hex_98.hex_11.Thm_GroundTheory_LocalField_CongrData_add
import Theorems.hex_3d.hex_56.Thm_GroundTheory_LocalField_IsCharacter_add
import Theorems.hex_af.hex_3d.Thm_GroundTheory_LocalField_IsCharacter_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Complex Ad3 Ad3.LR Ad3.K.GL2LocalData Ad3.K.GL2LocalData.WR GlobalTheory.CompanionTheory.GL2LocalData.RealWhittakerFirst
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GL2LocalData GlobalTheory.CompanionTheory.GL2LocalData.RealWhittakerFirst GlobalTheory.CompanionTheory.GL2LocalData.RealWhittakerFirst.Meas
variable {α : Type*} [MeasurableSpace α]
namespace GlobalTheory.CompanionTheory.GL2LocalData.RealWhittakerFirst.Meas
theorem _root_.solution (n : ℤ) {G : α → GL (Fin 2) ℝ} (hG : MM fun a => (G a).val) :
    Measurable fun a => WthR n (G a) := by
  unfold WthR
  have hd : Measurable fun a => ((G a).val).det := det_m hG
  have hq : Measurable fun a => (((G a).val 1 1 : ℂ) + Complex.I * ((G a).val 1 0 : ℂ)) :=
    (cR (hG 1 1)).add ((cR (hG 1 0)).const_mul _)
  have hp : Measurable fun a => (((G a).val 0 1 : ℂ) + Complex.I * ((G a).val 0 0 : ℂ)) :=
    (cR (hG 0 1)).add ((cR (hG 0 0)).const_mul _)
  refine Measurable.ite (measurableSet_lt measurable_const hd) ?_ measurable_const
  refine (((cR hd).pow_const _).mul (hq.pow_const _)).mul ?_
  exact Complex.measurable_exp.comp ((hp.div hq).const_mul _)
end GlobalTheory.CompanionTheory.GL2LocalData.RealWhittakerFirst.Meas
