-- Prove2me | solution 1 for GlobalTheory.PDForm.Lift.resMap_lift_pullbackBijectiveDegreesOneTwo
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T05:30:19.959599+00:00
-- url     : https://prove2.me/submissions/a6a84794-3573-4182-bf9f-86457213a0af

import Mathlib
import Definitions.hex_bb.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivPowerCompatTwoFormDerivativeCompOneForm
import Definitions.hex_15.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FilProperties
import Definitions.hex_25.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothSectionsMonoReductionAffineInf
import Definitions.hex_c5.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrystallineCohomologyComputedOnAffinePairsStatement
import Definitions.hex_da.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrystallineFormsRestrictionAffineLiftBijectiveStatement
import Definitions.hex_95.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HomSpecPointsLevelsStatement
import Definitions.hex_78.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrystallineForgetFormsBijectiveSiteAndPairsStatement
import Definitions.hex_91.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_H1BijectiveOfExhaustingFiltrationStatement
import Definitions.hex_82.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BijectiveRestrictionFourTermComplexOfExhaustionStatement
import Definitions.hex_61.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftRestrictionBijectiveLowDegrees
import Theorems.hex_01.hex_cf.Thm_GlobalTheory_PDForm_resMap_bij12_of_fnMap
import Theorems.hex_f7.hex_0b.Thm_GlobalTheory_PDForm_resMap_comp_bij12
import Theorems.hex_ac.hex_af.Thm_GlobalTheory_PDForm_Lift_resMap_toE_pullbackBijectiveDegreesOneTwo
import Theorems.hex_2c.hex_06.Thm_GlobalTheory_SmoothLift_Data_smooth_mono_inf
import Theorems.hex_4f.hex_57.Thm_GlobalTheory_T_fnMap_pullbackBijective12_kk_and_res
import Theorems.hex_71.hex_bd.Thm_GlobalTheory_T_pullbackBijective12_resMap_of_affine_inter


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry KaehlerDifferential DividedPowers ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.CxCoh GlobalTheory.PDA GlobalTheory.PDForm GlobalTheory.SmoothLift
open GlobalTheory GlobalTheory.PDForm
namespace GlobalTheory.PDForm
namespace Lift
theorem _root_.solution : ∀ (D : Data) (Λ : Lift D), ((KK D.κ D.t).resMap Λ.L).PullbackBijectiveDegreesOneTwo := by
  intro D Λ
  have hp := GlobalTheory.T.fnMap_pullbackBijective12_kk_and_res D.R D.I D.κ _ D.t _ D.i
  have hg := GlobalTheory.T.pullbackBijective12_resMap_of_affine_inter D.R D.I D.κ _ D.t _ D.i D.smooth_mono_inf.2.2
  exact resMap_comp_bij12 (KK D.κ D.t) (pE D.κ D.t D.i) Λ.toE
    (resMap_bij12_of_fnMap _ _ hp.1 hp.2 hg) (Lift.resMap_toE_pullbackBijectiveDegreesOneTwo D Λ)
end Lift
end GlobalTheory.PDForm
