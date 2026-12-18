-- Prove2me | solution 1 for GlobalTheory.ArithmeticHeightTower.Read1.heights_of_form_mix
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T22:33:51.963945+00:00
-- url     : https://prove2.me/submissions/0e63209c-9abc-4e2a-be92-2d5d577f5fe5

import Mathlib
import Definitions.hex_36.hex_93.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ArakelovCycleHeights_ExistsMetricExtB
import Definitions.hex_ed.hex_ee.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ArakelovCycleHeights_HeightsOfFormMix
import Theorems.hex_a1.hex_cc.Thm_Formalism_L2_DIV_IsAbsIrrChar_isIntegral
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_d5.hex_c6.Thm_GlobalTheory_Amb_isIntegral_mp
import Theorems.hex_66.hex_64.Thm_GlobalTheory_ArithmeticHeightTower_Read1_form
import Theorems.hex_a0.hex_dd.Thm_GlobalTheory_ArithmeticHeightTower_Read1_isArithVar_mpZ
import Theorems.hex_71.hex_04.Thm_GlobalTheory_ArithmeticHeightTower_Read1_isArithVar_qp
import Theorems.hex_f6.hex_64.Thm_GlobalTheory_ArithmeticHeightTower_Read1_mix
import Theorems.hex_ec.hex_c8.Thm_GlobalTheory_Degen_FormOnto_Rel_form
import Theorems.hex_4a.hex_60.Thm_GlobalTheory_Degen_FormalEmb_Rel_form
import Theorems.hex_6d.hex_f1.Thm_GlobalTheory_DvrModel_isIntegral
import Theorems.hex_64.hex_c5.Thm_GlobalTheory_FormCorr_Rel_form
import Theorems.hex_3d.hex_ae.Thm_GlobalTheory_IsAffineQuotient_isIntegral
import Theorems.hex_80.hex_53.Thm_GlobalTheory_Retract_isIntegral
import Theorems.hex_d8.hex_68.Thm_GlobalTheory_T_arithHeightsAndForms_of_intersection_and_inductive
import Theorems.hex_b0.hex_21.Thm_GlobalTheory_Unif_PolyStep_Rel_form
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine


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
open CategoryTheory AlgebraicGeometry Limits TopologicalSpace Set MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.ProjSpace GlobalTheory.Points GlobalTheory.CxPts GlobalTheory.Cartier GlobalTheory.ArInt GlobalTheory.TwistTop
open GroundTheory.Arith.SchemeCoh GroundTheory.Arith.SchemeCoh.ProjSpace
open GlobalTheory GlobalTheory.ArithmeticHeightTower GlobalTheory.ArithmeticHeightTower.Read1
open GlobalTheory.Amb GlobalTheory.Published GlobalTheory.Published.Amb
namespace GlobalTheory.ArithmeticHeightTower.Read1
theorem _root_.solution (HF : FormZ) (HM : MixZ) : HeightsZ ∧ HeightsQ := by
  have H := GlobalTheory.T.arithHeightsAndForms_of_intersection_and_inductive (form HF) (mix HM)
  refine ⟨fun m n M _ => ?_, fun n' m n M _ => ?_⟩
  · have := isIntegral_mp ℤ m n
    exact (H ℤ _ _ _ (isArithVar_mpZ m n)).1 M
  · have := (isArithVar_qp n' m n).isIntegral
    exact (H ℤ _ _ _ (isArithVar_qp n' m n)).1 _
end GlobalTheory.ArithmeticHeightTower.Read1
