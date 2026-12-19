-- Prove2me | solution 1 for UpperTheory.CBC.SatakeParameterExistence.of_fin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-19T00:32:07.573359+00:00
-- url     : https://prove2.me/submissions/1a4fc16e-b2ea-4f36-9ecc-ecebca0f9d33

import Definitions.hex_87.hex_94.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CyclicBaseChange_SConjSpaceC
import Definitions.hex_89.hex_94.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_HeckeAdjoints_SatLocFree
import Definitions.hex_16.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspidalGLLocalComponentsEventuallySatake
import Definitions.hex_23.hex_02.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CyclicBaseChange_P_SSatEx
import Theorems.hex_f8.hex_c7.Thm_UpperTheory_CBC_SatakeParameterExistence_re
import Theorems.hex_df.hex_47.Thm_UpperTheory_CBC_SatakeParameterExistence_cx
import Theorems.hex_9f.hex_09.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hF
import Theorems.hex_eb.hex_87.Thm_GlobalTheory_Fc_Built_intro
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_10.hex_d7.Thm_GlobalTheory_Svd_StdTie_intro
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CuspRep
open UpperTheory UpperTheory.CBC UpperTheory.CBC.SatakeParameterExistence
namespace UpperTheory.CBC.SatakeParameterExistence
theorem _root_.solution (hF : GlobalTheory.Published.AutomorphicFormsFiniteGL) : UpperTheory.CBC.SSatEx := by
  intro F _ _ n π
  match π with
  | @Cusp.cx _ _ _ _ hC π => exact cx hF n π
  | @Cusp.re _ _ _ _ hR π => exact re n π
end UpperTheory.CBC.SatakeParameterExistence
