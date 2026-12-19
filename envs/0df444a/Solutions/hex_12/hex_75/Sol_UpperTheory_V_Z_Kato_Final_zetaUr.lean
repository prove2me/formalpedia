-- Prove2me | solution 1 for UpperTheory.V.Z.Kato.Final.zetaUr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-18T23:36:29.303352+00:00
-- url     : https://prove2.me/submissions/868f3331-982e-48da-986f-bee0b7f80070

import Definitions.hex_db.hex_01.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_FrobeniusHodgeTateLaws_KatoGlobalUnitLawOfSmoothedClasses
import Definitions.hex_02.hex_88.Def_Development_AutomorphicArithmetic_Foundations_IwahoriReduction_LangPolynomials_NormFactorLeOne
import Definitions.hex_90.hex_38.Def_Development_AutomorphicArithmetic_Foundations_IwahoriReduction_NormProducts_AdmissibleWeightedDataMonoCoef
import Definitions.hex_ca.hex_7a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_SmoothedZetaClasses_SmoothedZetaClassHodgeTateLaw
import Definitions.hex_8e.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsAdmissibleHeckeProjectionNonvanishingStatement
import Definitions.hex_b4.hex_67.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_UnramifiedZeta_ZetaUr
import Theorems.hex_a5.hex_4f.Thm_GlobalTheory_KZ_zetaUr_of_halves2
import Theorems.hex_2e.hex_a3.Thm_GlobalTheory_T_exists_admissible_hecke_projection_nonvanishing
import Theorems.hex_a0.hex_a9.Thm_UpperTheory_Kd_C7_pLocu
import Theorems.hex_84.hex_a7.Thm_UpperTheory_Kd_K4_kato_eulerSystem_integrality
import Theorems.hex_47.hex_d9.Thm_UpperTheory_V_Z_Kato_Joint_kato_global_unit_law_of_smoothed_classes
import Theorems.hex_ed.hex_b9.Thm_UpperTheory_V_Z_Kato_K5_smoothedZetaClass_hodgeTateLaw


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Kato UpperTheory.V.Z.Kato.Final
namespace UpperTheory.V.Z.Kato.Final
theorem _root_.solution : GlobalTheory.Ord2.ZetaUr := GlobalTheory.KZ.zetaUr_of_halves2 _
  (UpperTheory.V.Z.Kato.Joint.kato_global_unit_law_of_smoothed_classes UpperTheory.Kd.K4.kato_eulerSystem_integrality UpperTheory.V.Z.Kato.K5.smoothedZetaClass_hodgeTateLaw
    (fun {Ω} _ _ _ => GlobalTheory.T.exists_admissible_hecke_projection_nonvanishing))
  UpperTheory.Kd.C7.pLocu
end UpperTheory.V.Z.Kato.Final
