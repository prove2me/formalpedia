-- Prove2me | solution 1 for GlobalTheory.NRows.LinkedInputs.adm1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T01:54:01.293448+00:00
-- url     : https://prove2.me/submissions/e8eb0ae8-876e-419c-8785-918f60a3ad60

import Definitions.hex_aa.hex_46.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_GoodIdempotentFixesOfOnlySeriesOfLabelActs
import Definitions.hex_68.hex_78.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_CohomologicalCsdTempered
import Definitions.hex_92.hex_e0.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_CuspidalGaloisUnramified
import Definitions.hex_ba.hex_50.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_CharacterChoiceData
import Definitions.hex_6f.hex_50.Def_Development_AutomorphicArithmetic_Foundations_LocalLanglands_IsRecTOfIsRec
import Definitions.hex_22.hex_70.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_PartsGive
import Theorems.hex_2f.hex_d7.Thm_GlobalTheory_NRows_LinkedInputs_c1
import Theorems.hex_a6.hex_4b.Thm_GlobalTheory_NRows_LinkedInputs_bc
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_63.hex_39.Thm_Formalism_MainNotions_N_base_change_automorphic_of
import Theorems.hex_74.hex_ea.Thm_GlobalTheory_NRows_Inputs_adm1
import Theorems.hex_bc.hex_22.Thm_GlobalTheory_NRows_Inputs_bc
import Theorems.hex_9a.hex_c9.Thm_GlobalTheory_NRows_Inputs_c1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
noncomputable section
open GlobalTheory GlobalTheory.NRows
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N GlobalTheory.RowCopy
open GlobalTheory.NRows.Inputs
variable {hL : _root_.UpperTheory.Zero.LLC.RecTExists} {D : D7} (I : _root_.GlobalTheory.NRows.LinkedInputs hL D)
include I
namespace GlobalTheory.NRows.Inputs
namespace _root_.GlobalTheory.NRows.LinkedInputs
theorem _root_.solution : SumRepresentations.adm1 D := base_change_automorphic_of D I.bc I.c1
end _root_.GlobalTheory.NRows.LinkedInputs
end GlobalTheory.NRows.Inputs
