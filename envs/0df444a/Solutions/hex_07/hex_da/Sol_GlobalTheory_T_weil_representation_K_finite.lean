-- Prove2me | solution 1 for GlobalTheory.T.weil_representation_K_finite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T18:16:56.020493+00:00
-- url     : https://prove2.me/submissions/db688bbf-4977-432f-b88d-d45c38c1c1fc

import Mathlib
import Definitions.hex_8b.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilRepresentationKFinite
import Mathlib
import Definitions.hex_c7.hex_61.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FockTranslateSchwartzMajorant
import Definitions.hex_81.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilRepresentationKFiniteStatement
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_aa.hex_cf.Thm_Formalism_L2_Th1_A_Q1_first
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_0e.hex_ed.Thm_GlobalTheory_CompanionTheory_ThTot_weilKFin


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.ThTot
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : WeilKFin := by
  first | exact @GlobalTheory.CompanionTheory.ThTot.weilKFin | exact GlobalTheory.CompanionTheory.ThTot.weilKFin | (intros; apply GlobalTheory.CompanionTheory.ThTot.weilKFin <;> assumption)
end _root_.GlobalTheory.T
