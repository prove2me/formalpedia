-- Prove2me | solution 1 for UpperTheory.Gal.TranscendenceTraces.phiEx_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T10:42:50.410778+00:00
-- url     : https://prove2.me/submissions/85752ff2-72c7-4275-bf26-c86e6a4d1935

import Mathlib
import Definitions.hex_c4.hex_cb.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TranscendenceTraces_PhiAsm
import Definitions.hex_78.hex_bb.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TranscendenceTraces_PPhiUniv
import Definitions.hex_a4.hex_3b.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TranscendenceTraces_PDSOne
import Definitions.hex_24.hex_49.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TranscendenceTraces_PDSLoc
import Definitions.hex_52.hex_35.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TranscendenceTraces_PPhiExact
import Definitions.hex_0d.hex_a2.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TranscendenceTraces_PPhiEx
import Theorems.hex_1e.hex_25.Thm_UpperTheory_Gal_TranscendenceTraces_dSLoc_of
import Theorems.hex_00.hex_6c.Thm_UpperTheory_Gal_TranscendenceTraces_dSOne_of
import Theorems.hex_8b.hex_e2.Thm_UpperTheory_Gal_TranscendenceTraces_phiEx_of_parts
import Theorems.hex_3e.hex_88.Thm_UpperTheory_Gal_TranscendenceTraces_phiExact_of
import Theorems.hex_12.hex_17.Thm_UpperTheory_Gal_TranscendenceTraces_phiUniv_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory UpperTheory.Gal UpperTheory.Gal.TranscendenceTraces
namespace UpperTheory.Gal.TranscendenceTraces
theorem _root_.solution : LocFinSec → PhiEx := fun h => phiEx_of_parts phiUniv_of (phiExact_of (dSLoc_of (dSOne_of h)))
end UpperTheory.Gal.TranscendenceTraces
