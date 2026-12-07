-- Prove2me | solution 1 for GlobalTheory.T.eisenstein_topology
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:10:19.894376+00:00
-- url     : https://prove2.me/submissions/5a9cf238-3c01-47f1-b125-68ff60676820

import Mathlib
import Definitions.hex_72.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisensteinTopology
import Definitions.hex_42.hex_72.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_IwasawaUnipotent_IwaU
import Definitions.hex_33.hex_89.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisensteinTopologyStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_6e.hex_e3.Thm_GlobalTheory_CompanionTheory_SwEisTop_eTop


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory.Rg.SwEis
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ETop := by
  first | exact @GlobalTheory.CompanionTheory.SwEisTop.eTop | exact GlobalTheory.CompanionTheory.SwEisTop.eTop | (intros; apply GlobalTheory.CompanionTheory.SwEisTop.eTop <;> assumption)
end _root_.GlobalTheory.T
