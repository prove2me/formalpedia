-- Prove2me | solution 1 for GlobalTheory.T.polynomial_stable_of_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-10T11:48:10.738976+00:00
-- url     : https://prove2.me/submissions/b95d3196-1e00-4446-8775-bfd90876c584

import Mathlib
import Definitions.hex_38.hex_45.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolynomialStableOfMap
import Definitions.hex_de.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SysExOfPol
import Definitions.hex_e8.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolynomialStableOfMapStatement
import Theorems.hex_09.hex_2b.Thm_GlobalTheory_TorRef_polStable_of_polMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.TorRef
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : PolMapSt → PolStableSt := by
  first | exact @GlobalTheory.TorRef.polStable_of_polMap | exact GlobalTheory.TorRef.polStable_of_polMap | (intros; apply GlobalTheory.TorRef.polStable_of_polMap <;> assumption)
end _root_.GlobalTheory.T
