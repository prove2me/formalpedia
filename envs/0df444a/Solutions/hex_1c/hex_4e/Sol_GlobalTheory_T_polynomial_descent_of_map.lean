-- Prove2me | solution 1 for GlobalTheory.T.polynomial_descent_of_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T15:33:28.685258+00:00
-- url     : https://prove2.me/submissions/38247576-f8e7-4a70-b26e-92071123d3f7

import Mathlib
import Definitions.hex_96.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolynomialDescentOfMap
import Definitions.hex_de.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SysExOfPol
import Definitions.hex_bc.hex_73.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolynomialDescentOfMapStatement
import Theorems.hex_d1.hex_1a.Thm_GlobalTheory_TorRef_polDescSt_of_polMapSt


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
theorem _root_.solution : PolMapSt → PolDescSt := by
  first | exact @GlobalTheory.TorRef.polDescSt_of_polMapSt | exact GlobalTheory.TorRef.polDescSt_of_polMapSt | (intros; apply GlobalTheory.TorRef.polDescSt_of_polMapSt <;> assumption)
end _root_.GlobalTheory.T
