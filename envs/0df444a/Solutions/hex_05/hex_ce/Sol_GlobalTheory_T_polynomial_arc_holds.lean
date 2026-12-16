-- Prove2me | solution 1 for GlobalTheory.T.polynomial_arc_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T17:34:20.187788+00:00
-- url     : https://prove2.me/submissions/a8d62b4d-6588-43e8-8926-45d865a3743b

import Mathlib
import Definitions.hex_16.hex_59.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolynomialArcHolds
import Definitions.hex_de.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SysExOfPol
import Definitions.hex_63.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolynomialArcHoldsStatement
import Theorems.hex_93.hex_96.Thm_GlobalTheory_PolArc_polArc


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
theorem _root_.solution : PolArcSt := by
  first | exact @GlobalTheory.PolArc.polArc | exact GlobalTheory.PolArc.polArc | (intros; apply GlobalTheory.PolArc.polArc <;> assumption)
end _root_.GlobalTheory.T
