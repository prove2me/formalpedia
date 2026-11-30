-- Prove2me | solution 1 for LateralTheory.DivDb.TorusPtPf.E_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T18:48:34.51246+00:00
-- url     : https://prove2.me/submissions/e37258ee-a4a2-4fe0-9181-bfd1d1e87573

import Definitions.hex_be.hex_f1.Def_Development_EtaleCohomology_DivisorCycles_OpenCoset
import Definitions.hex_19.hex_46.Def_Development_EtaleCohomology_DivisorCycles_TorusPtPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix PositivityTheory.AutomorphicGaloisHodgeTate.Div
open LateralTheory LateralTheory.DivDb LateralTheory.DivDb.TorusPtPf
open LateralTheory.DivDb
variable {C : Type} [Field C] [CharZero C]
namespace LateralTheory.DivDb.TorusPtPf
theorem _root_.solution (a b : C) : E a * E b = E (a + b) := PowerSeries.exp_mul_exp_eq_exp_add a b
end LateralTheory.DivDb.TorusPtPf
