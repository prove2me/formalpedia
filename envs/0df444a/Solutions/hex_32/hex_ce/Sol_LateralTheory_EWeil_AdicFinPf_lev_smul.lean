-- Prove2me | solution 1 for LateralTheory.EWeil.AdicFinPf.lev_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T19:36:15.499205+00:00
-- url     : https://prove2.me/submissions/767c89c7-60b5-4cf9-b089-cbf2cbd2474a

import Definitions.hex_6e.hex_02.Def_Development_EtaleCohomology_KummerTheory_AdicLimPf
import Definitions.hex_b2.hex_fe.Def_Development_EtaleCohomology_WeilConjectures_AdicFinPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory GlobalTheory.EtC
open LateralTheory LateralTheory.EWeil LateralTheory.EWeil.AdicFinPf
variable (l : ℕ) [Fact l.Prime] (E : Spc) (n i : ℤ)
namespace LateralTheory.EWeil.AdicFinPf
theorem _root_.solution (k : ℕ) (r : ℤ_[l]) (x : Hl l E n i) :
    LateralTheory.KummerTheory.lev l (r • x) k = PadicInt.toZModPow k r • LateralTheory.KummerTheory.lev l x k := rfl
end LateralTheory.EWeil.AdicFinPf
