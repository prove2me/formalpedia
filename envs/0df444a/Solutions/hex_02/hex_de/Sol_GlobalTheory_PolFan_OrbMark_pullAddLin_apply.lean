-- Prove2me | solution 1 for GlobalTheory.PolFan.OrbMark.pullAddLin_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T04:40:24.558584+00:00
-- url     : https://prove2.me/submissions/08978531-d80f-47f6-a079-63152339cdff

import Mathlib
import Definitions.hex_3e.hex_20.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfIsOrbFormConst
import Definitions.hex_2a.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PullAddInjective

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PolFan GlobalTheory.PolFan.OrbMark
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
namespace GlobalTheory.PolFan.OrbMark
theorem _root_.solution (f : X →+ Y) (u : LinearMap.BilinForm ℤ Y) : pullAddLin f u = pullAdd f u := rfl
end GlobalTheory.PolFan.OrbMark
