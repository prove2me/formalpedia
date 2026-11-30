-- Prove2me | solution 1 for GlobalTheory.LogCris.Thick.dpow_i
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T18:46:06.986614+00:00
-- url     : https://prove2.me/submissions/6392d2e0-4d0e-49e2-975d-5ae68df2bb8b

import Mathlib
import Definitions.hex_b3.hex_b5.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_OfNatTrans
import Definitions.hex_a2.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsDPMorphismBot

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory DividedPowers
open GlobalTheory GlobalTheory.LogCris
attribute [instance] Base.ring
attribute [instance] LogFun.fin
variable {b : Base} (L : b.Fun)
attribute [instance] Thick.ring
open GlobalTheory.LogCris.Thick
variable {L}
namespace GlobalTheory.LogCris.Thick
theorem _root_.solution (T : Thick L) (n : ℕ) {x : b.R} (hx : x ∈ b.I) : T.δ.dpow n (T.i x) = T.i (b.γ.dpow n x) :=
  T.compat.2 x hx
end GlobalTheory.LogCris.Thick
