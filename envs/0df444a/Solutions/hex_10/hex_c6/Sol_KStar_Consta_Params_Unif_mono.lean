-- Prove2me | solution 1 for KStar.Consta.Params.Unif.mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T10:48:33.163969+00:00
-- url     : https://prove2.me/submissions/47c480f6-a495-479f-a0eb-ecd27f1513a6

import Mathlib
import Definitions.hex_a8.hex_ab.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_ExplicitConstants_UniformIffAboveThreshold

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Set
open KStar KStar.Consta
open KStar.Consta.Params
variable (P : Params)
namespace KStar.Consta.Params
namespace Unif
theorem _root_.solution {P : Params} {p r : ℝ → ℝ → Prop} (hp : P.Unif p)
    (h : ∀ X x, x ∈ Icc (P.Y X) X → p X x → r X x) : P.Unif r :=
  Filter.Eventually.mono hp fun X hX x hx => h X x hx (hX x hx)
end Unif
end KStar.Consta.Params
