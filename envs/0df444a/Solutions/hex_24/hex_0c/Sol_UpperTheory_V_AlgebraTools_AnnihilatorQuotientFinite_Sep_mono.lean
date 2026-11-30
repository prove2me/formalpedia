-- Prove2me | solution 1 for UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite.Sep.mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T02:33:24.734673+00:00
-- url     : https://prove2.me/submissions/909c19c1-0bfa-4ebb-b5f0-d8d4ed27cf7d

import Mathlib
import Definitions.hex_5f.hex_5b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HidaCompleteRings_SepIffInjective

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory UpperTheory.V UpperTheory.V.AlgebraTools UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite
variable {O R K : Type*} [CommRing O] [CommRing R] [CommRing K] [Algebra O R] [Algebra O K]
namespace UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite
namespace Sep
theorem _root_.solution {Y Y' : Set (R →ₐ[O] K)} (h : Sep Y) (hle : Y ⊆ Y') : Sep Y' :=
  fun f hf => h f fun y hy => hf y (hle hy)
end Sep
end UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite
