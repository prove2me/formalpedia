-- Prove2me | solution 1 for Formalism.L2.G.isUnit_embO
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T13:28:28.786689+00:00
-- url     : https://prove2.me/submissions/d23184ea-f2f8-45cf-bd98-c0874507bda6

import Definitions.hex_55.hex_25.Def_Formalism_LocalToGlobal_GroupLattices_PerfectRings_GoodRingWittExtension
import Definitions.hex_4a.hex_16.Def_Formalism_LocalToGlobal_GroupLattices_PerfectRings_IsLocalRingOfComplete
import Definitions.hex_fb.hex_3d.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_StdSubPlacesConst
import Definitions.hex_64.hex_8b.Def_Formalism_LocalToGlobal_GroupLattices_PerfectRings_CharZeroWittQuadratic

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G
open Formalism.MainNotions.G Formalism.BasicNotions.Examples₂ IsLocalRing IntermediateField
variable (p : ℕ) [hp : Fact p.Prime] (n : ℕ)
open NumberField IsDedekindDomain
variable {p n} {LL : Type} [Field LL] [NumberField LL] (τ : LL →+* Om p n)
namespace Formalism.L2.G
theorem _root_.solution {d : 𝓞 LL} (hd : d ∉ placeIdeal τ) : IsUnit (embO τ d) := by
  by_contra h
  exact hd ((IsLocalRing.mem_maximalIdeal _).mpr h)
end Formalism.L2.G
