-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__LevelValuationRings_hOf_ne_one_0b9248832c5c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T02:21:48.734049+00:00
-- url     : https://prove2.me/submissions/a0c9e8b7-4ccc-40c8-85a1-1775193b8edf

import Definitions.hex_00.hex_2f.Def_Formalism_LocalRingCardinality_DataGatTies
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_5f.hex_3c.Def_Formalism_LocalRingCardinality_SpanPowerMembership_GatSetting
import Definitions.hex_20.hex_5e.Def_Formalism_LocalRingCardinality_SpanPowerMembership_GatTies

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.LevelValuationRings
open Formalism.MainNotions.G Formalism.FrobeniusOrbits NumberField QuadraticAlgebra
variable {R : Ranks} (H : Host R) (p : ℕ)
namespace Formalism.BasicNotions.Examples₂.LevelValuationRings
theorem _root_.solution (hp : p.Prime) (hc : H.cls p = .inertClass) (hn : HNeZero H p) :
    hOf H p ≠ 1 := by
  intro h
  have h1 := hOf_even H p hp hc hn
  rw [h, orderOf_one] at h1
  exact Nat.not_even_one h1
end Formalism.BasicNotions.Examples₂.LevelValuationRings
