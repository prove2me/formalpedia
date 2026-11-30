-- Prove2me | solution 1 for GroundTheory.Global.Cyclotomic.toPadicInt_primeIdempotent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-25T00:05:14.491741+00:00
-- url     : https://prove2.me/submissions/636d0782-b81a-4f4f-a1c4-f2945eb70d6a

import Mathlib
import Definitions.hex_75.hex_5d.Def_GroundTheory_GlobalFields_CyclotomicCharacters_ProfinitePadic
import Definitions.hex_9e.hex_a7.Def_GroundTheory_GlobalFields_CyclotomicCharacters_ClosedSubgroups

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology
open scoped GroundTheory.LocalField.Abstract
open GroundTheory GroundTheory.Global
open GroundTheory.Global.Cyclotomic
open GroundTheory.LocalField.Abstract
namespace GroundTheory.Global.Cyclotomic
theorem _root_.solution (q q' : Nat.Primes) :
    toPadicInt q' (primeIdempotent q) = Pi.single (M := fun q : Nat.Primes => ℤ_[q]) q 1 q' :=
  congrFun (toPadics_ofPadics _) q'
end GroundTheory.Global.Cyclotomic
