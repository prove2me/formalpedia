-- Prove2me | Definitions.hex_3e.hex_3f.Def_Development_WeilBound_CuspidalAdmissibility_OccPair
-- name    : Development_WeilBound_CuspidalAdmissibility_OccPair
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-27T11:06:44.943468+00:00
-- url     : https://prove2.me/theorems/3e3ffb0a-50c5-41f2-936a-a9265c82be51
-- title:
--   Occ Pair
-- statement:
--   Definitions and structural lemmas for Occ Pair, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CuspidalAdmissibility/OccPair.lean

import Mathlib
import Definitions.hex_1b.hex_88.Def_GroundTheory_AutomorphicForms_SmoothRep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory.Automorphic
namespace PositivityTheory.TfC.OccursIff.Pair
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  {X Y : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
end PositivityTheory.TfC.OccursIff.Pair


