-- Prove2me | solution 1 for GroundTheory.GroupCoh.natCard_kerModRange_eq_relIndex
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T07:59:37.214901+00:00
-- url     : https://prove2.me/submissions/b61e9bef-bb7c-46f7-996f-9f2ccb75189f

import Mathlib
import Definitions.hex_48.hex_4f.Def_GroundTheory_TateCohomology_HerbrandRep
import Definitions.hex_5e.hex_d9.Def_GroundTheory_TateCohomology_TateLow
import Definitions.hex_47.hex_7f.Def_GroundTheory_TateCohomology_HerbrandTate

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.GroupCoh
universe u
open CategoryTheory
namespace GroundTheory.GroupCoh
theorem _root_.solution {A : Type*} [AddCommGroup A] (f g : A →+ A) :
    Nat.card (KerModRange f g) = g.range.relIndex f.ker :=
  rfl
end GroundTheory.GroupCoh
