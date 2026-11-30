-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.app_resO
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T08:30:36.555071+00:00
-- url     : https://prove2.me/submissions/422d394c-663f-4449-b5e0-aa3cc6f2d724

import Mathlib
import Definitions.hex_5d.hex_a7.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_Generation
import Definitions.hex_b6.hex_79.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_ImmersionPush

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Limits MonoidalCategory
universe u
noncomputable section
variable {X Y : Scheme.{u}}
namespace GroundTheory.Arith.SchemeCoh
theorem _root_.solution (i : X ⟶ Y) {U V : Y.Opens} (h : V ≤ U) (r : Γ(Y, U)) :
    i.app V (resO h r) = resO ((Opens.map i.base).monotone h) (i.app U r) := by
  have := i.naturality (homOfLE h).op
  exact congrArg (fun φ => φ.hom r) this
end GroundTheory.Arith.SchemeCoh
