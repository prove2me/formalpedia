-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.affine_fromSpec_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T02:24:02.449176+00:00
-- url     : https://prove2.me/submissions/61a20ac0-3fd3-4555-9938-c767290250c9

import Mathlib
import Definitions.hex_a8.hex_d5.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_WeilDivisor
import Definitions.hex_0e.hex_4a.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_WeilDivisorLocal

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
open CategoryTheory AlgebraicGeometry IsDedekindDomain TopologicalSpace Topology
universe u
variable {X : Scheme.{u}}
variable {U : X.Opens} (hU : IsAffineOpen U)
namespace GroundTheory.Arith.SchemeCoh
theorem _root_.solution : Function.Injective hU.fromSpec :=
  hU.fromSpec.isOpenEmbedding.injective
end GroundTheory.Arith.SchemeCoh
