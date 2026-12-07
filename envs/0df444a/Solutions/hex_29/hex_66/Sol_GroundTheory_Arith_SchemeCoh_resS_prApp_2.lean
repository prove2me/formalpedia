-- Prove2me | solution 2 for GroundTheory.Arith.SchemeCoh.resS_prApp
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T11:10:01.16058+00:00
-- url     : https://prove2.me/submissions/2b3d1a80-b870-4460-820f-dcf75545c299

import Mathlib
import Definitions.hex_a3.hex_a7.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ReesSheaf
import Definitions.hex_48.hex_10.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ReesNatural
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
open AlgebraicGeometry CategoryTheory Limits Opposite
universe u
noncomputable section
variable {A : Type u} [CommRing A] {I : Ideal A} {X : Scheme.{u}} [X.Over (Spec (.of A))]
  {F : X.Modules} {V V' : X.Opens} (hle : V' ≤ V)
theorem solution (c : Γ(X, V)) :
    resS I hle ((reesPr I X).app V c) = (reesPr I X).app V' (resO hle c) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
