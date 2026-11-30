-- Prove2me | Definitions.hex_b0.hex_69.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_ExistsFiniteExtPullbackIntegralClosureEqZero
-- name    : Development_AutomorphicArithmetic_CommutativeAlgebra_ExistsFiniteExtPullbackIntegralClosureEqZero
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T19:30:43.947148+00:00
-- url     : https://prove2.me/theorems/b0694576-3d85-5df4-b5cc-63a8e53c388d
-- title:
--   Exists Finite Ext Pullback Integral Closure Eq Zero
-- statement:
--   Definitions and structural lemmas for Exists Finite Ext Pullback Integral Closure Eq Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/ExistsFiniteExtPullbackIntegralClosureEqZero.lean

import Mathlib
import Definitions.hex_59.hex_33.Def_Development_EtaleCohomology_EtaleSheaves_LeafKillCut
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.E4
namespace UpperTheory.PullbackAlongInclusion
section
variable (A K L : Type) [CommRing A] [Field K] [Algebra A K] [Field L] [Algebra K L] [Algebra A L]
  [IsScalarTower A K L]
abbrev Idx : Type := {E : IntermediateField K L // FiniteDimensional K E}
noncomputable def incl {E F : IntermediateField K L} (h : E ≤ F) :
    integralClosure A E →ₐ[A] integralClosure A F :=
  ((IntermediateField.inclusion h).restrictScalars A).mapIntegralClosure
noncomputable def toL (E : IntermediateField K L) :
    integralClosure A E →ₐ[A] integralClosure A L :=
  (E.val.restrictScalars A).mapIntegralClosure
noncomputable def ringD : Idx K L ⥤ CommRingCat.{0} where
  obj E := CommRingCat.of (integralClosure A E.1)
  map f := CommRingCat.ofHom (incl A K L (leOfHom f)).toRingHom
  map_id _ := by ext; rfl
  map_comp _ _ := by ext; rfl
noncomputable def ringC : Cocone (ringD A K L) where
  pt := CommRingCat.of (integralClosure A L)
  ι := { app := fun E => CommRingCat.ofHom (toL A K L E.1).toRingHom
         naturality := fun _ _ _ => by ext; rfl }
end
end UpperTheory.PullbackAlongInclusion


