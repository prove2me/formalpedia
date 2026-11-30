-- Prove2me | Definitions.hex_0e.hex_4a.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_WeilDivisorLocal
-- name    : GroundTheory_ArithmeticGeometry_SchemeCohomology_WeilDivisorLocal
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T11:50:54.971902+00:00
-- url     : https://prove2.me/theorems/0e4a69a6-0ffe-4a2a-862b-8f97747e1a28
-- title:
--   Weil Divisor Local
-- statement:
--   Definitions and structural lemmas for Weil Divisor Local, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/WeilDivisorLocal.lean

import Mathlib
import Definitions.hex_a8.hex_d5.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_WeilDivisor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Arith.SchemeCoh
open CategoryTheory AlgebraicGeometry IsDedekindDomain TopologicalSpace Topology
universe u
class IsLocallyFactorial (X : Scheme.{u}) : Prop where
  ufm_stalk : ∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)
variable {X : Scheme.{u}}
instance (priority := 100) IsLocallyFactorial.isNormalScheme [IsIntegral X]
    [IsLocallyFactorial X] : IsNormalScheme X where
  isDomain_stalk _ := inferInstance
  isIntegrallyClosed_stalk x := by
    have := IsLocallyFactorial.ufm_stalk (X := X) x
    infer_instance
namespace PrimeDivisor
variable [IsIntegral X] [IsLocallyNoetherian X] [IsNormalScheme X]
end PrimeDivisor
section Algebra
variable {A : Type*} [CommRing A] [IsDomain A] (p : Ideal A) [p.IsPrime]
end Algebra
section Hartogs
end Hartogs
section Affine
variable {U : X.Opens} (hU : IsAffineOpen U)
variable [IsIntegral X] [IsLocallyNoetherian X] [IsNormalScheme X]
end Affine
section Uniformizer
variable [IsIntegral X] [IsLocallyNoetherian X] [IsLocallyFactorial X]
end Uniformizer
section LocallyPrincipal
variable [IsIntegral X] [IsNoetherian X] [IsLocallyFactorial X]
end LocallyPrincipal
section Regular
variable [IsIntegral X] [IsLocallyNoetherian X] [IsLocallyFactorial X]
end Regular
section Regular
variable [IsIntegral X] [IsLocallyNoetherian X] [IsLocallyFactorial X]
end Regular
end GroundTheory.Arith.SchemeCoh


