-- Prove2me | Definitions.hex_28.hex_a7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_FiniteDimensionalOfLiftY
-- name    : ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_FiniteDimensionalOfLiftY
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-23T14:37:09.410809+00:00
-- url     : https://prove2.me/theorems/28a78789-fe4f-43ce-8ea0-cdb96e59be50
-- title:
--   Finite Dimensional Of Lift Y
-- statement:
--   Definitions and structural lemmas for Finite Dimensional Of Lift Y, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/HeightTheory/FiniteDimensionalOfLiftY.lean

import Definitions.hex_f6.hex_5d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_BasisExtend
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace ReciprocityTheory.ChartRestriction.G.T0.FractionFieldVariableLift
open MvPolynomial
section Clear
variable {A : Type} [CommRing A] [IsDomain A] {σ : Type}
noncomputable def toFracY (A : Type) [CommRing A] [IsDomain A] (σ : Type) :
    MvPolynomial σ A →+* FractionRing (MvPolynomial σ (FractionRing A)) :=
  (algebraMap (MvPolynomial σ (FractionRing A)) _).comp (MvPolynomial.map (algebraMap A (FractionRing A)))
end Clear
section Disjoint
variable {L E : Type} [Field L] [Field E] [Algebra L E] {σ : Type}
end Disjoint
end ReciprocityTheory.ChartRestriction.G.T0.FractionFieldVariableLift


