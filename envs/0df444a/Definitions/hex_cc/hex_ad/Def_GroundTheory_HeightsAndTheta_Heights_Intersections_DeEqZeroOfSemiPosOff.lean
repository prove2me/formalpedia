-- Prove2me | Definitions.hex_cc.hex_ad.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_DeEqZeroOfSemiPosOff
-- name    : GroundTheory_HeightsAndTheta_Heights_Intersections_DeEqZeroOfSemiPosOff
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-24T00:18:13.254681+00:00
-- url     : https://prove2.me/theorems/ccad39c4-8b97-41be-8f05-c476f9cbaf0c
-- title:
--   De Eq Zero Of Semi Pos Off
-- statement:
--   Definitions and structural lemmas for De Eq Zero Of Semi Pos Off, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/DeEqZeroOfSemiPosOff.lean

import Mathlib
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_5c.hex_6d.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_NoCommonComponentCoordinatesPlane
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.Inter
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {P : Ideal (MRing ι)} {n : ℕ}
  {A A' : HermLine ι} {s s' : MRing ι}
end GroundTheory.Heights₂.Heights.Inter


