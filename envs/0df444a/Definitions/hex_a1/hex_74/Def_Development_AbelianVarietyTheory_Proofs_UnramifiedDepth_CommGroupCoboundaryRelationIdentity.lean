-- Prove2me | Definitions.hex_a1.hex_74.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_CommGroupCoboundaryRelationIdentity
-- name    : Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_CommGroupCoboundaryRelationIdentity
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T08:03:02.391079+00:00
-- url     : https://prove2.me/theorems/a1744368-e26d-57ed-bdd8-c41ac1bf54af
-- title:
--   Comm Group Coboundary Relation Identity
-- statement:
--   Definitions and structural lemmas for Comm Group Coboundary Relation Identity, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/CommGroupCoboundaryRelationIdentity.lean

import Mathlib
import Definitions.hex_8c.hex_52.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_TopLeAlgOverHom
import Definitions.hex_24.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_GermEqZeroOfThickenings
import Definitions.hex_71.hex_22.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsIsGenOfInvariant
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.Pdiv.ChartF GlobalTheory.CubeFib
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.AddCurve
namespace GlobalTheory.TangentCob
section Schemes
variable {X Y : Scheme.{0}}
end Schemes
variable {k : Type} [CommRing k] {B : Over (Sp k)}
end GlobalTheory.TangentCob
namespace GlobalTheory
open TangentCob
end GlobalTheory


