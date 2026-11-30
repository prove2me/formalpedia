-- Prove2me | Definitions.hex_a3.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_OLinearIffIsOLinear
-- name    : Development_AbelianVarietyTheory_Proofs_UniformizationProofs_OLinearIffIsOLinear
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T07:24:54.323854+00:00
-- url     : https://prove2.me/theorems/a3e472ab-ba48-53db-8755-757671727229
-- title:
--   OLinear Iff Is OLinear
-- statement:
--   Definitions and structural lemmas for OLinear Iff Is OLinear, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/OLinearIffIsOLinear.lean

import Mathlib
import Definitions.hex_f2.hex_55.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_DegOUnif
import Definitions.hex_fb.hex_46.Def_Development_AbelianVarietyTheory_BlockTheory_UniformisationCharts_OLinearMaps
import Definitions.hex_e3.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_GtCoordEndRatioDescends
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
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
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.OLinearCompare
open GlobalTheory.IndefiniteRowSideFullHecke.OLinearMaps GlobalTheory.TorusCoord
variable {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {D : DegPre R} {e : ℕ}
  {G : Over (Spec (CommRingCat.of R))} [GrpObj G] [IsCommMonObj G]
end GlobalTheory.OLinearCompare


