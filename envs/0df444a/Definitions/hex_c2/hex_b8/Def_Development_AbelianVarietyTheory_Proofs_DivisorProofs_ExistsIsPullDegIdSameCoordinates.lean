-- Prove2me | Definitions.hex_c2.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsPullDegIdSameCoordinates
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsPullDegIdSameCoordinates
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-18T00:11:26.697104+00:00
-- url     : https://prove2.me/theorems/c2b81b54-fde0-5cfe-9513-3e040b12101d
-- title:
--   Exists Is Pull Deg Id Same Coordinates
-- statement:
--   Definitions and structural lemmas for Exists Is Pull Deg Id Same Coordinates, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsPullDegIdSameCoordinates.lean

import Mathlib
import Definitions.hex_5a.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasRigidCoords
import Definitions.hex_fe.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PsiUnitOnUniv
import Definitions.hex_26.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPsiOnRescale
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.UChart GlobalTheory.UCanon
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
namespace GlobalTheory.UCanon.DivIso
end GlobalTheory.UCanon.DivIso


