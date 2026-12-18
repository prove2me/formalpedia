-- Prove2me | Definitions.hex_70.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPointRigidTautologicalChartUnitaryBoundary
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPointRigidTautologicalChartUnitaryBoundary
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-18T05:29:58.264387+00:00
-- url     : https://prove2.me/theorems/70daa433-073e-5262-9aa7-794f67a52514
-- title:
--   Exists Point Rigid Tautological Chart Unitary Boundary
-- statement:
--   Definitions and structural lemmas for Exists Point Rigid Tautological Chart Unitary Boundary, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPointRigidTautologicalChartUnitaryBoundary.lean

import Mathlib
import Definitions.hex_5a.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasRigidCoords
import Definitions.hex_c0.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDegeneratingMonomialFamilyAlgClosedResidueStatement
import Definitions.hex_b9.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTautologicalChartVersalityStatement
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
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.UChart GlobalTheory.UCanon
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.UCanon
end GlobalTheory.UCanon


