-- Prove2me | Definitions.hex_1e.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPointRigidTautologicalChartUnitaryBoundaryStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPointRigidTautologicalChartUnitaryBoundaryStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-18T05:32:47.88822+00:00
-- url     : https://prove2.me/theorems/1e08a03d-d680-50e6-b129-c6b26b5deee1
-- title:
--   Exists Point Rigid Tautological Chart Unitary Boundary Statement
-- statement:
--   Definitions and structural lemmas for Exists Point Rigid Tautological Chart Unitary Boundary Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPointRigidTautologicalChartUnitaryBoundaryStatement.lean

import Mathlib
import Definitions.hex_70.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPointRigidTautologicalChartUnitaryBoundary
import Definitions.hex_5a.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasRigidCoords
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


