-- Prove2me | Definitions.hex_3b.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CanonicalFamilyIsPointRigidTautologicalChart
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CanonicalFamilyIsPointRigidTautologicalChart
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-18T03:20:12.656548+00:00
-- url     : https://prove2.me/theorems/3b2a0f94-4adb-5abd-a4eb-480e5ee5b67c
-- title:
--   Canonical Family Is Point Rigid Tautological Chart
-- statement:
--   Definitions and structural lemmas for Canonical Family Is Point Rigid Tautological Chart, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CanonicalFamilyIsPointRigidTautologicalChart.lean

import Mathlib
import Definitions.hex_5a.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasRigidCoords
import Definitions.hex_2a.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuasiFiniteOfRigidAtB
import Definitions.hex_81.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CanonicalChartResidueFieldDimensionStatement
import Definitions.hex_f7.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CanonicalFamilyHasPointRigidCoordinatesStatement
import Definitions.hex_f5.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CanonicalFamilyLocalInjectionsEqSamePointStatement
import Definitions.hex_31.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OpenPartClassifiedMonomialBoundaryFamilyStatement
import Definitions.hex_03.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPointRigidBoundaryFamilyOfRigidCoordinatesStatement
import Definitions.hex_cd.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CanonicalDataRigidAlongStratumStatement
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


