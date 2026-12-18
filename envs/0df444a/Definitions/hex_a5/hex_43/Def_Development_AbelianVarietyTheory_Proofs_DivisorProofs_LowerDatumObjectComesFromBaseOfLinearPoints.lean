-- Prove2me | Definitions.hex_a5.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowerDatumObjectComesFromBaseOfLinearPoints
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowerDatumObjectComesFromBaseOfLinearPoints
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-18T02:13:50.117572+00:00
-- url     : https://prove2.me/theorems/a54345ff-75e9-549f-bfb3-b8c352adeb10
-- title:
--   Lower Datum Object Comes From Base Of Linear Points
-- statement:
--   Definitions and structural lemmas for Lower Datum Object Comes From Base Of Linear Points, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LowerDatumObjectComesFromBaseOfLinearPoints.lean

import Mathlib
import Definitions.hex_5a.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasRigidCoords
import Definitions.hex_a6.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGeneratingDegenerationDataPrincipalTripleStatement
import Definitions.hex_73.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalRingLinearHomSchemeLowerObjectStatement
import Definitions.hex_bd.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ConnectedSpaceSpecOfIsLocalRing
import Definitions.hex_30.hex_c8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbelianSchemeGerms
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
namespace GlobalTheory.UCanon
end GlobalTheory.UCanon


