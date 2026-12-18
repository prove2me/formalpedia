-- Prove2me | Definitions.hex_d7.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTripleChartUnitaryBoundaryPointRigid
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTripleChartUnitaryBoundaryPointRigid
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-18T05:35:15.116135+00:00
-- url     : https://prove2.me/theorems/d79dcd0f-174d-5694-96ed-560fe4babeab
-- title:
--   Exists Triple Chart Unitary Boundary Point Rigid
-- statement:
--   Definitions and structural lemmas for Exists Triple Chart Unitary Boundary Point Rigid, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTripleChartUnitaryBoundaryPointRigid.lean

import Mathlib
import Definitions.hex_5a.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasRigidCoords
import Definitions.hex_1e.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPointRigidTautologicalChartUnitaryBoundaryStatement
import Definitions.hex_54.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TautologicalChartIsEtaleCompletionLocalRingStatement
import Definitions.hex_1a.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TautologicalChartBoundaryEquationsStatement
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


