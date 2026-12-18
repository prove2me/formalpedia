-- Prove2me | Definitions.hex_2a.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTripleChartUnitaryBoundaryPoint
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTripleChartUnitaryBoundaryPoint
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-18T05:39:45.562395+00:00
-- url     : https://prove2.me/theorems/2ad3a2f3-776a-5fa7-96ca-439541f3cad6
-- title:
--   Exists Triple Chart Unitary Boundary Point
-- statement:
--   Definitions and structural lemmas for Exists Triple Chart Unitary Boundary Point, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTripleChartUnitaryBoundaryPoint.lean

import Mathlib
import Definitions.hex_dc.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FromBaseAlt
import Definitions.hex_7f.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTripleChartUnitaryBoundaryPointRigidStatement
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
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.UChart
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.UChart
end GlobalTheory.UChart


