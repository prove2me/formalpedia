-- Prove2me | Definitions.hex_e9.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BoundedCombinationOfSpanCoordinateRowsStatement
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BoundedCombinationOfSpanCoordinateRowsStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T19:18:35.166902+00:00
-- url     : https://prove2.me/theorems/e94f43be-c015-5590-b165-3ca47aa9703b
-- title:
--   Bounded Combination Of Span Coordinate Rows Statement
-- statement:
--   Definitions and structural lemmas for Bounded Combination Of Span Coordinate Rows Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/BoundedCombinationOfSpanCoordinateRowsStatement.lean

import Mathlib
import Definitions.hex_23.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BoundedCombinationOfSpanCoordinateRows
import Definitions.hex_b3.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsLatBasisZero
import Definitions.hex_dd.hex_31.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SpanPeriodLatticeComplexSemiAbelianEqTopStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.Hor GlobalTheory.ShFam.Hor.LogCh
open scoped Matrix CategoryTheory.Obj Topology
attribute [local instance] Over.cartesianMonoidalCategory


