-- Prove2me | Definitions.hex_26.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SectionValueLinearRelationLinCombStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SectionValueLinearRelationLinCombStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-10T01:10:30.353054+00:00
-- url     : https://prove2.me/theorems/26eac970-3a9b-5480-ad0f-5eccbe70cc91
-- title:
--   Section Value Linear Relation Lin Comb Statement
-- statement:
--   Definitions and structural lemmas for Section Value Linear Relation Lin Comb Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SectionValueLinearRelationLinCombStatement.lean

import Mathlib
import Definitions.hex_9e.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SectionValueLinearRelationLinComb
import Definitions.hex_d5.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TopLeWchart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory GlobalTheory.LieHt GlobalTheory.Cartier GlobalTheory.ThetaOnto GlobalTheory.MBModel GlobalTheory.KeyCl GlobalTheory.Ex GlobalTheory.MBLow GlobalTheory.SecJet
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.MBLow.TanGauge


