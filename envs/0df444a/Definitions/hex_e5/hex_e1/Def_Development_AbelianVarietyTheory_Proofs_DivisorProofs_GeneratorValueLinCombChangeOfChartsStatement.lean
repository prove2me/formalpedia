-- Prove2me | Definitions.hex_e5.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GeneratorValueLinCombChangeOfChartsStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_GeneratorValueLinCombChangeOfChartsStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-10T01:10:10.436576+00:00
-- url     : https://prove2.me/theorems/e5e1acc1-a144-5f44-92bd-5ab3669ac519
-- title:
--   Generator Value Lin Comb Change Of Charts Statement
-- statement:
--   Definitions and structural lemmas for Generator Value Lin Comb Change Of Charts Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GeneratorValueLinCombChangeOfChartsStatement.lean

import Mathlib
import Definitions.hex_c5.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GeneratorValueLinCombChangeOfCharts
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


