-- Prove2me | Definitions.hex_d2.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualNumberFieldPointMemOpenOfReductionStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualNumberFieldPointMemOpenOfReductionStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-10T01:10:16.337287+00:00
-- url     : https://prove2.me/theorems/d2c8832c-8e89-5459-a4cb-64e29780218e
-- title:
--   Dual Number Field Point Mem Open Of Reduction Statement
-- statement:
--   Definitions and structural lemmas for Dual Number Field Point Mem Open Of Reduction Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualNumberFieldPointMemOpenOfReductionStatement.lean

import Mathlib
import Definitions.hex_4e.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualNumberFieldPointMemOpenOfReduction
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


