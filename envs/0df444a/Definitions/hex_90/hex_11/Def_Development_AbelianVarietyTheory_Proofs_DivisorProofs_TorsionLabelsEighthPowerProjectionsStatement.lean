-- Prove2me | Definitions.hex_90.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionLabelsEighthPowerProjectionsStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionLabelsEighthPowerProjectionsStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T12:56:41.18952+00:00
-- url     : https://prove2.me/theorems/9011fbe8-8edf-54ef-9061-1a46b86b2409
-- title:
--   Torsion Labels Eighth Power Projections Statement
-- statement:
--   Definitions and structural lemmas for Torsion Labels Eighth Power Projections Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorsionLabelsEighthPowerProjectionsStatement.lean

import Mathlib
import Definitions.hex_41.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionLabelsEighthPowerProjections
import Definitions.hex_cc.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorMatch
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.ZH
open scoped CategoryTheory.Obj
open GlobalTheory.Poinc GlobalTheory.Poinc.Eq8 Formalism.L2.Pj
open scoped TensorProduct
attribute [local instance] Over.cartesianMonoidalCategory
open Classical


