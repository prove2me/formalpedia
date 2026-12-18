-- Prove2me | Definitions.hex_a1.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRankFormMinimalTuplesAtClosedPointStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRankFormMinimalTuplesAtClosedPointStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-18T03:19:02.614958+00:00
-- url     : https://prove2.me/theorems/a1d5f216-b533-5824-8d99-4fa89916726c
-- title:
--   Exists Rank Form Minimal Tuples At Closed Point Statement
-- statement:
--   Definitions and structural lemmas for Exists Rank Form Minimal Tuples At Closed Point Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRankFormMinimalTuplesAtClosedPointStatement.lean

import Mathlib
import Definitions.hex_51.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRankFormMinimalTuplesAtClosedPoint
import Definitions.hex_cc.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorMatch
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.ZH
open scoped CategoryTheory.Obj
open GlobalTheory.Poinc GlobalTheory.Poinc.Eq8 Formalism.L2.Pj
open scoped TensorProduct
attribute [local instance] Over.cartesianMonoidalCategory
open Classical


