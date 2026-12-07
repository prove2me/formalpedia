-- Prove2me | Definitions.hex_d6.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperplaneSectionVanishingShiftStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperplaneSectionVanishingShiftStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-07T18:52:47.351521+00:00
-- url     : https://prove2.me/theorems/d61e7d7b-4f25-5ae7-952b-981741d2aead
-- title:
--   Hyperplane Section Vanishing Shift Statement
-- statement:
--   Definitions and structural lemmas for Hyperplane Section Vanishing Shift Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HyperplaneSectionVanishingShiftStatement.lean

import Mathlib
import Definitions.hex_d2.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperplaneSectionVanishingShift
import Definitions.hex_6e.hex_af.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IntegralBound
import Definitions.hex_28.hex_b2.Def_Formalism_HarderNarasimhan_StatementPl
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory.CechPic GlobalTheory.CxPts GlobalTheory.HermTools GlobalTheory.Vanishing GlobalTheory.Adelic GlobalTheory.HilbertSamuel GlobalTheory.ChowHt GlobalTheory.TangentOrigin
open GlobalTheory.IndefiniteRowSideFullHecke.RadicalPowers
open GlobalTheory.HSCore GlobalTheory.QCoh
open GlobalTheory


