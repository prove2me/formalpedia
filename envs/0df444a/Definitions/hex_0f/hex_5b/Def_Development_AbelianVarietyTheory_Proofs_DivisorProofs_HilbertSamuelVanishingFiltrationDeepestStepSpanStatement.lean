-- Prove2me | Definitions.hex_0f.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HilbertSamuelVanishingFiltrationDeepestStepSpanStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HilbertSamuelVanishingFiltrationDeepestStepSpanStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-07T19:01:34.923962+00:00
-- url     : https://prove2.me/theorems/0f5b27c3-2e88-5dc8-86b4-b131d547501a
-- title:
--   Hilbert Samuel Vanishing Filtration Deepest Step Span Statement
-- statement:
--   Definitions and structural lemmas for Hilbert Samuel Vanishing Filtration Deepest Step Span Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HilbertSamuelVanishingFiltrationDeepestStepSpanStatement.lean

import Mathlib
import Definitions.hex_bb.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HilbertSamuelVanishingFiltrationDeepestStepSpan
import Definitions.hex_c7.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_InclEquiv
import Definitions.hex_6e.hex_af.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IntegralBound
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
open GlobalTheory.HSShort GlobalTheory.HSChoice MvPolynomial


