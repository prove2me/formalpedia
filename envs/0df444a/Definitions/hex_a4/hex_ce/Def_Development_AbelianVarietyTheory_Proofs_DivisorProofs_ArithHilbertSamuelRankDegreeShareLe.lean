-- Prove2me | Definitions.hex_a4.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithHilbertSamuelRankDegreeShareLe
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithHilbertSamuelRankDegreeShareLe
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-07T19:05:14.984154+00:00
-- url     : https://prove2.me/theorems/a4ce2f7e-b539-586a-8e65-a0b755c41cec
-- title:
--   Arith Hilbert Samuel Rank Degree Share Le
-- statement:
--   Definitions and structural lemmas for Arith Hilbert Samuel Rank Degree Share Le, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArithHilbertSamuelRankDegreeShareLe.lean

import Mathlib
import Definitions.hex_6e.hex_af.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IntegralBound
import Definitions.hex_28.hex_b2.Def_Formalism_HarderNarasimhan_StatementPl
import Definitions.hex_b8.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlobalSectionRankLowerBoundOfHilbertSamuelStatement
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
namespace GlobalTheory.HSCore
end GlobalTheory.HSCore


