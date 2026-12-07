-- Prove2me | Definitions.hex_a7.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChooseMulIntersectionNumberLeSectionDim
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChooseMulIntersectionNumberLeSectionDim
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-07T18:58:01.680711+00:00
-- url     : https://prove2.me/theorems/a726edb0-3a3b-550c-999b-cde44d184ccd
-- title:
--   Choose Mul Intersection Number Le Section Dim
-- statement:
--   Definitions and structural lemmas for Choose Mul Intersection Number Le Section Dim, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChooseMulIntersectionNumberLeSectionDim.lean

import Mathlib
import Definitions.hex_6e.hex_af.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IntegralBound
import Definitions.hex_28.hex_b2.Def_Formalism_HarderNarasimhan_StatementPl
import Definitions.hex_d6.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperplaneSectionVanishingShiftStatement
import Definitions.hex_d8.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZeroDimSupportEulerCharStatement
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


