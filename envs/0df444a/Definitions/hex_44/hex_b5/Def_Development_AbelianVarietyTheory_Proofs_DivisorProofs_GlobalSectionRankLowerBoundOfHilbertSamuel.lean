-- Prove2me | Definitions.hex_44.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlobalSectionRankLowerBoundOfHilbertSamuel
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlobalSectionRankLowerBoundOfHilbertSamuel
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-07T19:01:54.645715+00:00
-- url     : https://prove2.me/theorems/44b53634-58f9-52c1-a0d0-4040355ff79f
-- title:
--   Global Section Rank Lower Bound Of Hilbert Samuel
-- statement:
--   Definitions and structural lemmas for Global Section Rank Lower Bound Of Hilbert Samuel, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GlobalSectionRankLowerBoundOfHilbertSamuel.lean

import Mathlib
import Definitions.hex_6e.hex_af.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IntegralBound
import Definitions.hex_28.hex_b2.Def_Formalism_HarderNarasimhan_StatementPl
import Definitions.hex_b5.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KawamataViehwegVanishingNumberFieldTwistStatement
import Definitions.hex_31.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChooseMulIntersectionNumberLeSectionDimStatement
import Definitions.hex_b9.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsLinearMapMultilinearMapBaseChange
import Definitions.hex_82.hex_47.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_RingKrullDimQuotientEqOfMemMinimalPrimes
import Definitions.hex_c8.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_RingKrullDimOfEtaleMvPolynomial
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
set_option autoImplicit false
namespace GlobalTheory.HSCore.RankBound
end GlobalTheory.HSCore.RankBound


