-- Prove2me | Definitions.hex_29.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_E8PowerFibreConjugateEvaluationIso
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_E8PowerFibreConjugateEvaluationIso
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-18T02:43:11.301667+00:00
-- url     : https://prove2.me/theorems/293a5f1c-2f70-5176-b95f-04730f0e0899
-- title:
--   E8 Power Fibre Conjugate Evaluation Iso
-- statement:
--   Definitions and structural lemmas for E8 Power Fibre Conjugate Evaluation Iso, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/E8PowerFibreConjugateEvaluationIso.lean

import Mathlib
import Definitions.hex_a6.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaSeriesSharpReferenceSixteenTermsStatement
import Definitions.hex_11.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FibreIsoCarriesSharpPointsToConjugatesStatement
import Definitions.hex_5f.hex_d4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsChartMember
import Definitions.hex_7b.hex_04.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FinalTheorems
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg
open scoped CategoryTheory.Obj
open ReciprocityTheory.AnForm.R GlobalTheory.ZH GlobalTheory.Poinc GlobalTheory.Poinc.Sep
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.Poinc.Sep
end GlobalTheory.Poinc.Sep


