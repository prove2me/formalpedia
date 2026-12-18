-- Prove2me | Definitions.hex_4e.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_E8PowerFibreConjugateEvaluationIsoStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_E8PowerFibreConjugateEvaluationIsoStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-18T02:49:43.831188+00:00
-- url     : https://prove2.me/theorems/4ea9fa1f-5b15-5b2b-876f-d52ac00efaf7
-- title:
--   E8 Power Fibre Conjugate Evaluation Iso Statement
-- statement:
--   Definitions and structural lemmas for E8 Power Fibre Conjugate Evaluation Iso Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/E8PowerFibreConjugateEvaluationIsoStatement.lean

import Mathlib
import Definitions.hex_29.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_E8PowerFibreConjugateEvaluationIso
import Mathlib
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


