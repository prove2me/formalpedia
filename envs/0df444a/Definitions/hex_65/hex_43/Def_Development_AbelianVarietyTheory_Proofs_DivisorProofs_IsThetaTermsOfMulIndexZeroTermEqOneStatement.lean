-- Prove2me | Definitions.hex_65.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsThetaTermsOfMulIndexZeroTermEqOneStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsThetaTermsOfMulIndexZeroTermEqOneStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T12:57:00.403016+00:00
-- url     : https://prove2.me/theorems/65437487-dbfc-5e4e-ae3e-c9191e907c90
-- title:
--   Is Theta Terms Of Mul Index Zero Term Eq One Statement
-- statement:
--   Definitions and structural lemmas for Is Theta Terms Of Mul Index Zero Term Eq One Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsThetaTermsOfMulIndexZeroTermEqOneStatement.lean

import Mathlib
import Definitions.hex_4f.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsThetaTermsOfMulIndexZeroTermEqOne
import Definitions.hex_8f.hex_19.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsChartMemberP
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


