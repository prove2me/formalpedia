-- Prove2me | Definitions.hex_bd.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StalkEvaluationRootOfUnityValueMemberStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_StalkEvaluationRootOfUnityValueMemberStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T13:14:05.1062+00:00
-- url     : https://prove2.me/theorems/bdd65db0-aec6-5542-bc47-3b32d939efa6
-- title:
--   Stalk Evaluation Root Of Unity Value Member Statement
-- statement:
--   Definitions and structural lemmas for Stalk Evaluation Root Of Unity Value Member Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StalkEvaluationRootOfUnityValueMemberStatement.lean

import Mathlib
import Definitions.hex_d1.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StalkEvaluationRootOfUnityValueMember
import Mathlib
import Definitions.hex_2d.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LamRange
import Definitions.hex_7b.hex_04.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FinalTheorems
import Definitions.hex_ba.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrPull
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
open GlobalTheory.UT ReciprocityTheory.ChartRestriction.G.DVR
open GlobalTheory.Poinc.Sep.BaseTerms


