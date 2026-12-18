-- Prove2me | Definitions.hex_7f.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivisorStalkEvaluationLinearMapFamily
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivisorStalkEvaluationLinearMapFamily
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-18T02:23:19.40848+00:00
-- url     : https://prove2.me/theorems/7fdc2faf-ed66-5460-8eae-af2f09cb7c91
-- title:
--   Divisor Stalk Evaluation Linear Map Family
-- statement:
--   Definitions and structural lemmas for Divisor Stalk Evaluation Linear Map Family, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DivisorStalkEvaluationLinearMapFamily.lean

import Mathlib
import Definitions.hex_3f.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsStalkZeta
import Definitions.hex_7b.hex_04.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FinalTheorems
import Definitions.hex_44.hex_23.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsUniqueAdjoint
import Definitions.hex_08.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumIOfSumFMul
import Definitions.hex_92.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisedMemberDividingThetaConstantNeZero
import Definitions.hex_60.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaModelMemberTermMemMaximalIdealStatement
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
open GlobalTheory.Poinc.Sep
namespace GlobalTheory.Poinc.Sep
end GlobalTheory.Poinc.Sep


