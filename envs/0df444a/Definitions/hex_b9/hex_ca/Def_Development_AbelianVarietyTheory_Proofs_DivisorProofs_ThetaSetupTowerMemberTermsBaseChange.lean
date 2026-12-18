-- Prove2me | Definitions.hex_b9.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaSetupTowerMemberTermsBaseChange
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaSetupTowerMemberTermsBaseChange
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-18T01:58:54.940615+00:00
-- url     : https://prove2.me/theorems/b9ca917f-01e7-5dcb-86ce-08df57f4a4de
-- title:
--   Theta Setup Tower Member Terms Base Change
-- statement:
--   Definitions and structural lemmas for Theta Setup Tower Member Terms Base Change, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaSetupTowerMemberTermsBaseChange.lean

import Mathlib
import Definitions.hex_2d.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LamRange
import Definitions.hex_7b.hex_04.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FinalTheorems
import Definitions.hex_92.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisedMemberDividingThetaConstantNeZero
import Definitions.hex_3a.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMemberTermsIntegralUnitShiftStatement
import Definitions.hex_ba.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrPull
import Definitions.hex_bd.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StalkEvaluationRootOfUnityValueMemberStatement
import Definitions.hex_5d.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FramesAlongThetaTowerRootOfUnityPowerStatement
import Definitions.hex_70.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsThetaWitnessesBaseChangeMemberStatement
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
noncomputable section
namespace GlobalTheory.Poinc.Sep.BaseTerms
end GlobalTheory.Poinc.Sep.BaseTerms


