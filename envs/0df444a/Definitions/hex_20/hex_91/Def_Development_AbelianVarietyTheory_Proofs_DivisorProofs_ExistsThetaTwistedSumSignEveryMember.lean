-- Prove2me | Definitions.hex_20.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsThetaTwistedSumSignEveryMember
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsThetaTwistedSumSignEveryMember
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T08:17:05.070484+00:00
-- url     : https://prove2.me/theorems/209196eb-ff46-59f8-9ff9-07528b92af66
-- title:
--   Exists Theta Twisted Sum Sign Every Member
-- statement:
--   Definitions and structural lemmas for Exists Theta Twisted Sum Sign Every Member, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsThetaTwistedSumSignEveryMember.lean

import Mathlib
import Definitions.hex_3f.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsStalkZeta
import Definitions.hex_92.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisedMemberDividingThetaConstantNeZero
import Definitions.hex_e9.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsYy
import Definitions.hex_39.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTorusTorsionPointOfLabelOrthogonalStatement
import Definitions.hex_fb.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusCharEqWeil
import Definitions.hex_71.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedSumTermsEqThetaConstantTranslateStatement
import Definitions.hex_08.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumIOfSumFMul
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
open GlobalTheory.UT ReciprocityTheory.ChartRestriction.G.DVR
open GlobalTheory.Poinc.Sep
noncomputable section


