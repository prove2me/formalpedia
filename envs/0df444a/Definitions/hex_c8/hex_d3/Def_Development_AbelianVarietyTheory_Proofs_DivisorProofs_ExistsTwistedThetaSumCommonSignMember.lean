-- Prove2me | Definitions.hex_c8.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTwistedThetaSumCommonSignMember
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTwistedThetaSumCommonSignMember
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-18T02:55:02.242602+00:00
-- url     : https://prove2.me/theorems/c8d3ed81-4c67-5e4c-98e2-28b8fe31caa2
-- title:
--   Exists Twisted Theta Sum Common Sign Member
-- statement:
--   Definitions and structural lemmas for Exists Twisted Theta Sum Common Sign Member, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTwistedThetaSumCommonSignMember.lean

import Mathlib
import Definitions.hex_24.hex_2f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TwistAtEach
import Definitions.hex_31.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasTraitsOnOfHasTraitsP
import Definitions.hex_9b.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTorusCharOfLabelOrthogonalDividing
import Definitions.hex_4e.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedAdicSumTermsOfFractionFieldSum
import Definitions.hex_61.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_YKThNeZero
import Definitions.hex_e6.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusCharEqWeilGen
import Definitions.hex_f1.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRigTorsFrame
import Definitions.hex_bd.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsYyAlt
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


