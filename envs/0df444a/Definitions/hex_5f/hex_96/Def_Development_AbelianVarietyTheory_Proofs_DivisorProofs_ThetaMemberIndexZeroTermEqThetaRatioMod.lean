-- Prove2me | Definitions.hex_5f.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaMemberIndexZeroTermEqThetaRatioMod
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaMemberIndexZeroTermEqThetaRatioMod
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-18T03:15:13.840483+00:00
-- url     : https://prove2.me/theorems/5f96c467-477b-5a87-8f94-00f7a5abb188
-- title:
--   Theta Member Index Zero Term Eq Theta Ratio Mod
-- statement:
--   Definitions and structural lemmas for Theta Member Index Zero Term Eq Theta Ratio Mod, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaMemberIndexZeroTermEqThetaRatioMod.lean

import Mathlib
import Definitions.hex_24.hex_2f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TwistAtEach
import Definitions.hex_31.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasTraitsOnOfHasTraitsP
import Definitions.hex_7b.hex_04.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FinalTheorems
import Definitions.hex_be.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotTwistSumZeroFamily
import Definitions.hex_43.hex_fe.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsMemberPOfIsMember
import Definitions.hex_08.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumIOfSumFMul
import Definitions.hex_a2.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaMemberTermNonzeroIndexMemMaximalIdealStatement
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
namespace GlobalTheory.GSep.ConstTerm
end GlobalTheory.GSep.ConstTerm


