-- Prove2me | Definitions.hex_1d.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedThetaSumZetaExponentIndepOfMember
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedThetaSumZetaExponentIndepOfMember
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-18T03:56:27.757061+00:00
-- url     : https://prove2.me/theorems/1db8f026-9025-5a77-a6e2-a52ba75e29dc
-- title:
--   Twisted Theta Sum Zeta Exponent Indep Of Member
-- statement:
--   Definitions and structural lemmas for Twisted Theta Sum Zeta Exponent Indep Of Member, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedThetaSumZetaExponentIndepOfMember.lean

import Mathlib
import Definitions.hex_24.hex_2f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TwistAtEach
import Definitions.hex_31.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasTraitsOnOfHasTraitsP
import Definitions.hex_7b.hex_04.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FinalTheorems
import Definitions.hex_82.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SumFCalculus
import Definitions.hex_6d.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedSumExponentsDifferAffineTwoMembersStatement
import Definitions.hex_60.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedSumZetaPowerResidueDividingLabelStatement
import Definitions.hex_91.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NegMemDividingLabelsThetaSystemStatement
import Definitions.hex_7c.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaMemberExistsTermsDividingGroupLabelStatement
import Definitions.hex_b6.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaMemberTwistWeightWellDefinedLatticeStatement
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
namespace GlobalTheory.GSep.TwistIndep
end GlobalTheory.GSep.TwistIndep
namespace GlobalTheory.GSep
open GlobalTheory.GSep.TwistIndep
end GlobalTheory.GSep


