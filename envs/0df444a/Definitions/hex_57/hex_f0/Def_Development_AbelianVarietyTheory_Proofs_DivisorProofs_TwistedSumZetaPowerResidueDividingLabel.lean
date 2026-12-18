-- Prove2me | Definitions.hex_57.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedSumZetaPowerResidueDividingLabel
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedSumZetaPowerResidueDividingLabel
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-18T03:26:04.090499+00:00
-- url     : https://prove2.me/theorems/57f06517-2f28-5a17-aa92-ade4a7690139
-- title:
--   Twisted Sum Zeta Power Residue Dividing Label
-- statement:
--   Definitions and structural lemmas for Twisted Sum Zeta Power Residue Dividing Label, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedSumZetaPowerResidueDividingLabel.lean

import Mathlib
import Definitions.hex_24.hex_2f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TwistAtEach
import Definitions.hex_72.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemDividingLabelsIffClassZeroStatement
import Definitions.hex_b6.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaMemberTwistWeightWellDefinedLatticeStatement
import Definitions.hex_a2.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaMemberTermNonzeroIndexMemMaximalIdealStatement
import Definitions.hex_db.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaMemberIndexZeroTermEqThetaRatioModStatement
import Definitions.hex_31.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasTraitsOnOfHasTraitsP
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
namespace GlobalTheory.GSep.TwistResid
end GlobalTheory.GSep.TwistResid


