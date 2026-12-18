-- Prove2me | Definitions.hex_a0.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedThetaSumZetaPowerResidueDividingLabel
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedThetaSumZetaPowerResidueDividingLabel
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-18T02:42:21.850485+00:00
-- url     : https://prove2.me/theorems/a0f027a1-bce2-5ddf-bb8b-45fd54804748
-- title:
--   Twisted Theta Sum Zeta Power Residue Dividing Label
-- statement:
--   Definitions and structural lemmas for Twisted Theta Sum Zeta Power Residue Dividing Label, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedThetaSumZetaPowerResidueDividingLabel.lean

import Mathlib
import Definitions.hex_3f.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsStalkZeta
import Definitions.hex_7b.hex_04.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FinalTheorems
import Definitions.hex_d3.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DividingThetaConstantsGenerateIntegralTorsionLabStatement
import Definitions.hex_f9.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistWeightWellDefinedOnLatticeClassStatement
import Definitions.hex_60.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaModelMemberTermMemMaximalIdealStatement
import Definitions.hex_e0.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivisorStalkEvaluationLinearMapFamilyStatement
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
namespace GlobalTheory.Poinc.Sep.TwistResid
end GlobalTheory.Poinc.Sep.TwistResid


