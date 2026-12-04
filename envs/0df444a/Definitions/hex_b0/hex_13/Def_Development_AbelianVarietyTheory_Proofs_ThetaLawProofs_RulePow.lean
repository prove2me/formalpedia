-- Prove2me | Definitions.hex_b0.hex_13.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_RulePow
-- name    : Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_RulePow
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T02:37:43.118504+00:00
-- url     : https://prove2.me/theorems/b013c50f-81fe-5c60-a77e-7f2b364a77f1
-- title:
--   Rule Pow
-- statement:
--   Definitions and structural lemmas for Rule Pow, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaLawProofs/RulePow.lean

import Mathlib
import Definitions.hex_8d.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_KeyRootOfKeyFormula
import Definitions.hex_11.hex_24.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_KeyRuleOneOfKeyFormula
import Definitions.hex_6d.hex_9d.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_KeyFormulaPowOfKeyFormula
import Definitions.hex_6b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllUniformizationLawsHold
import Definitions.hex_32.hex_82.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ThetaKeyRulePowComplexStatement
import Definitions.hex_c8.hex_af.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_KeyDataDescendCountableSubringsStatement
import Definitions.hex_ee.hex_75.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsKeyPBRing
import Definitions.hex_7a.hex_46.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsIsKeyPow
import Definitions.hex_ad.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsIsGrpPullbackPow
import Definitions.hex_4d.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ThetaKeyRuleExistsOfAlgebraicInvariants
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.KeyCl
namespace GlobalTheory.KeyCl
end GlobalTheory.KeyCl


