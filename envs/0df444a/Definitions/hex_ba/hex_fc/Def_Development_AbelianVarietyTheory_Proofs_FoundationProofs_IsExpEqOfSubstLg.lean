-- Prove2me | Definitions.hex_ba.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsExpEqOfSubstLg
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsExpEqOfSubstLg
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-27T09:37:02.56677+00:00
-- url     : https://prove2.me/theorems/bafc1cb6-c7d1-4e9c-b05f-63901f7ef67e
-- title:
--   Is Exp Eq Of Subst Lg
-- statement:
--   Definitions and structural lemmas for Is Exp Eq Of Subst Lg, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsExpEqOfSubstLg.lean

import Mathlib
import Definitions.hex_53.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSatFrame
import Definitions.hex_35.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_EqZeroOrSingleOfDegreeLtTwo
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries ReciprocityTheory.PGsh
namespace GlobalTheory.FGDepth
variable {C : Type} [Field C] {v : AddValuation C (WithTop ℝ)}
end GlobalTheory.FGDepth


