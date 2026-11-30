-- Prove2me | Definitions.hex_cd.hex_36.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IdeleLogAbsoluteValueEqLogIdeleModule
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IdeleLogAbsoluteValueEqLogIdeleModule
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T11:53:09.425569+00:00
-- url     : https://prove2.me/theorems/cd36bfc9-e17a-5e5f-a7bb-8b409959cb08
-- title:
--   Idele Log Absolute Value Eq Log Idele Module
-- statement:
--   Definitions and structural lemmas for Idele Log Absolute Value Eq Log Idele Module, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IdeleLogAbsoluteValueEqLogIdeleModule.lean

import Mathlib
import Definitions.hex_41.hex_66.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AbsCharNotUnitary
import Definitions.hex_48.hex_43.Def_GroundTheory_GlobalFields_IdeleGroups_IdeleNorms
import Definitions.hex_80.hex_b2.Def_GroundTheory_GlobalFields_TateThesis_GlobalZetaFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped nonZeroDivisors
noncomputable section
namespace GlobalTheory.IdeleLogNormCompare
open GroundTheory.Global GroundTheory.Global.IdeleGroup GlobalTheory.Mem.Chr.CharModel
variable (E : Type) [Field E] [NumberField E]
end GlobalTheory.IdeleLogNormCompare


