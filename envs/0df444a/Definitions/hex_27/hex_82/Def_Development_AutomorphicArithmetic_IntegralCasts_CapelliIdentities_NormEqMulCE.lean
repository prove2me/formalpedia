-- Prove2me | Definitions.hex_27.hex_82.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_NormEqMulCE
-- name    : Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_NormEqMulCE
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T11:40:49.820879+00:00
-- url     : https://prove2.me/theorems/27821fff-ede9-4609-bc13-e67f9efd0477
-- title:
--   Norm Eq Mul CE
-- statement:
--   Definitions and structural lemmas for Norm Eq Mul CE, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/NormEqMulCE.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable def UpperTheory.Reformulated.B.Qh29.cE :
    (E : Type) → [inst : Field E] → [inst_1 : NumberField E] → [NumberField.IsCMField E] → E ≃+* E :=
    fun (E : Type) [Field E] [NumberField E] [NumberField.IsCMField E] ↦ (NumberField.IsCMField.complexConj E).toRingEquiv


