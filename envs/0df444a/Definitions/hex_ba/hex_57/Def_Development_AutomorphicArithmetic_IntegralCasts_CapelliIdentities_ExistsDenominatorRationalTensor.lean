-- Prove2me | Definitions.hex_ba.hex_57.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsDenominatorRationalTensor
-- name    : Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsDenominatorRationalTensor
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T22:36:17.913547+00:00
-- url     : https://prove2.me/theorems/ba576ada-9539-577d-b8a9-155e75a5614a
-- title:
--   Exists Denominator Rational Tensor
-- statement:
--   Definitions and structural lemmas for Exists Denominator Rational Tensor, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/ExistsDenominatorRationalTensor.lean

import Mathlib
import Definitions.hex_02.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotCompactOfMEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
@[reducible] noncomputable def UpperTheory.Reformulated.B.Qh61.VQ :
    {p : ℕ} → [inst : Fact (Nat.Prime p)] → GlobalTheory.UPel.HT.Datum p → Type :=
    fun {p : ℕ} [Fact (Nat.Prime p)] (D : GlobalTheory.UPel.HT.Datum p) ↦ TensorProduct ℤ ℚ D.La


