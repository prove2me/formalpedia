-- Prove2me | Definitions.hex_77.hex_f5.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_VqInduction
-- name    : Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_VqInduction
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T22:36:21.937914+00:00
-- url     : https://prove2.me/theorems/77f53d65-5ed0-5234-9bc0-d75f7c454645
-- title:
--   Vq Induction
-- statement:
--   Definitions and structural lemmas for Vq Induction, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/VqInduction.lean

import Mathlib
import Definitions.hex_02.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotCompactOfMEqOne
import Definitions.hex_64.hex_99.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCyclotomicExtensionQI
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
@[reducible] noncomputable def UpperTheory.Reformulated.B.Qk61.VQ :
    {p : ℕ} → [inst : Fact (Nat.Prime p)] → GlobalTheory.UPel.HT.Datum p → Type :=
    fun {p : ℕ} [Fact (Nat.Prime p)] (D : GlobalTheory.UPel.HT.Datum p) ↦ TensorProduct ℤ ℚ D.La


