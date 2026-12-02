-- Prove2me | Definitions.hex_23.hex_12.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_EqOfNatCastMem
-- name    : Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_EqOfNatCastMem
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-02T09:36:45.538566+00:00
-- url     : https://prove2.me/theorems/2312a414-6d25-552a-87c0-8379b641cc84
-- title:
--   Eq Of Nat Cast Mem
-- statement:
--   Definitions and structural lemmas for Eq Of Nat Cast Mem, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/EqOfNatCastMem.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
@[reducible] noncomputable def UpperTheory.Reformulated.B.Yza3.Pl :
    Type :=
    IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ)
noncomputable def UpperTheory.Reformulated.B.Yza3.normV.{u_1} :
    {F : Type u_1} → [inst : Field F] → IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F) → ℕ :=
    fun {F : Type u_1} [Field F] (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F)) ↦
      Nat.card (NumberField.RingOfIntegers F ⧸ v.asIdeal)
namespace UpperTheory.Reformulated.B.Yza3
end UpperTheory.Reformulated.B.Yza3


