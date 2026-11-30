-- Prove2me | Definitions.hex_46.hex_b9.Def_Development_DiscreteGroups_GlobalIrreducibility_DzDigDef
-- name    : Development_DiscreteGroups_GlobalIrreducibility_DzDigDef
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T14:00:27.939934+00:00
-- url     : https://prove2.me/theorems/46b96222-6827-567c-808e-931288fa77b5
-- title:
--   Dz Dig Def
-- statement:
--   Definitions and structural lemmas for Dz Dig Def, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzDigDef.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace DiscreteGroups.sglob.DzType
def Dig : Prop :=
  ∀ (p n : ℕ), p.Prime → 2 ≤ n → 16 * n ^ 2 < p → ∀ k k' : ℕ,
    (∀ i j, i < n → j < n → k * p ^ i ≡ k * p ^ j [MOD p ^ n - 1] → i = j) →
    (∀ i j, i < n → j < n → k' * p ^ i ≡ k' * p ^ j [MOD p ^ n - 1] → i = j) →
    (∀ u b : ℕ, u.Coprime (p ^ n - 1) →
      (Nat.digits p ((u * k + b * ((p ^ n - 1) / (p - 1))) % (p ^ n - 1))).sum +
          (Nat.digits p (u * k' % (p ^ n - 1))).sum =
        (Nat.digits p ((u * k' + b * ((p ^ n - 1) / (p - 1))) % (p ^ n - 1))).sum +
          (Nat.digits p (u * k % (p ^ n - 1))).sum) →
    ∃ i : ℕ, k' ≡ k * p ^ i [MOD p ^ n - 1]
end DiscreteGroups.sglob.DzType


