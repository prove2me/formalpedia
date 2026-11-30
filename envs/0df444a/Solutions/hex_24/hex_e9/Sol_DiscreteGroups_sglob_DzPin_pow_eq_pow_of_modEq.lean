-- Prove2me | solution 1 for DiscreteGroups.sglob.DzPin.pow_eq_pow_of_modEq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T15:15:25.039449+00:00
-- url     : https://prove2.me/submissions/984de039-9a3a-47f3-9e87-5bd563633ead

import Mathlib
import Definitions.hex_f9.hex_31.Def_Development_DiscreteGroups_GlobalIrreducibility_DzStickValMain
import Definitions.hex_2c.hex_ef.Def_Development_DiscreteGroups_GlobalIrreducibility_DzPinA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Polynomial
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzPin
namespace DiscreteGroups.sglob.DzPin
theorem _root_.solution {M : Type*} [Monoid M] {x : M} {N a b : ℕ} (h : x ^ N = 1)
    (hab : a ≡ b [MOD N]) : x ^ a = x ^ b := by
  have e1 : ∀ c : ℕ, x ^ c = x ^ (c % N) := by
    intro c
    conv_lhs => rw [← Nat.mod_add_div c N, pow_add, pow_mul, h, one_pow, mul_one]
  rw [e1 a, e1 b, show a % N = b % N from hab]
end DiscreteGroups.sglob.DzPin
