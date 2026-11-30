-- Prove2me | solution 1 for KStar.Ram.card_evenPart_condDvd_two_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T13:42:02.39814+00:00
-- url     : https://prove2.me/submissions/f04b9924-290b-4b0e-9f1f-56c8b07e8cb0

import Definitions.hex_90.hex_b1.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_InertiaRamification_CondDvd
import Definitions.hex_01.hex_b0.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_InertiaRamification_Average
import Definitions.hex_d7.hex_4e.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_InertiaRamification_TwoPower
import Theorems.hex_95.hex_cf.Thm_KStar_Ram_card_evenPart
import Theorems.hex_7f.hex_18.Thm_KStar_Ram_mem_condDvd_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
namespace KStar.Ram
open DirichletCharacter
variable {N : ℕ} [NeZero N]
private theorem twoPower_exists_odd {k : ℕ} (hk : 2 ^ k ∣ N) (h2 : 2 ≤ k) :
    ∃ ψ ∈ condDvd N (2 ^ k), ψ.Odd := by
  have h4 : 4 ∣ 2 ^ k := (pow_dvd_pow 2 h2 : 2 ^ 2 ∣ 2 ^ k)
  have h4N : 4 ∣ N := h4.trans hk
  let χ : DirichletCharacter ℂ 4 := ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)
  refine ⟨changeLevel h4N χ, ?_, ?_⟩
  · rw [(mem_condDvd_iff _ _).1]
    exact (conductor_dvd_of_mem_conductorSet _ (changeLevel_factorsThrough χ h4N)).trans h4
  · have h := changeLevel_eq_cast_of_dvd' χ h4N (a := -1) (isCoprime_one_left.neg_left)
    have h' : ZMod.χ₄ (-1) = -1 := by decide
    unfold DirichletCharacter.Odd
    push_cast at h
    rw [h]
    simp [χ, h']
end KStar.Ram
end

set_option autoImplicit false
open KStar KStar.Ram
open DirichletCharacter
variable {N : ℕ} [NeZero N]
namespace KStar.Ram
theorem _root_.solution {k : ℕ} (hk : 2 ^ k ∣ N) :
    Nat.card (evenPart (condDvd N (2 ^ k))) = 2 ^ (k - 2) := by
  have hc : Nat.card (condDvd N (2 ^ k)) = Nat.totient (2 ^ k) :=
    (mem_condDvd_iff (2 ^ k) 1).2 hk
  rcases Nat.lt_or_ge k 2 with h | h
  · have h1 : Nat.totient (2 ^ k) = 1 := by
      interval_cases k <;> simp
    have hle : Nat.card (evenPart (condDvd N (2 ^ k))) ≤ Nat.card (condDvd N (2 ^ k)) :=
      Subgroup.card_le_of_le inf_le_left
    have hpos : 0 < Nat.card (evenPart (condDvd N (2 ^ k))) := Nat.card_pos
    rw [show k - 2 = 0 by omega, pow_zero]
    omega
  · have h2 := (card_evenPart (condDvd N (2 ^ k))).2 (twoPower_exists_odd hk h)
    rw [hc, Nat.totient_prime_pow Nat.prime_two (by omega),
      show k - 1 = (k - 2) + 1 by omega, pow_succ] at h2
    omega
end KStar.Ram
