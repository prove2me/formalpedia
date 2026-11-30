-- Prove2me | solution 1 for PI.OkpW.teich_root
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:34:00.86201+00:00
-- url     : https://prove2.me/submissions/1719a77d-be51-4146-afa4-3b1b9684e2d2

import Mathlib
import Definitions.hex_37.hex_3a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_InertPrimeTeichmuller_DvdPowQSub
import Definitions.hex_10.hex_73.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_InertPrimeTeichmuller_TeichNeZero
import Theorems.hex_2d.hex_3a.Thm_PI_OkpW_teich_ne_zero
import Theorems.hex_57.hex_e6.Thm_PI_OkpW_teich_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Filter Topology
noncomputable section
open PI PI.OkpW
variable {K : Type} [Field K] [NumberField K] {p : ℕ} [hp : Fact p.Prime]
variable (hq : ∀ b : 𝓞 K, (p : 𝓞 K) ∣ b ^ (p ^ 2) - b)
include hq
namespace PI.OkpW
theorem _root_.solution (τ : K →+* ℂ_[p]) (hP : (Ideal.span {(p : 𝓞 K)}).IsPrime) {a : 𝓞 K}
    (ha : ¬ (p : 𝓞 K) ∣ a) : teich τ a ^ (p ^ 2 - 1) = 1 := by
  have hpow := teich_pow τ hq a
  have hne := teich_ne_zero hq τ hP ha
  have h1 : 1 ≤ p ^ 2 := Nat.one_le_pow _ _ hp.out.pos
  have he : teich τ a ^ (p ^ 2 - 1) * teich τ a = 1 * teich τ a := by
    rw [← pow_succ, Nat.sub_add_cancel h1, hpow, one_mul]
  exact mul_right_cancel₀ hne he
end PI.OkpW
