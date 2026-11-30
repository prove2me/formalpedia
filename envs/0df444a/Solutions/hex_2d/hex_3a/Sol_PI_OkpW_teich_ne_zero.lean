-- Prove2me | solution 1 for PI.OkpW.teich_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:16:28.088129+00:00
-- url     : https://prove2.me/submissions/2e3590f8-f6ad-46c2-b19d-5f8cb2bdf92a

import Mathlib
import Definitions.hex_37.hex_3a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_InertPrimeTeichmuller_DvdPowQSub
import Definitions.hex_10.hex_73.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_InertPrimeTeichmuller_TeichNeZero
import Theorems.hex_98.hex_71.Thm_PI_OkpW_norm_tau_unit
import Theorems.hex_ab.hex_5e.Thm_PI_OkpW_pinv_lt_one
import Theorems.hex_5a.hex_48.Thm_PI_OkpW_teich_close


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
    (ha : ¬ (p : 𝓞 K) ∣ a) : teich τ a ≠ 0 := by
  intro h0
  have hc := teich_close τ hq a
  rw [h0, zero_sub, norm_neg, norm_tau_unit τ hP ha] at hc
  linarith [pinv_lt_one (p := p)]
end PI.OkpW
