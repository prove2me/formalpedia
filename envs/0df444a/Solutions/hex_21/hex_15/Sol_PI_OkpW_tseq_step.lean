-- Prove2me | solution 1 for PI.OkpW.tseq_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T18:33:22.788228+00:00
-- url     : https://prove2.me/submissions/998a8c46-8a58-495a-854b-1ee50f01ce99

import Mathlib
import Definitions.hex_f5.hex_0b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_InertPrimeTeichmuller_CFrob
import Definitions.hex_37.hex_3a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_InertPrimeTeichmuller_DvdPowQSub
import Theorems.hex_82.hex_7d.Thm_PI_OkpW_dvd_pow_q_sub
import Theorems.hex_be.hex_30.Thm_PI_OkpW_norm_tau_dvd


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
namespace PI.OkpW
theorem _root_.solution (τ : K →+* ℂ_[p]) (hq : ∀ b : 𝓞 K, (p : 𝓞 K) ∣ b ^ (p ^ 2) - b) (a : 𝓞 K)
    (k : ℕ) : ‖tseq τ a (k + 1) - tseq τ a k‖ ≤ (p : ℝ)⁻¹ ^ (k + 1) := by
  have h1 := dvd_pow_q_sub (a ^ (p ^ 2)) a (hq a) k
  rw [← pow_mul, ← pow_succ'] at h1
  have := norm_tau_dvd τ h1
  simpa [tseq, map_sub] using this
end PI.OkpW
