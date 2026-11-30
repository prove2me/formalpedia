-- Prove2me | solution 1 for GlobalTheory.SubringSeries.coeff_frob_cases
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T09:10:32.108701+00:00
-- url     : https://prove2.me/submissions/d64cdb44-8551-4018-8b39-337f14239893

import Mathlib
import Definitions.hex_9f.hex_8d.Def_Formalism_FormalGroupWitt_FormalGroupWittProofs_EqSingleOfDegreeEqOne
import Definitions.hex_b9.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LogSubstExpSubOne
import Theorems.hex_3f.hex_7b.Thm_GlobalTheory_SubringSeries_frob_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SubringSeries
open MvPowerSeries Formalism.FG.InjVAux
variable {K : Type} [Field K] {κ : Type}
variable {A : Subring K}
variable {p : ℕ} {hp : p ≠ 0} {σ : K →+* K}
namespace GlobalTheory.SubringSeries
theorem _root_.solution (F : MvPowerSeries κ K) (n : κ →₀ ℕ) :
    coeff n (frob p hp σ κ F) = 0 ∨ ∃ m, p • m = n ∧ coeff n (frob p hp σ κ F) = σ (coeff m F) := by
  by_cases hd : ∀ i, p ∣ n i
  · obtain ⟨m, hm⟩ : ∃ m : κ →₀ ℕ, p • m = n := ⟨n.mapRange (fun a => a / p) (by simp),
      by ext i; simp [Nat.mul_div_cancel' (hd i)]⟩
    exact Or.inr ⟨m, hm, by rw [← hm, frob_apply, coeff_expand_smul, coeff_map]⟩
  · push Not at hd
    obtain ⟨i, hi⟩ := hd
    exact Or.inl (by rw [frob_apply, coeff_expand_of_not_dvd p hp _ hi])
end GlobalTheory.SubringSeries
