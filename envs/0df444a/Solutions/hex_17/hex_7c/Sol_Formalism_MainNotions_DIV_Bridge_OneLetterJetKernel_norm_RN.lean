-- Prove2me | solution 1 for Formalism.MainNotions.DIV.Bridge.OneLetterJetKernel.norm_RN
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T20:38:52.341958+00:00
-- url     : https://prove2.me/submissions/cb59cbf7-ea77-44f4-85bd-945b63e88644

import Definitions.hex_30.hex_52.Def_Formalism_SharpRestriction_Divisibility_JetPolynomialLogs_DworkPowerSeriesWeights
import Definitions.hex_78.hex_6d.Def_Formalism_GaussJetBounds_GaussJetProofs_LogarithmWeightComparison
import Definitions.hex_86.hex_84.Def_Formalism_GaussJetBounds_GaussJetProofs_OrbMul
import Definitions.hex_50.hex_5e.Def_Formalism_GaussJetBounds_GaussJetProofs_OneGauss
import Definitions.hex_96.hex_ea.Def_Formalism_GaussJetBounds_GaussJetProofs_ConstantCoeffAevalLinP
import Definitions.hex_47.hex_d4.Def_Formalism_SharpRestriction_Divisibility_JetPolynomialLogs_OneLetterJetKernel
import Theorems.hex_92.hex_7c.Thm_Formalism_MainNotions_DIV_Bridge_OneLetterJetKernel_norm_le_one_of_mem_RN
import Theorems.hex_b4.hex_73.Thm_Formalism_MainNotions_DIV_Bridge_OneLetterJetKernel_dvd_of_norm_lt_one
import Theorems.hex_ed.hex_1e.Thm_Formalism_FG_FormalGroupCoefficients_key
import Theorems.hex_d4.hex_18.Thm_Formalism_MainNotions_DIV_Bridge_DworkPowerSeriesWeights_norm_l
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open scoped BigOperators
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Bridge Formalism.MainNotions.DIV.Bridge.OneLetterJetKernel
open Formalism.MainNotions Formalism.DworkPowerSeriesWeights Formalism.IncomingBounds Formalism.MainNotions.DIV.Bridge.DworkPowerSeriesWeights
variable (l : ℕ) [Fact l.Prime]
namespace Formalism.MainNotions.DIV.Bridge.OneLetterJetKernel
theorem _root_.solution {N : ℕ} (hN : 0 < N) (hcop : Nat.Coprime l N) (hl2 : l ≠ 2) {z : ℂ_[l]}
    (hz : z ∈ RN l N) (hz0 : z ≠ 0) : ∃ k : ℕ, ‖z‖ = ‖(l : ℂ_[l])‖ ^ k := by
  have hl1 : ‖(l : ℂ_[l])‖ < 1 := by
    rw [norm_l]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : l.Prime).one_lt)
  have hl0 : 0 < ‖(l : ℂ_[l])‖ := by
    rw [norm_l]; exact inv_pos.mpr (by exact_mod_cast (Fact.out : l.Prime).pos)
  have key : ∀ n : ℕ, ∀ z ∈ RN l N, ‖(l : ℂ_[l])‖ ^ n < ‖z‖ → ∃ k : ℕ, ‖z‖ = ‖(l : ℂ_[l])‖ ^ k := by
    intro n
    induction n with
    | zero =>
      intro z hz h
      exact absurd (norm_le_one_of_mem_RN l hN hz) (by rw [pow_zero] at h; exact not_le.mpr h)
    | succ n ih =>
      intro z hz h
      rcases eq_or_lt_of_le (norm_le_one_of_mem_RN l hN hz) with h1 | h1
      · exact ⟨0, by rw [h1, pow_zero]⟩
      · obtain ⟨r, hr, rfl⟩ := dvd_of_norm_lt_one l hN hcop hl2 hz h1
        rw [norm_mul, pow_succ, mul_comm (‖(l : ℂ_[l])‖ ^ n)] at h
        obtain ⟨k, hk⟩ := ih r hr (lt_of_mul_lt_mul_left h hl0.le)
        exact ⟨k + 1, by rw [norm_mul, hk, pow_succ, mul_comm]⟩
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.mpr hz0) hl1
  exact key n z hz hn
end Formalism.MainNotions.DIV.Bridge.OneLetterJetKernel
