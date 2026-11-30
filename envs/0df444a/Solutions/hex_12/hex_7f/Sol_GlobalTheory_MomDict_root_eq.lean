-- Prove2me | solution 1 for GlobalTheory.MomDict.root_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T02:53:43.423611+00:00
-- url     : https://prove2.me/submissions/640910c1-f055-48ab-8d5d-1bac498808b4

import Mathlib
import Definitions.hex_08.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LatIntZero
import Definitions.hex_8b.hex_6f.Def_Formalism_LocalToGlobal_KernelLattices_LateralTheory
import Definitions.hex_6c.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IdealPeriodLatticeOfCurveDatum
import Definitions.hex_3d.hex_99.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_CmBaseFieldIntegersAndCurveIdealFacts

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Classical Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker GlobalTheory.MomN
open GlobalTheory GlobalTheory.MomDict
open GlobalTheory.MomOne
namespace GlobalTheory.MomDict
theorem _root_.solution (d : ℕ) (hd : d % 4 = 3) (t n : ℤ) (hD : t ^ 2 - 4 * n = -(d : ℤ)) (β : ℂ)
    (hβ : β ^ 2 = t * β - n) : ∃ k : ℤ, β = k + wK d ∨ β = k - wK d := by
  obtain ⟨k, hk⟩ : ∃ k : ℤ, t = 2 * k + 1 := by
    rcases Int.even_or_odd' t with ⟨k, rfl | rfl⟩
    · exfalso
      have : (2 * k) ^ 2 = 4 * (k * k) := by ring
      rw [this] at hD
      generalize k * k = m at hD
      omega
    · exact ⟨k, rfl⟩
  obtain ⟨s, hs2, hw⟩ : ∃ s : ℂ, s ^ 2 = -(d : ℂ) ∧ wK d = (1 + s) / 2 := by
    refine ⟨Complex.I * ((Real.sqrt d : ℝ) : ℂ), ?_, rfl⟩
    rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    push_cast; ring
  have hDc : (t : ℂ) ^ 2 - 4 * n = -(d : ℂ) := by exact_mod_cast hD
  have hprod : (2 * β - t - s) * (2 * β - t + s) = 0 := by
    linear_combination 4 * hβ + hDc - hs2
  have hkc : (t : ℂ) = 2 * k + 1 := by exact_mod_cast hk
  rcases mul_eq_zero.1 hprod with h | h
  · refine ⟨k, Or.inl ?_⟩
    rw [hw]; linear_combination h / 2 + hkc / 2
  · refine ⟨k + 1, Or.inr ?_⟩
    rw [hw]; push_cast; linear_combination h / 2 + hkc / 2
end GlobalTheory.MomDict
