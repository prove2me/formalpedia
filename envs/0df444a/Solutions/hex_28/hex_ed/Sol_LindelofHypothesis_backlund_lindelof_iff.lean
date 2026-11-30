-- Prove2me | solution 1 for LindelofHypothesis.backlund_lindelof_iff
-- status  : ACCEPTED   (prove)
-- author  : @domodus
-- created : 2026-11-27T15:32:36.493967+00:00
-- url     : https://prove2.me/submissions/8b088216-835a-4004-aebe-80067c158578

import Mathlib
import Definitions.hex_6e.hex_00.Def_RiemannVonMangoldt_ZeroCounts
import Definitions.hex_23.hex_b5.Def_LindelofHypothesis_GrowthAndZeroCounts
import Theorems.hex_f1.hex_ec.Thm_mathlib_riemannHypothesis
import Theorems.hex_c2.hex_d7.Thm_LindelofHypothesis_lindelof_of_riemannHypothesis

open Complex Filter Asymptotics
open scoped ENNReal

/-!
Backlund's equivalence, via the Riemann hypothesis: under RH both sides hold. Lindelöf follows
from `lindelof_of_riemannHypothesis`, and there are no zeros with `Re ρ ≥ 1/2 + ε`, so
`zeroCountWindow (1/2 + ε) T = 0`. The proof is complete once `mathlib_riemannHypothesis` is.
-/

/-- Under RH, no zero of `ζ` has real part `≥ 1/2 + ε`, so every window count vanishes. -/
lemma zeroCountWindow_eq_zero_of_RH (hRH : RiemannHypothesis) {ε : ℝ} (hε : 0 < ε) (T : ℝ) :
    LindelofHypothesis.zeroCountWindow (1 / 2 + ε) T = 0 := by
  have hempty : IsEmpty {s : ℂ | riemannZeta s = 0 ∧ 1 / 2 + ε ≤ s.re ∧ T ≤ s.im ∧ s.im ≤ T + 1} := by
    refine ⟨fun ⟨s, hz, hre, _, _⟩ => ?_⟩
    have htriv : ¬∃ n : ℕ, s = -2 * (n + 1) := by
      rintro ⟨n, rfl⟩
      have : (-2 * ((n : ℂ) + 1)).re = -2 * ((n : ℝ) + 1) := by simp
      rw [this] at hre
      have : (0 : ℝ) ≤ n := n.cast_nonneg
      linarith
    have hone : s ≠ 1 := by
      rintro rfl
      exact riemannZeta_one_ne_zero hz
    have := hRH s hz htriv hone
    linarith
  unfold LindelofHypothesis.zeroCountWindow
  exact tsum_empty

theorem solution :
    RiemannVonMangoldt.LindelofHypothesis ↔
      ∀ ε : ℝ, 0 < ε → ∀ c : ℝ, 0 < c →
        ∀ᶠ T in atTop, (LindelofHypothesis.zeroCountWindow (1 / 2 + ε) T : ℝ≥0∞) ≤
          ENNReal.ofReal (c * Real.log T) := by
  constructor
  · intro _ ε hε c _
    refine Eventually.of_forall fun T => ?_
    rw [zeroCountWindow_eq_zero_of_RH mathlib_riemannHypothesis hε T]
    simp
  · intro _
    exact LindelofHypothesis.lindelof_of_riemannHypothesis mathlib_riemannHypothesis
