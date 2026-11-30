-- Prove2me | solution 1 for GlobalTheory.TauPeriod.le_norm_ex_sub_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T12:17:57.814973+00:00
-- url     : https://prove2.me/submissions/34a5330b-1664-460f-89df-16a579da84b4

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_86.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SummableExpNegL1Norm
import Definitions.hex_46.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodCharacterBoundedAwayOne
import Theorems.hex_4f.hex_e5.Thm_GlobalTheory_TauPeriod_norm_ex


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TauPeriod Complex
open scoped Real ContDiff
noncomputable section
open GlobalTheory GlobalTheory.TauPeriod
namespace GlobalTheory.TauPeriod
theorem _root_.solution {g : ℕ} (n : Fin g → ℤ) (z : Fin g → ℂ) {ε : ℝ} (hε : 0 < ε)
    (h : ε ≤ |∑ i, (n i : ℝ) * (z i).im|) :
    1 - Real.exp (-(2 * π * ε)) ≤ ‖ex n z - 1‖ := by
  have h1 : |‖ex n z‖ - ‖(1 : ℂ)‖| ≤ ‖ex n z - 1‖ := abs_norm_sub_norm_le _ _
  rw [norm_ex, norm_one] at h1
  refine le_trans ?_ h1
  set s := ∑ i, (n i : ℝ) * (z i).im
  have hpi := Real.pi_pos
  rcases le_abs'.1 h with hs | hs
  · have e0 : 2 * π * ε ≤ -(2 * π) * s := by nlinarith
    have e1 : 2 * π * ε + 1 ≤ Real.exp (-(2 * π) * s) := by
      have := Real.add_one_le_exp (-(2 * π) * s)
      linarith
    have e2 : 1 - Real.exp (-(2 * π * ε)) ≤ 2 * π * ε := by
      have := Real.add_one_le_exp (-(2 * π * ε)); linarith
    have e3 : 0 ≤ 2 * π * ε := by positivity
    rw [abs_of_nonneg (by linarith)]
    linarith
  · have e0 : -(2 * π) * s ≤ -(2 * π * ε) := by nlinarith
    have e1 : Real.exp (-(2 * π) * s) ≤ Real.exp (-(2 * π * ε)) := Real.exp_le_exp.2 e0
    rw [abs_sub_comm]
    calc 1 - Real.exp (-(2 * π * ε)) ≤ 1 - Real.exp (-(2 * π) * s) := by linarith
      _ ≤ |1 - Real.exp (-(2 * π) * s)| := le_abs_self _
end GlobalTheory.TauPeriod
