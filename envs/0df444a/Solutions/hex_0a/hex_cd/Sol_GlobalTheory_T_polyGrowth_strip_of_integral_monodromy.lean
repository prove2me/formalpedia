-- Prove2me | solution 1 for GlobalTheory.T.polyGrowth_strip_of_integral_monodromy
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T13:39:20.811309+00:00
-- url     : https://prove2.me/submissions/5c5b5587-178a-4912-9800-0f41fa1d6797

import Mathlib
import Definitions.hex_b4.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolyGrowthSpreadOfIntegralMonodromy
import Mathlib
import Definitions.hex_fb.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolyGrowthSpreadOfIntegralMonodromyStatement
import Theorems.hex_10.hex_cf.Thm_GlobalTheory_polyGrowth_spread_of_integral_monodromy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (g m : ℕ) (lam : ℂ → Fin m → Fin g → ℂ) (C : ℝ) (k : ℕ) (P Q : Fin m → Fin m → ℤ), (∀ s : ℂ, s.re < 0 → ∀ j, lam (s + 2 * Real.pi * Complex.I) j = ∑ i, P j i • lam s i) → (∀ s : ℂ, s.re < 0 → ∀ j, lam s j = ∑ i, Q j i • lam (s + 2 * Real.pi * Complex.I) i) → (∀ s : ℂ, s.re < 0 → ‖Complex.exp s‖ ≤ 1 / 2 → |s.im| ≤ Real.pi → ‖lam s‖ ≤ C * (1 + ‖s‖) ^ k) → ∀ R : ℝ, ∃ C' : ℝ, ∀ s : ℂ, s.re < 0 → ‖Complex.exp s‖ ≤ 1 / 2 → |s.im| ≤ R → ‖lam s‖ ≤ C' * (1 + ‖s‖) ^ k := by
  first | exact @GlobalTheory.polyGrowth_spread_of_integral_monodromy | exact GlobalTheory.polyGrowth_spread_of_integral_monodromy | (intros; apply GlobalTheory.polyGrowth_spread_of_integral_monodromy <;> assumption)
end _root_.GlobalTheory.T
