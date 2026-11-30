-- Prove2me | solution 1 for UpperTheory.Reformulated.B.Yra2.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T02:33:17.810491+00:00
-- url     : https://prove2.me/submissions/8f696c26-e650-4519-84af-836cdd35992c

import Mathlib
import Definitions.hex_07.hex_f0.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsTailBis

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

namespace UpperTheory.Reformulated.B.Yra2
theorem _root_.solution :
    ∀ (j : ℤ),
      ∫ (x : ℝ) in (0 : ℝ)..(1 : ℝ), Complex.exp ((2 : ℂ) * (↑Real.pi : ℂ) * Complex.I * (↑j : ℂ) * (↑x : ℂ)) =
        if j = (0 : ℤ) then (1 : ℂ) else (0 : ℂ) := by
  intro j
  split_ifs with hj
  · subst hj
    simp
  · have hc : (2 : ℂ) * (↑Real.pi : ℂ) * Complex.I * (↑j : ℂ) ≠ 0 := by
      have : (j : ℂ) ≠ 0 := by exact_mod_cast hj
      have hpi : (↑Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      simp [hpi, this, Complex.I_ne_zero]
    rw [integral_exp_mul_complex hc]
    have h1 : Complex.exp ((2 : ℂ) * (↑Real.pi : ℂ) * Complex.I * (↑j : ℂ) * ((1:ℝ) : ℂ)) = 1 := by
      rw [Complex.exp_eq_one_iff]
      exact ⟨j, by push_cast; ring⟩
    rw [h1]
    simp
end UpperTheory.Reformulated.B.Yra2
