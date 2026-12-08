-- Prove2me | solution 1 for GlobalTheory.ResLine.exists_shell_of_le_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-08T05:42:15.7853+00:00
-- url     : https://prove2.me/submissions/838aeeac-692e-41e7-a778-fcf713f50489

import Mathlib
import Definitions.hex_a9.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LocallyCompactSpaceAxis
import Definitions.hex_11.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulLintegralRpowLeOfShellBound
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology GlobalTheory.ResLine
open scoped ENNReal
open GlobalTheory GlobalTheory.ResLine
namespace GlobalTheory.ResLine
theorem _root_.solution {t : ℝ} (h0 : 0 < t) (h1 : t ≤ 1) :
    ∃ j : ℕ, Real.exp (-(j + 1 : ℝ)) < t ∧ t ≤ Real.exp (-(j : ℝ)) := by
  have hl : 0 ≤ -Real.log t := by
    have := Real.log_nonpos h0.le h1
    linarith
  refine ⟨⌊-Real.log t⌋₊, ?_, ?_⟩
  · have := Nat.lt_floor_add_one (-Real.log t)
    rw [← Real.lt_log_iff_exp_lt h0]
    linarith
  · have := Nat.floor_le hl
    rw [← Real.log_le_iff_le_exp h0]
    linarith
end GlobalTheory.ResLine
