-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.TraceIntegrality.log_card_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T18:23:01.502384+00:00
-- url     : https://prove2.me/submissions/93dcc667-be69-4ec9-af5a-54a4617cb32a

import Definitions.hex_bb.hex_bf.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PMsFrame
import Definitions.hex_7e.hex_82.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PMsCount
import Theorems.hex_1e.hex_12.Thm_Reformulated_AutPerF_Acris_log_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality
open Formalism.BasicNotions NumberField Formalism.MainNotions.flipTwoThree
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.GlobalTheoryTheory.TraceIntegrality
theorem _root_.solution {K Rc Q n : ℕ} (hK : K ≤ Rc * Q ^ n) (hQ : 1 ≤ Q) (B : ℝ) (hR : Real.log Rc ≤ B)
    (hB : 0 ≤ B + n * Real.log Q) : Real.log K ≤ B + n * Real.log Q := by
  rcases Nat.eq_zero_or_pos K with h | h
  · rw [h, Nat.cast_zero, Real.log_zero]; exact hB
  have hRc : 0 < Rc := by
    rcases Nat.eq_zero_or_pos Rc with h' | h'
    · rw [h', zero_mul] at hK; omega
    · exact h'
  have hK' : (K : ℝ) ≤ (Rc : ℝ) * (Q : ℝ) ^ n := by exact_mod_cast hK
  have hpos : (0 : ℝ) < K := by exact_mod_cast h
  have hRc' : (0 : ℝ) < Rc := by exact_mod_cast hRc
  have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ
  calc Real.log K ≤ Real.log ((Rc : ℝ) * (Q : ℝ) ^ n) := Real.log_le_log hpos hK'
    _ = Real.log Rc + n * Real.log Q := by
        rw [Real.log_mul hRc'.ne' (pow_pos hQ' n).ne', Real.log_pow]
    _ ≤ B + n * Real.log Q := by linarith
end Formalism.L2.GlobalTheoryTheory.TraceIntegrality
