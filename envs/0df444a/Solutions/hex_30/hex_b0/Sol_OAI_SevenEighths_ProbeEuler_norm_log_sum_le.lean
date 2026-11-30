-- Prove2me | solution 1 for OAI.SevenEighths.ProbeEuler.norm_log_sum_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T22:52:33.764459+00:00
-- url     : https://prove2.me/submissions/e25ab725-2f6b-4b0d-91ee-26539e503750

import Definitions.hex_d2.hex_34.Def_OAI_NumberTheory_DirichletL_Detector_CorrectionBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Exp
import Definitions.hex_3b.hex_67.Def_OAI_NumberTheory_DirichletL_Detector_NormalProduct
import Theorems.hex_f2.hex_ca.Thm_OAI_SevenEighths_ProbeEuler_norm_log_le_defect
import Theorems.hex_a5.hex_1d.Thm_OAI_SevenEighths_ProbeEuler_log_summable_of_defect

set_option autoImplicit false
open OAI
noncomputable section
open scoped BigOperators
open OAI.SevenEighths OAI.SevenEighths.ProbeEuler
namespace OAI.SevenEighths.ProbeEuler
theorem _root_.solution {ι : Type*} (F : ι → ℂ) (b : ι → ℝ)
    (hb : Summable b) (hF : ∀ i, ‖F i-1‖ ≤ b i) (hhalf : ∀ i, b i ≤ 1/2) :
    ‖∑' i, Complex.log (F i)‖ ≤ (3/2:ℝ) * ∑' i, b i := by
  have hs := log_summable_of_defect F b hb hF hhalf
  calc
    _ ≤ ∑' i, ‖Complex.log (F i)‖ := norm_tsum_le_tsum_norm hs
    _ ≤ ∑' i, (3/2:ℝ)*b i := Summable.tsum_le_tsum
      (fun i => (norm_log_le_defect _ ((hF i).trans (hhalf i))).trans
        (mul_le_mul_of_nonneg_left (hF i) (by norm_num))) hs (hb.mul_left _)
    _ = _ := tsum_mul_left
end OAI.SevenEighths.ProbeEuler
