-- Prove2me | solution 1 for OAI.SharpPlanar.disk_z_bound_e
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-05T20:38:19.229532+00:00
-- url     : https://prove2.me/submissions/dca79689-78d8-41ae-a1e3-0e15d94ba4b6

import Mathlib
import Definitions.hex_3c.hex_1c.Def_OAIQ098E018
import Theorems.hex_16.hex_3e.Thm_OAI_SharpPlanar_disk_denominator_lower_e
import Theorems.hex_9a.hex_4f.Thm_OAI_SharpPlanar_h_pos_e

section
-- module Solutions.OAIQ098_PP.PlanarPacking_Cardinal
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Gaussian cardinal functions for planar packing

The cardinal family and Fourier kernel follow the construction in
*A sharp Fourier certificate for planar circle packing* (OpenAI, 2026).
-/

open scoped BigOperators ComplexConjugate ENNReal
open MeasureTheory

namespace SharpPlanar

theorem B_pos : 0 < B := by norm_num [B]

end SharpPlanar

namespace SharpPlanar
open Complex

lemma disk_z_bound_e_oai {j : ℕ} (hj : j < 6) {t : ℂ}
    (ht : ‖t-(diskCenter j:ℂ)‖ ≤ 1/6) : ‖complexZ t‖ < 31/5 := by
  have hd := disk_denominator_lower_e hj ht
  have hm := norm_sub_le (-(B:ℂ)/(t+Complex.I*(h:ℂ))) (Complex.I*(h:ℂ))
  simp only [norm_div,norm_neg,Complex.norm_real,Real.norm_eq_abs,norm_mul,
    Complex.norm_I,one_mul,abs_of_pos B_pos,abs_of_pos h_pos_e] at hm
  have hb : B/‖t+Complex.I*(h:ℂ)‖ ≤ (40:ℝ)/7 := by
    apply (div_le_iff₀ (by linarith : 0 < ‖t+Complex.I*(h:ℂ)‖)).mpr
    norm_num [B]
    linarith
  change ‖-(B:ℂ)/(t+Complex.I*(h:ℂ))-Complex.I*(h:ℂ)‖ < _
  norm_num [h] at hm hb ⊢
  linarith

end SharpPlanar

end OAI
end

theorem solution : type_of% @OAI.SharpPlanar.disk_z_bound_e_oai := @OAI.SharpPlanar.disk_z_bound_e_oai
