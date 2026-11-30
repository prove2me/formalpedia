-- Prove2me | solution 1 for OAI.SharpPlanar.disk_denominator_lower_e
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-05T20:36:27.919578+00:00
-- url     : https://prove2.me/submissions/c216480d-9b27-4e14-9097-e1708c80be29

import Mathlib
import Definitions.hex_3c.hex_1c.Def_OAIQ098E018
import Theorems.hex_8b.hex_2b.Thm_OAI_SharpPlanar_disk_coordinate_bounds_e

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
open Complex

lemma disk_denominator_lower_e_oai {j : ℕ} (hj : j < 6) {t : ℂ}
    (ht : ‖t-(diskCenter j:ℂ)‖ ≤ 1/6) :
    7/30 ≤ ‖t+Complex.I*(h:ℂ)‖ := by
  have hi := (disk_coordinate_bounds_e hj ht).2.1
  have hn := (le_abs_self (t+Complex.I*(h:ℂ)).im).trans (Complex.abs_im_le_norm _)
  simp only [Complex.add_im,Complex.I_mul_im,Complex.ofReal_re] at hn
  norm_num [h] at hn ⊢
  linarith

end SharpPlanar

end OAI
end

theorem solution : type_of% @OAI.SharpPlanar.disk_denominator_lower_e_oai := @OAI.SharpPlanar.disk_denominator_lower_e_oai
