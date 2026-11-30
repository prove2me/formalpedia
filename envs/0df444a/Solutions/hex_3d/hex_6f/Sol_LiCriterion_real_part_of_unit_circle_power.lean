-- Prove2me | solution 1 for LiCriterion.real_part_of_unit_circle_power
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:05:20.913084+00:00
-- url     : https://prove2.me/submissions/4e2fdc68-0e80-4392-b9af-83b5f85eb29e

import Definitions.hex_57.hex_a2.Def_Lc_LiCriterion_Basic
import Definitions.hex_6a.hex_29.Def_Lc_LiCriterion_ReverseDirection
import Definitions.hex_9e.hex_a2.Def_Lc_LiCriterion_GenusOnePairedSumFormula

set_option autoImplicit false
open Complex Real Set Function Filter
open scoped Topology
set_option linter.style.longFile 2300
open LiCriterion
namespace LiCriterion
theorem _root_.solution (θ : ℝ) (n : ℕ) :
    (Complex.exp (θ * Complex.I) ^ n).re = Real.cos (n * θ) := by
  rw [← Complex.exp_nat_mul]
  -- Simplify: n * (θ * I) = (n * θ) * I
  have h_exp : Complex.exp (↑n * (θ * Complex.I)) = Complex.exp ((n * θ) * Complex.I) := by
    congr 1; ring
  rw [h_exp]
  -- Cast ↑n * ↑θ to ↑(n * θ)
  have h_cast : (↑n : ℂ) * (↑θ : ℂ) = ↑(n * θ : ℝ) := by norm_cast
  rw [h_cast]
  -- Use exp_ofReal_mul_I_re: (exp (x * I)).re = Real.cos x
  exact Complex.exp_ofReal_mul_I_re (n * θ)
end LiCriterion
