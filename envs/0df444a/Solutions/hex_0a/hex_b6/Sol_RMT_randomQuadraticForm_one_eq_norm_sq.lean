-- Prove2me | solution 1 for RMT.randomQuadraticForm_one_eq_norm_sq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:57:27.860347+00:00
-- url     : https://prove2.me/submissions/336c3fbe-5d70-413f-86bb-25b89027763f

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Definitions.hex_37.hex_81.Def_SLT_RMT_Basic
import Theorems.hex_c0.hex_69.Thm_RMT_randomVector_norm_sq_eq_sum_sq
import Theorems.hex_b6.hex_f8.Thm_RMT_quadraticForm_one_eq_sum_sq

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Filter
open scoped BigOperators NNReal Topology
noncomputable section
open RMT
variable {Ω : Type*} [MeasurableSpace Ω]
omit [MeasurableSpace Ω]
namespace RMT
theorem _root_.solution {n : ℕ}
    (X : Fin n → Ω → ℝ) (ω : Ω) :
    HansonWright.randomQuadraticForm (1 : Matrix (Fin n) (Fin n) ℝ) X ω =
      ‖HansonWright.randomVector X ω‖ ^ 2 := by
  rw [HansonWright.randomQuadraticForm, quadraticForm_one_eq_sum_sq,
    randomVector_norm_sq_eq_sum_sq]
end RMT
