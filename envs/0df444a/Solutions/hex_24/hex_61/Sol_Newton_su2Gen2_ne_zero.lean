-- Prove2me | solution 1 for Newton.su2Gen2_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-25T02:14:39.576973+00:00
-- url     : https://prove2.me/submissions/1a81abf3-9311-46e7-a78e-4f9792cb0050

import Definitions.hex_5b.hex_3c.Def_Newton_Gauge_LieAlgebra
import Definitions.hex_27.hex_1d.Def_Newton_Gauge_GellMannMatrices
import Theorems.hex_13.hex_43.Thm_Newton_su2_bracket_12
import Theorems.hex_79.hex_61.Thm_Newton_su2Gen3_ne_zero
import Theorems.hex_5d.hex_f1.Thm_Newton_SuNAlgebra_lie_matrix
attribute [local simp] Newton.SuNAlgebra.lie_matrix



set_option autoImplicit false
open Matrix
open Newton
namespace Newton
theorem _root_.solution : su2Gen2 ≠ 0 := by
  intro h
  have := su2_bracket_12
  rw [h] at this
  simp only [lie_zero] at this
  exact su2Gen3_ne_zero this.symm
end Newton
