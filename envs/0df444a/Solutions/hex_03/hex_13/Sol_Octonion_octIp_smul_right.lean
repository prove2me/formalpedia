-- Prove2me | solution 1 for Octonion.octIp_smul_right
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T04:40:21.210124+00:00
-- url     : https://prove2.me/submissions/23ccc7db-277b-478b-8405-d88ee5081cdd

import Definitions.hex_60.hex_6f.Def_CompositionAlgebras_OctonionTrace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Definitions.hex_bc.hex_59.Def_CompositionAlgebras_OctonionModule
import Theorems.hex_9a.hex_22.Thm_Octonion_octIp_comm
import Theorems.hex_bd.hex_42.Thm_Octonion_octIp_smul_left
import Theorems.hex_15.hex_76.Thm_Octonion_add_coords
import Theorems.hex_81.hex_6e.Thm_Octonion_neg_coords
import Theorems.hex_03.hex_38.Thm_Octonion_re_conj
import Theorems.hex_cf.hex_56.Thm_Octonion_smul_coords
import Theorems.hex_90.hex_c4.Thm_Octonion_zero_coords
attribute [local simp] Octonion.add_coords
attribute [local simp] Octonion.neg_coords
attribute [local simp] Octonion.re_conj
attribute [local simp] Octonion.smul_coords
attribute [local simp] Octonion.zero_coords


attribute [local simp] Octonion.octIp_smul_left

set_option autoImplicit true
set_option linter.style.longLine false
noncomputable section
open Octonion
namespace Octonion
theorem _root_.solution (r : ℝ) (x y : Octonion) :
    octIp x (r • y) = r * octIp x y := by
  rw [octIp_comm, octIp_smul_left, octIp_comm y x]
end Octonion
