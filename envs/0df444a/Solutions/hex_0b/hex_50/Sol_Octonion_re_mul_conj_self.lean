-- Prove2me | solution 1 for Octonion.re_mul_conj_self
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:49:50.125935+00:00
-- url     : https://prove2.me/submissions/1a29a366-bf93-460b-9654-120529d09591

import Definitions.hex_4e.hex_78.Def_CompositionAlgebras_Octonions
import Definitions.hex_60.hex_6f.Def_CompositionAlgebras_OctonionTrace
import Theorems.hex_03.hex_38.Thm_Octonion_re_conj
import Theorems.hex_c7.hex_4d.Thm_CompositionAlgebras_Octonion_mul_conj
import Theorems.hex_15.hex_76.Thm_Octonion_add_coords
import Theorems.hex_81.hex_6e.Thm_Octonion_neg_coords
import Theorems.hex_cf.hex_56.Thm_Octonion_smul_coords
import Theorems.hex_90.hex_c4.Thm_Octonion_zero_coords
attribute [local simp] Octonion.add_coords
attribute [local simp] Octonion.neg_coords
attribute [local simp] Octonion.smul_coords
attribute [local simp] Octonion.zero_coords


attribute [local simp] Octonion.re_conj

set_option autoImplicit true
open Octonion
namespace Octonion
theorem _root_.solution (x : Octonion) : re (mul x (conj x)) = norm_sq x := by
  rw [mul_conj]; simp only [re, one, HSMul.hSMul, SMul.smul]; norm_num
end Octonion
