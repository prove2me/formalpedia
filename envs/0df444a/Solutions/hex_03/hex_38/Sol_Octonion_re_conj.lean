-- Prove2me | solution 1 for Octonion.re_conj
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T00:35:39.995159+00:00
-- url     : https://prove2.me/submissions/51b863ca-1b92-45f5-94b9-82736d3a50dc

import Definitions.hex_4e.hex_78.Def_CompositionAlgebras_Octonions
import Definitions.hex_60.hex_6f.Def_CompositionAlgebras_OctonionTrace
import Theorems.hex_15.hex_76.Thm_Octonion_add_coords
import Theorems.hex_81.hex_6e.Thm_Octonion_neg_coords
import Theorems.hex_cf.hex_56.Thm_Octonion_smul_coords
import Theorems.hex_90.hex_c4.Thm_Octonion_zero_coords
attribute [local simp] Octonion.add_coords
attribute [local simp] Octonion.neg_coords
attribute [local simp] Octonion.smul_coords
attribute [local simp] Octonion.zero_coords



set_option autoImplicit true
open Octonion
namespace Octonion
theorem _root_.solution (x : Octonion) : re (conj x) = re x := by
  simp only [re, conj]; norm_num
end Octonion
