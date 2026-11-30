-- Prove2me | solution 1 for Nikodym.LowerBound.algebraInterface
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T04:33:21.117288+00:00
-- url     : https://prove2.me/submissions/b50530f4-2d5e-4ff6-820f-8bcc47a4dfaf

import Definitions.hex_0f.hex_ee.Def_Nikodym_LowerBound_Hilbert_DegreeUpper
import Definitions.hex_7a.hex_93.Def_Nikodym_LowerBound_Algebra_Degree
import Definitions.hex_f2.hex_5f.Def_Nikodym_LowerBound_Algebra_ProperCut
import Definitions.hex_b4.hex_18.Def_Nikodym_LowerBound_Algebra_Transfer
import Definitions.hex_60.hex_49.Def_Nikodym_LowerBound_Algebra_Assembly
import Theorems.hex_e7.hex_6c.Thm_Nikodym_LowerBound_hilbert_le_degree_mul_choose_of_infinite
import Theorems.hex_e9.hex_7e.Thm_Nikodym_LowerBound_degreeFacts
import Theorems.hex_b2.hex_9d.Thm_Nikodym_LowerBound_algebraInterface_of_infinite
import Theorems.hex_30.hex_dc.Thm_Nikodym_LowerBound_proper_cut_of_infinite


set_option autoImplicit true
open Nikodym Nikodym.LowerBound
variable {K : Type*} [Field K] {d : ℕ}
variable (K d)
namespace Nikodym.LowerBound
theorem _root_.solution : AlgebraInterface K d :=
  algebraInterface_of_infinite
    (fun I hI t ↦ by
      haveI := hI
      exact hilbert_le_degree_mul_choose_of_infinite I t)
    (fun I hI hk g T hg hT hne ↦ by
      haveI := hI
      exact proper_cut_of_infinite (degreeFacts (RatFunc K) d) I hk g T hg hT hne)
end Nikodym.LowerBound
