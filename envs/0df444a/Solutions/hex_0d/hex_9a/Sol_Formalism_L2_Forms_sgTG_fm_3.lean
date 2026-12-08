-- Prove2me | solution 3 for Formalism.L2.Forms.sgTG_fm
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:47:18.842888+00:00
-- url     : https://prove2.me/submissions/e222d25d-095c-41cc-9b8f-3036017e4afa

import Definitions.hex_4b.hex_35.Def_Formalism_LocalToGlobal_HermitianForms_TiedTwAll
import Definitions.hex_0a.hex_43.Def_Formalism_LocalToGlobal_HermitianForms_TiedTwPGen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Forms
open Formalism.BasicNotions NumberField IsDedekindDomain Matrix Formalism.UG
open scoped TensorProduct
variable {D : D7}
theorem solution (u : D.what₂.Word) : sgTG (D.fm u) = sgT u := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold sgTG; try unfold D.fm; try unfold sgT; first | rfl | ring | abel | norm_num | simp_all | grind)
