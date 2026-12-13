-- Prove2me | solution 2 for QEC.Coding.LiftedProduct.signedSwapWord_inr_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:22:10.771225+00:00
-- url     : https://prove2.me/submissions/1e8efcac-6b6b-46db-8973-c11d8cf483ec

import Mathlib
import Definitions.hex_ad.hex_90.Def_QEC_Coding_ExpanderCodes_LiftedProduct
import Definitions.hex_78.hex_a2.Def_QEC_Coding_ChainComplex_Duality
import Definitions.hex_39.hex_85.Def_QEC_Coding_ExpanderCodes_LiftedProductDuality
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.LiftedProduct
universe u v
theorem solution {F A B : Type*} [Neg F]
    (z : Word F (Sum A B)) (a : A) :
    signedSwapWord z (Sum.inr a) = -z (Sum.inl a) := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold signedSwapWord; try unfold Sum.inr; try unfold Sum.inl; first | rfl | simp_all | ring | omega | grind | aesop)
