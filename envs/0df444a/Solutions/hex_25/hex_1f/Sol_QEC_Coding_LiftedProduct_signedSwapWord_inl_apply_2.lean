-- Prove2me | solution 2 for QEC.Coding.LiftedProduct.signedSwapWord_inl_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:22:10.70114+00:00
-- url     : https://prove2.me/submissions/f81fc7ea-f537-4330-8742-03e993e7a4d9

import Mathlib
import Definitions.hex_ad.hex_90.Def_QEC_Coding_ExpanderCodes_LiftedProduct
import Definitions.hex_78.hex_a2.Def_QEC_Coding_ChainComplex_Duality
import Definitions.hex_39.hex_85.Def_QEC_Coding_ExpanderCodes_LiftedProductDuality
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.LiftedProduct
universe u v
theorem solution {F A B : Type*} [Neg F]
    (z : Word F (Sum A B)) (b : B) :
    signedSwapWord z (Sum.inl b) = z (Sum.inr b) := by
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
  | (try unfold signedSwapWord; try unfold Sum.inl; try unfold Sum.inr; first | rfl | simp_all | ring | omega | grind | aesop)
