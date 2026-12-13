-- Prove2me | solution 2 for QEC.Coding.HypergraphProduct.swapWord_inl_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:22:09.840856+00:00
-- url     : https://prove2.me/submissions/ad7ad4fc-7db6-438f-a5ad-5f41b3f4df70

import Mathlib
import Definitions.hex_20.hex_43.Def_QEC_Coding_HypergraphProduct_Distance_Embedding
import Definitions.hex_10.hex_1d.Def_QEC_Coding_HypergraphProduct_Distance_Duality
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.HypergraphProduct
universe u v
theorem solution {F A B : Type*} (x : Word F (Sum A B)) (b : B) :
    swapWord x (Sum.inl b) = x (Sum.inr b) := by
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
  | (try unfold swapWord; try unfold Sum.inl; try unfold Sum.inr; first | rfl | simp_all | ring | omega | grind | aesop)
