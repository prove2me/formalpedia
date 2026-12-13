-- Prove2me | solution 2 for QEC.Coding.HypergraphProduct.swapWord_inr_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:22:09.793622+00:00
-- url     : https://prove2.me/submissions/619588f4-dd72-459b-8c6f-c4222908d0ce

import Mathlib
import Definitions.hex_20.hex_43.Def_QEC_Coding_HypergraphProduct_Distance_Embedding
import Definitions.hex_10.hex_1d.Def_QEC_Coding_HypergraphProduct_Distance_Duality
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.HypergraphProduct
universe u v
theorem solution {F A B : Type*} (x : Word F (Sum A B)) (a : A) :
    swapWord x (Sum.inr a) = x (Sum.inl a) := by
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
  | (try unfold swapWord; try unfold Sum.inr; try unfold Sum.inl; first | rfl | simp_all | ring | omega | grind | aesop)
