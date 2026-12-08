-- Prove2me | solution 3 for SumProduct.mem_boxAdd_iff_normAtPlace
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:05:05.743606+00:00
-- url     : https://prove2.me/submissions/c0034b0c-bac3-46ee-9260-c7c9f8922509

import Mathlib
import Definitions.hex_d6.hex_bd.Def_SumProduct_Boxes
set_option autoImplicit true
open scoped NumberField
open Pointwise
open SumProduct
open NumberField NumberField.mixedEmbedding NumberField.InfinitePlace
theorem solution {K : Type*} [Field K] [NumberField K] {X : ℝ} {α : 𝓞 K} :
    α ∈ boxAdd K X ↔ ∀ w : InfinitePlace K, normAtPlace w (mixedEmbedding K (α : K)) ≤ X := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
