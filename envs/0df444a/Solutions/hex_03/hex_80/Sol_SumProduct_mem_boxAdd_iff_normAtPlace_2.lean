-- Prove2me | solution 2 for SumProduct.mem_boxAdd_iff_normAtPlace
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:23:30.553536+00:00
-- url     : https://prove2.me/submissions/691873e5-79e6-4cde-864b-b48ab587e561

import Mathlib
import Definitions.hex_d6.hex_bd.Def_SumProduct_Boxes
set_option autoImplicit true
open scoped NumberField
open Pointwise
open SumProduct
open NumberField NumberField.mixedEmbedding NumberField.InfinitePlace
theorem solution {K : Type*} [Field K] [NumberField K] {X : ℝ} {α : 𝓞 K} :
    α ∈ boxAdd K X ↔ ∀ w : InfinitePlace K, normAtPlace w (mixedEmbedding K (α : K)) ≤ X := by 
  first | exact Iff.rfl | rfl | simp
