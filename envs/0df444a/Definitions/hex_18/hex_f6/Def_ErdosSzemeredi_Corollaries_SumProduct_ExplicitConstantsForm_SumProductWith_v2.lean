-- Prove2me | Definitions.hex_18.hex_f6.Def_ErdosSzemeredi_Corollaries_SumProduct_ExplicitConstantsForm_SumProductWith_v2
-- name    : ErdosSzemeredi_Corollaries_SumProduct_ExplicitConstantsForm_SumProductWith_v2
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:37:21.875387+00:00
-- url     : https://prove2.me/theorems/18f64373-def0-5052-a6f2-d9bb8ebd5606
-- title:
--   Sum-product with explicit threshold
-- statement:
--   A predicate with a threshold function $N_0$. It says that for finite sets of nonzero elements in a number field of bounded degree, either the sumset or the product set is larger than $N^{-1/(n+1)}$ times the product of the set sizes.
-- source:
--   alpo.ge/statements_only, ErdosSzemeredi.lean:43

import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace ErdosSzemeredi
noncomputable section
namespace Corollaries.SumProduct.ExplicitConstantsForm
open Finset Module
open scoped Pointwise Classical

def SumProductWith (N₀ : ℕ → ℕ → ℕ) : Prop := ∀ (d n : ℕ) (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ d →
  ∀ (A B C : Finset F) (N : ℕ), A.Nonempty → B.Nonempty → C.Nonempty → (0 : F) ∉ A → (0 : F) ∉ C →
    #A ≤ N → #B ≤ N → #C ≤ N → N₀ d n ≤ N →
    (#A * #B : ℝ) * (N : ℝ) ^ (-(1 / (n + 1) : ℝ)) < #(A + B) ∨ (#A * #C : ℝ) * (N : ℝ) ^ (-(1 / (n + 1) : ℝ)) < #(A * C)


