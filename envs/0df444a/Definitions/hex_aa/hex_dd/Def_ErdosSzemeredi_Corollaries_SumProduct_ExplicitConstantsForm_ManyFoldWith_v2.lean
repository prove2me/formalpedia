-- Prove2me | Definitions.hex_aa.hex_dd.Def_ErdosSzemeredi_Corollaries_SumProduct_ExplicitConstantsForm_ManyFoldWith_v2
-- name    : ErdosSzemeredi_Corollaries_SumProduct_ExplicitConstantsForm_ManyFoldWith_v2
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:39:34.204874+00:00
-- url     : https://prove2.me/theorems/aadd0cc8-bab3-5e3c-869b-0d3cf0b663fe
-- title:
--   Many-fold sum-product with explicit constant
-- statement:
--   A predicate with a constant function $c$. It says that $|A|^{h-1/(n+1)}$ is at most $c$ times the larger of the $h$-fold sumset size and product set size.
-- source:
--   alpo.ge/statements_only, ErdosSzemeredi.lean:48

import Mathlib
import Definitions.hex_3e.hex_33.Def_ErdosSzemeredi_Corollaries_SumProduct_prods_v2
import Definitions.hex_9b.hex_54.Def_ErdosSzemeredi_Corollaries_SumProduct_sums_v2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace ErdosSzemeredi
noncomputable section
namespace Corollaries.SumProduct.ExplicitConstantsForm
open Finset Module
open scoped Pointwise Classical

def ManyFoldWith (c : ℕ → ℕ → ℕ → ℕ) : Prop := ∀ h d n : ℕ, 2 ≤ h → ∀ (F : Type) [Field F] [NumberField F],
  finrank ℚ F ≤ d → ∀ A : Finset F, A.Nonempty →
    (#A : ℝ) ^ ((h : ℝ) - 1 / (n + 1)) ≤ c h d n * max (#(sums h A) : ℝ) (#(prods h A) : ℝ)


