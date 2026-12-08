-- Prove2me | Definitions.hex_21.hex_fd.Def_Common_MixedShimura_periodPoints
-- name    : Common_MixedShimura_periodPoints
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:52:37.688478+00:00
-- url     : https://prove2.me/theorems/21fd7164-7922-5290-973e-46d8911c13fe
-- title:
--   Period points of a mixed datum
-- statement:
--   The set of complex vectors obtained from pure points by unipotent adjustments from the weight-1 and weight-2 parts.
-- source:
--   alpo.ge/statements_only, ZilberPinkConjecture.lean:191 (identical copy shared by ZilberPinkConjecture.lean, ZilberPinkHeights.lean)

import Mathlib
import Definitions.hex_b9.hex_63.Def_Common_MixedShimura_Pure

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace Common
namespace MixedShimura
open Matrix Complex PureShimura
variable {n : ℕ}
variable (D : Datum n)

def periodPoints : Set (Fin n → ℂ) :=
  {μ | ∃ J v s, Pure D J ∧ v ∈ gradedPart D.L D.w ℝ 1 ∧ s ∈ gradedPart D.L D.w ℂ 2 ∧
    μ = ((1 + adjointMatrix D.L ℂ s) * (1 + adjointMatrix D.L ℝ v + (2 : ℝ)⁻¹ • adjointMatrix D.L ℝ v ^ 2).map ofReal) *ᵥ
      fun i => -I * J i - D.w i / 2}


