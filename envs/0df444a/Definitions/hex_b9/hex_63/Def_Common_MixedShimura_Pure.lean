-- Prove2me | Definitions.hex_b9.hex_63.Def_Common_MixedShimura_Pure
-- name    : Common_MixedShimura_Pure
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:50:15.920333+00:00
-- url     : https://prove2.me/theorems/b9634367-e2c9-5461-bfb3-ff5ac6d9f2ba
-- title:
--   Pure part condition
-- statement:
--   A predicate on real vectors $J$ saying $J$ lies in the weight-0 part and satisfies sign and positivity conditions on the weight-1 and weight-2 parts.
-- source:
--   alpo.ge/statements_only, ZilberPinkConjecture.lean:183 (identical copy shared by ZilberPinkConjecture.lean, ZilberPinkHeights.lean)

import Mathlib
import Definitions.hex_58.hex_a2.Def_Common_MixedShimura_Datum
import Definitions.hex_b9.hex_fc.Def_Common_PureShimura_periodPoints

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace Common
namespace MixedShimura
open Matrix Complex PureShimura
variable {n : ℕ}
variable (D : Datum n)

def Pure (J : Fin n → ℝ) : Prop :=
  J ∈ gradedPart D.L D.w ℝ 0 ∧
  (∀ x ∈ gradedPart D.L D.w ℝ 0, (adjointMatrix D.L ℝ J ^ 3) *ᵥ x = -(adjointMatrix D.L ℝ J *ᵥ x) ∧ (x ≠ 0 → x ⬝ᵥ killingMatrix D.L ℝ *ᵥ cast ℝ D.w = 0 →
    x ⬝ᵥ (killingMatrix D.L ℝ * (1 + (2 : ℝ) • adjointMatrix D.L ℝ J ^ 2)) *ᵥ x < 0)) ∧
  (∃ χ : Fin n → ℝ, ∀ v ∈ gradedPart D.L D.w ℝ 1, ((4 : ℝ) • adjointMatrix D.L ℝ J ^ 2) *ᵥ v = -v ∧
    (v ≠ 0 → 0 < χ ⬝ᵥ adjointMatrix D.L ℝ v *ᵥ adjointMatrix D.L ℝ J *ᵥ v)) ∧
  ∀ s ∈ gradedPart D.L D.w ℝ 2, adjointMatrix D.L ℝ J *ᵥ s = 0


