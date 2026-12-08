-- Prove2me | Definitions.hex_dc.hex_1a.Def_HeightConjecture_Arithmetic_AbelianHeights_Dual_StableNeronHeightWith
-- name    : HeightConjecture_Arithmetic_AbelianHeights_Dual_StableNeronHeightWith
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:56:35.573971+00:00
-- url     : https://prove2.me/theorems/dc1ac7ef-4b84-5ce3-941a-e09cde408983
-- title:
--   Stable Neron height bound
-- statement:
--   A predicate on a bound function $C$. Over every finite extension and compatible abelian variety, every smooth model that is Neron or proper has the form's multipliers of degree below the given height.
-- source:
--   alpo.ge/statements_only, HeightConjecture.lean:225

import Mathlib
import Definitions.hex_ce.hex_b0.Def_Common_Arithmetic_AbelianHeights_IsCompositum
import Definitions.hex_26.hex_b4.Def_HeightConjecture_Arithmetic_AbelianHeights_Dual_ForAllVarieties
import Definitions.hex_61.hex_34.Def_HeightConjecture_Arithmetic_AbelianHeights_Neron_SmoothModel_IsNeron
import Definitions.hex_77.hex_4b.Def_HeightConjecture_Arithmetic_AbelianHeights_Neron_SmoothModel_multipliers

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace HeightConjecture
noncomputable section
namespace Arithmetic.AbelianHeights.Dual
open AlgebraicGeometry NumberField IsDedekindDomain Module Neron

def StableNeronHeightWith (C : ℕ → ℕ → ℕ → ℕ) : Prop := ForAllVarieties C fun K _ _ A m H =>
  ∃ (L₁ : Type) (_ : Field L₁) (_ : NumberField L₁) (a : K →+* L₁), ∀ (L' : Type) [Field L'] [NumberField L']
    (b : L₁ →+* L') (A' : AbelianVariety L') [Algebra A.functionField A'.functionField],
    Common.Arithmetic.AbelianHeights.IsCompositum (b.comp a) (algebraMap K _) (algebraMap L' _) (algebraMap A.functionField A'.functionField) →
      ∀ 𝒩 : SmoothModel A' (𝓞 L'), 𝒩.IsNeron ∨ IsProper 𝒩.hom →
        DegreeBelow m (𝒩.multipliers (m.formIn L' A'.functionField)) H


