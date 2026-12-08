-- Prove2me | Definitions.hex_88.hex_5d.Def_BombieriLangHeights_Arithmetic_HeightTransfer_Site_IsSection
-- name    : BombieriLangHeights_Arithmetic_HeightTransfer_Site_IsSection
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:41:01.719245+00:00
-- url     : https://prove2.me/theorems/885d6044-0417-5ac2-bf98-1c34738ad000
-- title:
--   Section condition at a site
-- statement:
--   Holds when, on every divisorial valuation ring compatible with the coordinates, the element divided by a coordinate power and volume power lies in the ring, with valuation conditions.
-- source:
--   alpo.ge/statements_only, BombieriLangHeights.lean:197

import Mathlib
import Definitions.hex_5b.hex_bc.Def_BombieriLangHeights_Arithmetic_HeightTransfer_Site_volume
import Definitions.hex_e7.hex_0f.Def_Common_Arithmetic_VojtaInequality_SchemeSetting_IsDivisorial

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace BombieriLangHeights
noncomputable section
namespace Arithmetic.HeightTransfer
open MvPolynomial NumberField Module Height IsDedekindDomain
variable {M r : ℕ}

def Site.IsSection (X : Site M) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (m k : ℕ) (f : X.K) : Prop :=
  ∀ (O : ValuationSubring X.K) (b : Fin (M + 1)), Common.Arithmetic.VojtaInequality.SchemeSetting.IsDivisorial ℚ X.n O → X.x b ≠ 0 → (∀ i, X.x i / X.x b ∈ O) →
    ∃ u : Fin X.n → X.K, X.volume u ≠ 0 ∧ f / (X.x b ^ k * X.volume u ^ m) ∈ O ∧
      ((∃ j, O.valuation (aeval (fun i => X.x i / X.x b) (B j)) = 1) → ∀ l, O.valuation (u l) = 1)


