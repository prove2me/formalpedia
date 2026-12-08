-- Prove2me | Definitions.hex_a4.hex_2e.Def_BogomolovMiyaokaYau_Arithmetic_Parshin_SchemeSetting_IsGenerator
-- name    : BogomolovMiyaokaYau_Arithmetic_Parshin_SchemeSetting_IsGenerator
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:52:56.585254+00:00
-- url     : https://prove2.me/theorems/a42e8da3-969c-5e8d-84d2-bebe229de9df
-- title:
--   Generator of differentials on a chart
-- statement:
--   Holds when a differential $\vartheta$ on the curve is obtained from a chart derivation, so that the differential of each restricted section is the restricted derivative times $\vartheta$.
-- source:
--   alpo.ge/statements_only, BogomolovMiyaokaYau.lean:154

import Mathlib
import Definitions.hex_16.hex_b8.Def_BogomolovMiyaokaYau_Arithmetic_Parshin_SchemeSetting_IsChart
import Definitions.hex_5c.hex_1f.Def_BogomolovMiyaokaYau_Arithmetic_Parshin_SchemeSetting_restrict
import Definitions.hex_f1.hex_93.Def_BogomolovMiyaokaYau_Arithmetic_SmoothCurve_pluriforms

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace BogomolovMiyaokaYau
noncomputable section
namespace Arithmetic.Parshin.SchemeSetting
open CategoryTheory AlgebraicGeometry Module NumberField KaehlerDifferential MeasureTheory SmoothCurve
open scoped ENNReal NNReal TensorProduct
section
variable {E : Type} [Field E] (C : SmoothCurve E)

def IsGenerator {𝒳 T : Scheme.{0}} (f : 𝒳 ⟶ T) (i : C.X ⟶ 𝒳) (U : 𝒳.Opens) (h : genericPoint C.X ∈ i ⁻¹ᵁ U)
    (ϑ : Ω[C.field⁄E]) : Prop :=
  ∃ δ, IsChart f U δ ∧ ∀ a, D E C.field (restrict C i U h a) = restrict C i U h (δ a) • ϑ


