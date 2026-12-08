-- Prove2me | Definitions.hex_19.hex_ee.Def_BogomolovMiyaokaYau_Arithmetic_Parshin_SchemeSetting_detDegree
-- name    : BogomolovMiyaokaYau_Arithmetic_Parshin_SchemeSetting_detDegree
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:57:11.164055+00:00
-- url     : https://prove2.me/theorems/19ee47bc-7d85-52ed-b73e-666fd87f9d4d
-- title:
--   Determinant degree of a frame
-- statement:
--   The log of the wedge index of sections minus the sum, over complex embeddings, of logs of the wedge norms.
-- source:
--   alpo.ge/statements_only, BogomolovMiyaokaYau.lean:185

import Mathlib
import Definitions.hex_39.hex_91.Def_BogomolovMiyaokaYau_Arithmetic_Parshin_SchemeSetting_GlobalSections
import Definitions.hex_c4.hex_20.Def_BogomolovMiyaokaYau_Arithmetic_Parshin_SchemeSetting_wedgeIndex
import Definitions.hex_68.hex_28.Def_BogomolovMiyaokaYau_Arithmetic_Parshin_SchemeSetting_wedgeNorm

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace BogomolovMiyaokaYau
noncomputable section
namespace Arithmetic.Parshin.SchemeSetting
open CategoryTheory AlgebraicGeometry Module NumberField KaehlerDifferential MeasureTheory SmoothCurve
open scoped ENNReal NNReal TensorProduct

def detDegree {E : Type} [Field E] [NumberField E] (C : SmoothCurve E) {𝒳 : Scheme.{0}} {f : 𝒳 ⟶ Spec (.of (𝓞 E))}
    {i : C.X ⟶ 𝒳} {m n : ℕ} (a : ℝ≥0) (ξ : Fin n → GlobalSections C f i m) (s : Fin n → C.field) (t : C.field) : ℝ :=
  Real.log (wedgeIndex (𝓞 E) ξ) - ∑ σ : E →+* ℂ, Real.log (wedgeNorm C a σ m s t).toReal


