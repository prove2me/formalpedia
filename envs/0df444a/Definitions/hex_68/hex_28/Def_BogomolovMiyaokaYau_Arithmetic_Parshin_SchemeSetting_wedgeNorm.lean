-- Prove2me | Definitions.hex_68.hex_28.Def_BogomolovMiyaokaYau_Arithmetic_Parshin_SchemeSetting_wedgeNorm
-- name    : BogomolovMiyaokaYau_Arithmetic_Parshin_SchemeSetting_wedgeNorm
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:52:10.113231+00:00
-- url     : https://prove2.me/theorems/68286074-34b7-5b24-bc71-3ea29755e945
-- title:
--   Wedge norm
-- statement:
--   An infimum over complex matrices of determinant one of products of weighted integrals, raised to a power.
-- source:
--   alpo.ge/statements_only, BogomolovMiyaokaYau.lean:166

import Mathlib
import Definitions.hex_02.hex_73.Def_BogomolovMiyaokaYau_Arithmetic_Parshin_SchemeSetting_integral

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

def wedgeNorm (a : ℝ≥0) (σ : E →+* ℂ) (m : ℕ) {n : ℕ} (s : Fin n → C.field) (t : C.field) : ℝ≥0∞ :=
  ⨅ (γ : Matrix (Fin n) (Fin n) ℂ) (_ : γ.det = 1), ∏ k, integral C a σ m s t (γ k) ^ (m / 2 : ℝ)


