-- Prove2me | Definitions.hex_02.hex_73.Def_BogomolovMiyaokaYau_Arithmetic_Parshin_SchemeSetting_integral
-- name    : BogomolovMiyaokaYau_Arithmetic_Parshin_SchemeSetting_integral
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:50:05.920271+00:00
-- url     : https://prove2.me/theorems/0273c9e5-d2bd-5f7a-a29e-405eaaf1d06b
-- title:
--   Weighted integral of linear combinations
-- statement:
--   A lower integral over $\mathbb{C}$ summing, over points above an embedding, powers of absolute values of linear combinations of the values of functions, with respect to a scaled volume.
-- source:
--   alpo.ge/statements_only, BogomolovMiyaokaYau.lean:162

import Mathlib
import Definitions.hex_c0.hex_78.Def_BogomolovMiyaokaYau_Arithmetic_SmoothCurve_mass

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

def integral (a : ℝ≥0) (σ : E →+* ℂ) (m : ℕ) {n : ℕ} (s : Fin n → C.field) (t : C.field) (c : Fin n → ℂ) : ℝ≥0∞ :=
  ∫⁻ T : ℂ, ∑' q : {q : (Spec (.of ℂ) ⟶ C.X) × (Fin n → ℂ) // q.1 ≫ C.hom = Spec.map (CommRingCat.ofHom σ) ∧
    HasValue q.1 t T ∧ ∀ j, HasValue q.1 (s j) (q.2 j)}, ‖∑ j, c j * q.1.2 j‖ₑ ^ (2 / m : ℝ) ∂(a • volume)


