-- Prove2me | Definitions.hex_c0.hex_78.Def_BogomolovMiyaokaYau_Arithmetic_SmoothCurve_mass
-- name    : BogomolovMiyaokaYau_Arithmetic_SmoothCurve_mass
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:47:41.692155+00:00
-- url     : https://prove2.me/theorems/c0781a5f-e1aa-59d2-85c2-7336a1ecdbfc
-- title:
--   Mass of a pair of functions on a curve
-- statement:
--   A lower integral over $\mathbb{C}$ summing, over points of the curve lying over an embedding, powers of the absolute value of a second function's value.
-- source:
--   alpo.ge/statements_only, BogomolovMiyaokaYau.lean:83

import Mathlib
import Definitions.hex_48.hex_e5.Def_BogomolovMiyaokaYau_Arithmetic_SmoothCurve_HasValue
import Definitions.hex_48.hex_2c.Def_BogomolovMiyaokaYau_Arithmetic_SmoothCurve_field

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace BogomolovMiyaokaYau
noncomputable section
namespace Arithmetic.SmoothCurve
open CategoryTheory AlgebraicGeometry Module NumberField MeasureTheory PiTensorProduct KaehlerDifferential
open scoped LaurentSeries TensorProduct ENNReal
variable {F : Type} [Field F] (C : SmoothCurve F)

def mass (σ : F →+* ℂ) (m : ℕ) (s t : C.field) : ℝ≥0∞ := ∫⁻ T : ℂ, ∑' q : {q : (Spec (.of ℂ) ⟶ C.X) × ℂ //
  q.1 ≫ C.hom = Spec.map (CommRingCat.ofHom σ) ∧ HasValue q.1 t T ∧ HasValue q.1 s q.2}, ‖q.1.2‖ₑ ^ (2 / m : ℝ)


