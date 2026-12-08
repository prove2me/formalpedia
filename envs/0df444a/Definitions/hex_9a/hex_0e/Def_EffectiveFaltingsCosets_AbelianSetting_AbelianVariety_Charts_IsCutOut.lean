-- Prove2me | Definitions.hex_9a.hex_0e.Def_EffectiveFaltingsCosets_AbelianSetting_AbelianVariety_Charts_IsCutOut
-- name    : EffectiveFaltingsCosets_AbelianSetting_AbelianVariety_Charts_IsCutOut
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:51:13.779495+00:00
-- url     : https://prove2.me/theorems/9a0e9de5-1fb3-50f4-a6f2-d1302cd8fd68
-- title:
--   Cut out by equations in a chart
-- statement:
--   A predicate saying a set of points on an abelian variety is cut out in a chart by homogeneous polynomials of total degree at most $e$.
-- source:
--   alpo.ge/statements_only, EffectiveFaltingsCosets.lean:392

import Mathlib
import Definitions.hex_26.hex_d8.Def_Common_Corollaries_LogCotangent_Homogeneous
import Definitions.hex_27.hex_14.Def_EffectiveFaltingsCosets_AbelianSetting_AbelianVariety_Charts_Coordinates

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace EffectiveFaltingsCosets
namespace AbelianSetting
open CategoryTheory AlgebraicGeometry MonObj NumberField Height Module MvPolynomial

def AbelianVariety.Charts.IsCutOut {F : Common.AbelianSetting.Ground} {A : AbelianVariety F} {r : ℕ} (c : A.Charts (r + 1)) (e : ℕ)
    (S : Set (A.Point (algebraMap F Common.AbelianSetting.Algebraic))) : Prop :=
  ∃ (κ : Type) (τ : κ → MvPolynomial (Fin (r + 1)) Common.AbelianSetting.Algebraic), Common.Corollaries.LogCotangent.Homogeneous τ ∧ (∀ i, (τ i).totalDegree ≤ e) ∧
    ∀ y : Fin (r + 1) → Common.AbelianSetting.Algebraic, y ≠ 0 → ((∀ i, eval y (τ i) = 0) ↔ ∃ b ∈ S, c.Coordinates b y)


