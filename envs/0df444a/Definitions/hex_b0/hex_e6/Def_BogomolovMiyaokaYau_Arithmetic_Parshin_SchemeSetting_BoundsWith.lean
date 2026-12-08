-- Prove2me | Definitions.hex_b0.hex_e6.Def_BogomolovMiyaokaYau_Arithmetic_Parshin_SchemeSetting_BoundsWith
-- name    : BogomolovMiyaokaYau_Arithmetic_Parshin_SchemeSetting_BoundsWith
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:59:32.89669+00:00
-- url     : https://prove2.me/theorems/b0e6a3c8-ac32-58b7-8496-70e23aad234c
-- title:
--   Bounds for stable models
-- statement:
--   For curves of genus $g$ over number fields of degree at most $d$ with stable models, bounds a degree difference $\kappa$ in terms of the genus, discriminant, and node data, with only finitely many primes having nodes.
-- source:
--   alpo.ge/statements_only, BogomolovMiyaokaYau.lean:280

import Mathlib
import Definitions.hex_9d.hex_83.Def_BogomolovMiyaokaYau_Arithmetic_Parshin_SchemeSetting_ForCurves
import Definitions.hex_ef.hex_b4.Def_BogomolovMiyaokaYau_Arithmetic_Parshin_SchemeSetting_IsFrame
import Definitions.hex_61.hex_3a.Def_BogomolovMiyaokaYau_Arithmetic_Parshin_SchemeSetting_IsStable
import Definitions.hex_19.hex_ee.Def_BogomolovMiyaokaYau_Arithmetic_Parshin_SchemeSetting_detDegree
import Definitions.hex_53.hex_37.Def_BogomolovMiyaokaYau_Arithmetic_Parshin_SchemeSetting_nodeSum
import Definitions.hex_f9.hex_14.Def_BogomolovMiyaokaYau_Arithmetic_Parshin_SchemeSetting_tau

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace BogomolovMiyaokaYau
noncomputable section
namespace Arithmetic.Parshin.SchemeSetting
open CategoryTheory AlgebraicGeometry Module NumberField IsDedekindDomain SmoothCurve IsLocalRing

def BoundsWith (g d : ℕ) (ε A : ℝ) : Prop := ForCurves fun {F E} _ _ _ _ _ C C' _ f i => finrank ℚ F ≤ d → C.genus = g →
  IsStable C' f i → ∀ (n₁ n₂ : ℕ) (ξ₁ : Fin n₁ → GlobalSections C' f i 1) (ξ₂ : Fin n₂ → GlobalSections C' f i 2) s₁ s₂ t₁ t₂ (κ δ Δ : ℝ)
  (N : HeightOneSpectrum (𝓞 F) → ℝ), IsFrame C' f i 1 ξ₁ s₁ t₁ → IsFrame C' f i 2 ξ₂ s₂ t₂ →
  κ = detDegree C' 2 ξ₂ s₂ t₂ / finrank F E - detDegree C' 2 ξ₁ s₁ t₁ / finrank F E → δ = nodeSum f / finrank F E →
  Δ = Real.log |(discr F : ℝ)| → (∀ l, N l = Real.log (Ideal.absNorm l.asIdeal)) → {l | nu C l ≠ 0}.Finite ∧
    κ ≤ (2 * g - 2 + ε) * Δ + (1 + ε) * ∑ᶠ l, (min ((2 * g - 2 : ℕ) : ℕ∞) (3 * nu C l)).toNat * N l + A ∧
    δ ≤ (4 * g + 2 + ε) * (Δ + ∑ᶠ (l) (_ : nu C l ≠ 0), N l) + A ∧
    κ ≤ (2 * g - 2 + ε) * Δ + ∑ᶠ (l) (_ : nu C l ≠ 0), (tau C l + ε) * N l + A ∧
    δ ≤ (4 * g + 2 + ε) * Δ + ∑ᶠ (l) (_ : nu C l ≠ 0), ((2 * g + 1) / (g - 1) * tau C l + ε) * N l + A


