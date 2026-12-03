-- Prove2me | Definitions.hex_ea.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NonnegAdmissibleIffPositiveDefinite
-- name    : Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NonnegAdmissibleIffPositiveDefinite
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T07:56:51.19951+00:00
-- url     : https://prove2.me/theorems/eab7220d-7049-5564-980c-376cd6cdefdd
-- title:
--   Nonneg Admissible Iff Positive Definite
-- statement:
--   Definitions and structural lemmas for Nonneg Admissible Iff Positive Definite, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/NonnegAdmissibleIffPositiveDefinite.lean

import Mathlib
import Definitions.hex_5a.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProperToroidalModelStructureMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal
namespace GlobalTheory.LocM.FJ
section Directions
variable {L L' : Type} [AddCommGroup L] [AddCommGroup L'] {K : Type} [NormedField K]
def Nonneg (P : Set L) (χ : Module.Dual ℤ L) : Prop := ∀ γ ∈ P, 0 ≤ χ γ
def Isolates (P : Set L) (γ : L) (χ : Module.Dual ℤ L) : Prop :=
  γ ∈ P ∧ Nonneg P χ ∧ ∀ χ', Nonneg P χ' → χ' γ = χ γ → χ' = χ
def IsFat (P : Set L) : Prop := ∃ k : ℕ, 0 < k ∧ ∀ γ ∈ P, ∀ δ : L, ∃ C : ℕ, ∀ N : ℕ, C ≤ N → N • γ + k • δ ∈ P
def IsExpansion (P : Set L) (Val : L → LaurentSeries K → Prop) (c : Module.Dual ℤ L → K) : Prop :=
  (∀ χ, c χ ≠ 0 → Nonneg P χ) ∧
    ∀ γ ∈ P, ∀ r, Val γ r → ∀ n : ℤ, r.coeff n = ∑ᶠ (χ : Module.Dual ℤ L) (_ : χ γ = n), c χ
def coefSet (P : Set L) (Val : L → LaurentSeries K → Prop) (χ : Module.Dual ℤ L) : Set ℝ :=
  {x | ∃ γ r, Isolates P γ χ ∧ Val γ r ∧ x = ‖r.coeff (χ γ)‖}
def coefNorm (P : Set L) (Val : L → LaurentSeries K → Prop) (χ : Module.Dual ℤ L) : ℝ := sSup (coefSet P Val χ)
variable {P : Set L} {Val : L → LaurentSeries K → Prop} {χ : Module.Dual ℤ L}
end Directions
section Forms
variable {X : Type} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
variable {E : Type} [Field E] [NumberField E] [IsCMField E] (H : Host E) (N : ℕ)
def admitted (X : Type) [AddCommGroup X] [Module (𝓞 E) X] : Set (levelForms H N X) :=
  {γ | (∀ y, y ≠ 0 → 0 < (γ : LinearMap.BilinForm ℤ X) y y) ∧ ∀ y z, (2 * N : ℤ) ∣ (γ : LinearMap.BilinForm ℤ X) y z}
variable [Module (𝓞 E) X]
end Forms
end GlobalTheory.LocM.FJ


