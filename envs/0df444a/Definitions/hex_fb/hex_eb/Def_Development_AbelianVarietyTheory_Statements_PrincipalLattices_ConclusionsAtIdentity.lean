-- Prove2me | Definitions.hex_fb.hex_eb.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_ConclusionsAtIdentity
-- name    : Development_AbelianVarietyTheory_Statements_PrincipalLattices_ConclusionsAtIdentity
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T11:31:02.360298+00:00
-- url     : https://prove2.me/theorems/fbebc4e8-5d5d-51d2-a421-dff90483cfa5
-- title:
--   Conclusions At Identity
-- statement:
--   Definitions and structural lemmas for Conclusions At Identity, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Statements/PrincipalLattices/ConclusionsAtIdentity.lean

import Mathlib
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
import Definitions.hex_b0.hex_76.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_DimPosOfHasType
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open scoped CategoryTheory.Obj
noncomputable section
namespace GlobalTheory.CM
def DegSt : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) [NeZero H.d] (χ : DirichletCharacter ℂ H.d),
    IsKroneckerChar χ → ∀ (K : Type) [Field K] [NumberField K] (ρ : 𝓞 K) (T : PAT H (Sp (𝓞 K))),
    Splits E K → ρ ^ 2 = -(H.d : 𝓞 K) → HasType H T.t.act ρ 1 0 →
    ∀ (F : GenFib T.pol) (h : HermFam K (Fin F.P₀.g → K)), F.IsHerm h → ∀ τ : 𝓞 E →+* 𝓞 K, τ H.rt = ρ →
      ((2 * deg h (F.eigLat T.t.act τ) : ℝ) : ℂ) = logOm E χ
def LenSt : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (K : Type) [Field K] [NumberField K] (ρ : 𝓞 K)
    (σ₁ : K →+* ℂ) (p q : ℕ) (X : CMObj H K ρ σ₁ p q) (FA : ∀ b, GenFib (X.A b).pol) (FB : GenFib X.B.pol)
    (hA : ∀ b, HermFam K (Fin (FA b).P₀.g → K)) (hB : HermFam K (Fin FB.P₀.g → K)),
    (∀ b, (FA b).IsHerm (hA b)) → FB.IsHerm hB →
    ∀ (j : Fin p ⊕ Fin q) (M : (Fin (FA j.isLeft).P₀.g → K) →ₗ[K] (Fin FB.P₀.g → K)),
      (FA j.isLeft).IsDiffOf FB (X.φ j) M → ∀ (s : K →+* ℂ) (τ : 𝓞 E →+* 𝓞 K),
      ∀ c ∈ (FA j.isLeft).eigLat (X.A j.isLeft).t.act τ,
        hB.nrm s (M c) ^ 2 = (s (τ (X.hh j) : K)).re * (hA j.isLeft).nrm s c ^ 2
def IndSt : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (K : Type) [Field K] [NumberField K] (ρ : 𝓞 K)
    (σ₁ : K →+* ℂ) (p q : ℕ) (X : CMObj H K ρ σ₁ p q) (FA : ∀ b, GenFib (X.A b).pol) (FB : GenFib X.B.pol)
    (M : ∀ j : Fin p ⊕ Fin q, (Fin (FA j.isLeft).P₀.g → K) →ₗ[K] (Fin FB.P₀.g → K)),
    (∀ j, (FA j.isLeft).IsDiffOf FB (X.φ j) (M j)) →
    let N : (Fin p ⊕ Fin q) × (𝓞 E →+* 𝓞 K) → Submodule (𝓞 K) (Fin FB.P₀.g → K) := fun x =>
      ((FA x.1.isLeft).eigLat (X.A x.1.isLeft).t.act x.2).map ((M x.1).restrictScalars (𝓞 K))
    (∀ x, N x ≤ FB.eigLat X.B.t.act x.2) ∧
    (∀ x, latRank K (N x) = open Classical in if x.2 H.rt = (if x.1.isLeft then ρ else -ρ) then 1 else 0) ∧
    (∀ j, Function.Injective (M j)) ∧
    iSupIndep (fun x => Submodule.span K (N x : Set (Fin FB.P₀.g → K))) ∧
    ⨆ x, Submodule.span K (N x : Set (Fin FB.P₀.g → K)) = ⊤
def KeyAtSt : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (P : Out.PolAV (Sp (𝓞 K))) (F : GenFib P) (hg rig hr th hth)
    (h : HermFam K (Fin F.P₀.g → K)) (δ : ℝ), F.IsHerm h → IsThetaDeg (F.key hg rig hr th hth) δ →
    δ = -(1 / 2) * deg h F.lieLat + (P.g : ℝ) / 4 * Real.log (2 * Real.pi)
def DegBoundSt : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) [NeZero H.d] (χ : DirichletCharacter ℂ H.d),
    IsKroneckerChar χ → ∀ (K : Type) [Field K] [NumberField K] (ρ : 𝓞 K) (σ₁ : K →+* ℂ) (p q : ℕ)
    (X : CMObj H K ρ σ₁ p q) (FB : GenFib X.B.pol) (hB : HermFam K (Fin FB.P₀.g → K)) (Λ : ℝ), FB.IsHerm hB → 0 < Λ →
    (∀ j (τ : E →+* ℂ), ‖τ (X.hh j : E)‖ ≤ Λ ^ 2) →
    ((Module.finrank ℚ E / 2 * (p + q) : ℕ) : ℝ) * ((logOm E χ).re / 2 - Real.log Λ) ≤ deg hB FB.lieLat ∧
    ∀ (hg rig hr th hth) (δ : ℝ), IsThetaDeg (FB.key hg rig hr th hth) δ →
      δ ≤ ((Module.finrank ℚ E / 2 * (p + q) : ℕ) : ℝ) *
        (-(1 / 2) * ((logOm E χ).re / 2 - Real.log Λ) + Real.log (2 * Real.pi) / 4)
namespace NumInh
variable {K : Type} [Field K] [NumberField K] {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
end NumInh
end GlobalTheory.CM
end


