-- Prove2me | Definitions.hex_f4.hex_5d.Def_ZilberPinkHeights_MixedShimuraBounds_Models_Model
-- name    : ZilberPinkHeights_MixedShimuraBounds_Models_Model
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T12:03:53.222654+00:00
-- url     : https://prove2.me/theorems/f45dbb93-9c14-5442-9276-3a91d2e637ce
-- title:
--   Mixed projective model structure
-- statement:
--   A structure saying a coordinate map, built from mixed forms of bounded weight and height, gives a model with bounded number of coordinates, nonvanishing cone and separation properties.
-- source:
--   alpo.ge/statements_only, ZilberPinkHeights.lean:360

import Mathlib
import Definitions.hex_4c.hex_2e.Def_Common_MixedShimuraBounds_HeightAtMost
import Definitions.hex_88.hex_0d.Def_Common_MixedShimura_forms
import Definitions.hex_7b.hex_15.Def_Common_OptimalSubvarieties_Closed
import Definitions.hex_4f.hex_56.Def_ZilberPinkHeights_MixedShimuraBounds_Models_AlgebraicOfSize
import Definitions.hex_a8.hex_c8.Def_ZilberPinkHeights_MixedShimuraBounds_Models_cone

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ZilberPinkHeights
namespace MixedShimuraBounds.Models
open Matrix MvPolynomial
variable {n : ℕ} (D : Common.MixedShimura.Datum n) (μ₀ : Fin n → ℂ) (Λ : Subgroup (GL (Fin n) ℤ)) {κ : Type} [Fintype κ] (θ : (Fin n → ℂ) → κ → ℂ)

structure Model (R : ℕ) : Prop where
  card : Fintype.card κ ≤ R
  form : ∀ μ₁ ∈ Common.MixedShimura.hermitianDomain D μ₀, ∃ k ≤ R, ∃ (χ : κ → Fin n → ℚ) (f : κ → Common.MixedShimura.FrameMatrix D μ₀ → ℂ),
    (∀ i, Common.MixedShimuraBounds.HeightAtMost R (χ i) ∧ Common.MixedShimura.IsForm D μ₀ Λ k (χ i) (f i)) ∧
      ∀ μ B, Common.MixedShimura.IsFrame D μ₀ μ B → ∃ s : ℂ, (μ = μ₁ → s ≠ 0) ∧ ∀ i, f i B = s * θ μ i
  ne : 0 ∉ cone θ (Common.MixedShimura.hermitianDomain D μ₀)
  sep : ∀ μ ∈ Common.MixedShimura.hermitianDomain D μ₀, ∀ μ' ∈ Common.MixedShimura.hermitianDomain D μ₀, cone θ {μ} = cone θ {μ'} → ∃ γ ∈ Λ, μ' = γ.1.map Int.cast *ᵥ μ
  cl : ∀ V, Common.OptimalSubvarieties.Closed (Common.MixedShimura.hermitianDomain D μ₀) (Common.MixedShimura.forms D μ₀ Λ) V → ∃ 𝒢 : Set (MvPolynomial κ ℂ),
    V = {μ ∈ Common.MixedShimura.hermitianDomain D μ₀ | ∀ P ∈ 𝒢, ∀ x ∈ cone θ {μ}, eval x P = 0}
  eqn : ∃ ζ, AlgebraicOfSize R ζ ∧ ∃ 𝓔 𝓧 : Set (MvPolynomial (Option κ) ℤ), (∀ P ∈ 𝓔 ∪ 𝓧, SizeAtMost R P) ∧ cone θ (Common.MixedShimura.hermitianDomain D μ₀) =
    {x | (∀ P ∈ 𝓔, aeval (fun o => o.elim ζ x) P = 0) ∧ ∃ P ∈ 𝓧, aeval (fun o => o.elim ζ x) P ≠ 0}


