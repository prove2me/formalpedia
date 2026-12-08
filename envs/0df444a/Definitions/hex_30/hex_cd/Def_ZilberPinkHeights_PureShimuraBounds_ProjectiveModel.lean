-- Prove2me | Definitions.hex_30.hex_cd.Def_ZilberPinkHeights_PureShimuraBounds_ProjectiveModel
-- name    : ZilberPinkHeights_PureShimuraBounds_ProjectiveModel
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:57:02.562484+00:00
-- url     : https://prove2.me/theorems/30cd1b8c-4a95-55a4-a5ce-adf618e0f1f2
-- title:
--   Projective model structure
-- statement:
--   A structure describing a family of automorphic forms of bounded weight giving a projective embedding of the domain, with bounded number of forms, closure under multiplication of weights, nonvanishing and separation properties.
-- source:
--   alpo.ge/statements_only, ZilberPinkHeights.lean:278

import Mathlib
import Definitions.hex_ae.hex_d1.Def_Common_PureShimura_IsForm
import Definitions.hex_d1.hex_77.Def_Common_PureShimura_arithmeticAction
import Definitions.hex_b4.hex_51.Def_ZilberPinkHeights_PureShimuraBounds_SizeAtMost
import Definitions.hex_0d.hex_3a.Def_ZilberPinkHeights_PureShimuraBounds_cone

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ZilberPinkHeights
namespace PureShimuraBounds
open MvPolynomial
variable {n : ℕ} (L : Common.PureShimura.LieLattice n) (J₀ : Fin n → ℝ) {r : ℕ} (θ : Fin r → Common.PureShimura.FrameMatrix L J₀ → ℂ) (Γ : Subgroup (GL (Fin n) ℤ))

structure ProjectiveModel (R : ℕ) (ζ : ℂ) : Prop where
  card : r ≤ R
  form : ∃ k, 0 < k ∧ k ≤ R ∧ (∀ i, Common.PureShimura.IsForm L J₀ Γ k (θ i)) ∧
    ∀ j f, Common.PureShimura.IsForm L J₀ Γ (k * j) f → ∀ x ∈ cone L J₀ θ (Common.PureShimura.hermitianDomain L J₀), ∃ (e : ℕ) (P Q : MvPolynomial (Fin r) ℂ),
      P.IsHomogeneous (e + j) ∧ Q.IsHomogeneous e ∧ eval x Q ≠ 0 ∧
        ∀ J B, Common.PureShimura.IsFrame L J₀ J B → f B * eval (θ · B) Q = eval (θ · B) P
  ne : 0 ∉ cone L J₀ θ (Common.PureShimura.hermitianDomain L J₀)
  sep : ∀ J ∈ Common.PureShimura.hermitianDomain L J₀, ∀ J' ∈ Common.PureShimura.hermitianDomain L J₀, cone L J₀ θ {J} = cone L J₀ θ {J'} → ∃ γ ∈ Γ, J' = Common.PureShimura.arithmeticAction γ J
  alg : ∃ P : MvPolynomial Unit ℤ, P ≠ 0 ∧ SizeAtMost R P ∧ aeval (fun _ => ζ) P = 0
  eqn : ∃ 𝓔 𝓧 : Set (MvPolynomial (Option (Fin r)) ℤ), (∀ P ∈ 𝓔 ∪ 𝓧, SizeAtMost R P) ∧ cone L J₀ θ (Common.PureShimura.hermitianDomain L J₀) =
    {x | (∀ P ∈ 𝓔, aeval (fun o => o.elim ζ x) P = 0) ∧ ∃ P ∈ 𝓧, aeval (fun o => o.elim ζ x) P ≠ 0}


