-- Prove2me | Definitions.hex_43.hex_9e.Def_ZilberPinkHeights_MixedShimuraBounds_Models_CutOutOverIntegers
-- name    : ZilberPinkHeights_MixedShimuraBounds_Models_CutOutOverIntegers
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:57:10.171892+00:00
-- url     : https://prove2.me/theorems/439efd22-10ad-535b-8f28-b606e651b2af
-- title:
--   Cut out over the integers, mixed case
-- statement:
--   A predicate saying a set is cut out on the cone by integer polynomials of bounded size together with an algebraic number of bounded size.
-- source:
--   alpo.ge/statements_only, ZilberPinkHeights.lean:372

import Mathlib
import Definitions.hex_ee.hex_67.Def_Common_MixedShimura_hermitianDomain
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

def CutOutOverIntegers (b : ℕ) (S : Set (Fin n → ℂ)) : Prop :=
  ∃ η, AlgebraicOfSize b η ∧ ∃ 𝓔 : Set (MvPolynomial (Option κ) ℤ), (∀ P ∈ 𝓔, SizeAtMost b P) ∧
    S = {μ ∈ Common.MixedShimura.hermitianDomain D μ₀ | ∀ P ∈ 𝓔, ∀ x ∈ cone θ {μ}, aeval (fun o => o.elim η x) P = 0}


