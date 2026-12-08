-- Prove2me | Definitions.hex_04.hex_51.Def_ZilberPinkHeights_PureShimuraBounds_ModelBound
-- name    : ZilberPinkHeights_PureShimuraBounds_ModelBound
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T12:10:42.944125+00:00
-- url     : https://prove2.me/theorems/0451b90f-994c-5235-933e-a97d0ad88976
-- title:
--   Model bound
-- statement:
--   A predicate giving bounds on optimal subvarieties for sets cut out over finitely generated fields: their number and complexity are bounded in terms of the degree and cutting data.
-- source:
--   alpo.ge/statements_only, ZilberPinkHeights.lean:290

import Mathlib
import Definitions.hex_d4.hex_84.Def_ZilberPinkHeights_PureShimuraBounds_FewOptimal
import Definitions.hex_31.hex_04.Def_ZilberPinkHeights_PureShimuraBounds_FinitelyGeneratedOfDegree

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ZilberPinkHeights
namespace PureShimuraBounds
open MvPolynomial
variable {n : ℕ} (L : Common.PureShimura.LieLattice n) (J₀ : Fin n → ℝ) {r : ℕ} (θ : Fin r → Common.PureShimura.FrameMatrix L J₀ → ℂ) (Γ : Subgroup (GL (Fin n) ℤ))

def ModelBound (ζ : ℂ) (C : ℕ → ℕ → ℕ) (κ : ℕ) : Prop :=
  ∀ V, Common.PureShimura.Closed L J₀ Γ V →
    (∃ (δ D : ℕ) (K : IntermediateField ℚ ℂ), FinitelyGeneratedOfDegree D K ∧ ζ ∈ K ∧ CutOutOverField L J₀ θ K δ V) ∧
    ∀ (δ D e : ℕ) (K : IntermediateField ℚ ℂ), 0 < e → FinitelyGeneratedOfDegree D K → ζ ∈ K → CutOutOverField L J₀ θ K δ V →
      FewOptimal L J₀ Γ θ K (C δ e * (D : ℝ) ^ (1 / (e : ℝ))) ((C δ 1 * D : ℝ) ^ κ) V


