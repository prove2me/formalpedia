-- Prove2me | Definitions.hex_2e.hex_0c.Def_ZilberPinkHeights_PureShimuraBounds_ModelHeights
-- name    : ZilberPinkHeights_PureShimuraBounds_ModelHeights
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T12:14:22.993419+00:00
-- url     : https://prove2.me/theorems/2e0c581e-abac-51b6-9163-dea6e5c12b63
-- title:
--   Model heights statement
-- statement:
--   A statement that for all small data, a projective model exists with explicit Ackermann and tower bounds on model sizes and optimal heights.
-- source:
--   alpo.ge/statements_only, ZilberPinkHeights.lean:310

import Mathlib
import Definitions.hex_20.hex_0c.Def_Common_PureShimuraBounds_Index
import Definitions.hex_ab.hex_ed.Def_ZilberPinkHeights_PureShimuraBounds_ForAllData
import Definitions.hex_04.hex_51.Def_ZilberPinkHeights_PureShimuraBounds_ModelBound
import Definitions.hex_b5.hex_b0.Def_ZilberPinkHeights_PureShimuraBounds_OptimalHeights
import Definitions.hex_30.hex_cd.Def_ZilberPinkHeights_PureShimuraBounds_ProjectiveModel
import Definitions.hex_6c.hex_a7.Def_ZilberPinkHeights_PureShimuraBounds_ackermannBound
import Definitions.hex_b0.hex_14.Def_ZilberPinkHeights_PureShimuraBounds_congruenceSubgroup
import Definitions.hex_86.hex_9b.Def_ZilberPinkHeights_PureShimuraBounds_towerBound

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ZilberPinkHeights
namespace PureShimuraBounds
open MvPolynomial
variable {n : ℕ} (L : Common.PureShimura.LieLattice n) (J₀ : Fin n → ℝ) {r : ℕ} (θ : Fin r → Common.PureShimura.FrameMatrix L J₀ → ℂ) (Γ : Subgroup (GL (Fin n) ℤ))

def ModelHeights : Prop := ForAllData fun {n} L J₀ M s => ∀ Γ, Common.PureShimuraBounds.Index L J₀ Γ s → ∃ (r : ℕ) (θ : Fin r → Common.PureShimura.FrameMatrix L J₀ → ℂ), ∃ ζ,
  ProjectiveModel L J₀ θ (Γ ⊓ congruenceSubgroup L J₀ M) (ackermannBound s) ζ ∧ ModelBound L J₀ θ Γ ζ (towerBound n (ackermannBound (ackermannBound s))) (ackermannBound (ackermannBound s)) ∧
    OptimalHeights L J₀ θ Γ fun b => ackermannBound^[12] (b + s)


