-- Prove2me | Definitions.hex_57.hex_49.Def_ZilberPinkHeights_PureShimuraBounds_AnyModelBounds
-- name    : ZilberPinkHeights_PureShimuraBounds_AnyModelBounds
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T12:13:55.593488+00:00
-- url     : https://prove2.me/theorems/574909e2-2c92-55cb-8a66-8cbd1aa0a443
-- title:
--   Bounds for any model
-- statement:
--   A statement that for all small data, any projective model of small size can be improved to one satisfying explicit Ackermann and tower bounds on models and heights.
-- source:
--   alpo.ge/statements_only, ZilberPinkHeights.lean:320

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

def AnyModelBounds : Prop := ForAllData fun {n} L J₀ M s => ∀ Γ, Common.PureShimuraBounds.Index L J₀ Γ s → ∀ (r : ℕ) (θ : Fin r → Common.PureShimura.FrameMatrix L J₀ → ℂ) ζ,
  ProjectiveModel L J₀ θ (Γ ⊓ congruenceSubgroup L J₀ M) s ζ → ∃ ξ, ProjectiveModel L J₀ θ (Γ ⊓ congruenceSubgroup L J₀ M) (ackermannBound s) ξ ∧
    ModelBound L J₀ θ Γ ξ (towerBound n (ackermannBound (ackermannBound s))) (ackermannBound (ackermannBound s)) ∧
      OptimalHeights L J₀ θ Γ fun b => ackermannBound^[12] (b + s)


