-- Prove2me | Definitions.hex_ae.hex_d1.Def_Common_PureShimura_IsForm
-- name    : Common_PureShimura_IsForm
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:52:40.756525+00:00
-- url     : https://prove2.me/theorems/aed14184-e6ec-5d8d-b5b0-74b683bbaa00
-- title:
--   Automorphic form
-- statement:
--   A structure saying a function on frames is a holomorphic form of weight $k$ that is invariant under the subgroup and bounded in a suitable norm.
-- source:
--   alpo.ge/statements_only, ZilberPinkConjecture.lean:53 (identical copy shared by ZilberPinkConjecture.lean, ZilberPinkHeights.lean)

import Mathlib
import Definitions.hex_9a.hex_4f.Def_Common_PureShimura_IsFrame

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace Common
namespace PureShimura
open Matrix Complex
variable {n : ℕ} (L : LieLattice n)
variable (J₀ : Fin n → ℝ)
variable (Γ : Subgroup (GL (Fin n) ℤ))

structure IsForm (k : ℕ) (f : FrameMatrix L J₀ → ℂ) : Prop where
  holo : AnalyticOn ℂ f {B | ∃ J, IsFrame L J₀ J B}
  wt : ∀ J B, IsFrame L J₀ J B → ∀ g : Matrix (Fin (complexDimension L J₀)) (Fin (complexDimension L J₀)) ℂ, g.det ≠ 0 →
    f (Matrix.of B * g) * g.det ^ k = f B
  inv : ∀ γ ∈ Γ, ∀ J B, IsFrame L J₀ J B →
    f (γ.1.map (Int.cast : ℤ → ℂ) * Matrix.of B) = f B
  bdd : ∃ C : ℝ, ∀ J B, IsFrame L J₀ J B →
    ‖f B‖ ^ 2 * ‖((Matrix.of B)ᴴ * killingMatrix L ℂ * Matrix.of B).det‖ ^ k ≤ C


