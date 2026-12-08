-- Prove2me | Definitions.hex_d0.hex_bb.Def_ZilberPinkHeights_PureShimuraBounds_ComplexityAtMost
-- name    : ZilberPinkHeights_PureShimuraBounds_ComplexityAtMost
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:55:15.930864+00:00
-- url     : https://prove2.me/theorems/d0bbd5f3-6499-546a-813e-e4811b0bdbd6
-- title:
--   Special set of bounded complexity
-- statement:
--   A predicate saying a set is a special set built from a rational subspace spanned by integer vectors with entries bounded by $\omega$.
-- source:
--   alpo.ge/statements_only, ZilberPinkHeights.lean:240

import Mathlib
import Definitions.hex_1e.hex_43.Def_Common_MixedShimura_FrameMatrix
import Definitions.hex_09.hex_2d.Def_Common_PureShimura_FrameMatrix
import Definitions.hex_d1.hex_77.Def_Common_PureShimura_arithmeticAction
import Definitions.hex_94.hex_7d.Def_Common_PureShimura_domain

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ZilberPinkHeights
namespace PureShimuraBounds
open MvPolynomial
variable {n : ℕ} (L : Common.PureShimura.LieLattice n) (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ))
variable {r : ℕ} (θ : Fin r → Common.PureShimura.FrameMatrix L J₀ → ℂ)

def ComplexityAtMost (ω : ℝ) (S : Set (Fin n → ℝ)) : Prop :=
  ∃ A : Set (Fin n → ℤ), (∀ a ∈ A, ∀ i, (|a i| : ℝ) ≤ ω) ∧
    let U := Submodule.span ℚ ((fun (a : Fin n → ℤ) i => (a i : ℚ)) '' A)
    (∀ x ∈ U, ∀ y ∈ U, Matrix.mulVec (Common.PureShimura.adjointMatrix L ℚ x) y ∈ U) ∧ S = {J | ∃ γ ∈ Γ, ∃ J' ∈ Common.PureShimura.domain L J₀ U, J = Common.PureShimura.arithmeticAction γ J'}


