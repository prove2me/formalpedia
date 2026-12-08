-- Prove2me | Definitions.hex_20.hex_82.Def_Common_PureShimuraBounds_Small
-- name    : Common_PureShimuraBounds_Small
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:50:18.327482+00:00
-- url     : https://prove2.me/theorems/20822741-f771-59c9-b2dd-4c9f87c5a732
-- title:
--   Small Lie lattice
-- statement:
--   A predicate saying the size $n$ and every structure constant of the Lie lattice are bounded by $s$.
-- source:
--   alpo.ge/statements_only, ZilberPinkConjecture.lean:253 (identical copy shared by ZilberPinkConjecture.lean, ZilberPinkHeights.lean)

import Mathlib
import Definitions.hex_58.hex_a2.Def_Common_MixedShimura_Datum

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace Common
namespace PureShimuraBounds
open PureShimura MvPolynomial
variable {n : ℕ} (L : LieLattice n) (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ))

def Small (s : ℕ) : Prop := n ≤ s ∧ ∀ i j k, |L.c i j k| ≤ s


