-- Prove2me | Definitions.hex_58.hex_a2.Def_Common_MixedShimura_Datum
-- name    : Common_MixedShimura_Datum
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:47:46.452546+00:00
-- url     : https://prove2.me/theorems/58a2c0df-42a9-5827-a85c-80677295a369
-- title:
--   Mixed Shimura datum
-- statement:
--   A structure packaging a Lie lattice, a rational weight vector, and a rational subspace, with conditions on the eigenvalues of the weight's adjoint, a centrality condition, and that the subspace lies in the weight-2 part.
-- source:
--   alpo.ge/statements_only, ZilberPinkConjecture.lean:173 (identical copy shared by ZilberPinkConjecture.lean, ZilberPinkHeights.lean)

import Mathlib
import Definitions.hex_45.hex_8b.Def_Common_MixedShimura_gradedPart
import Definitions.hex_f6.hex_c7.Def_Common_PureShimura_killingMatrix

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace Common
namespace MixedShimura
open Matrix Complex PureShimura
variable {n : ℕ}

structure Datum (n : ℕ) where
  L : LieLattice n
  w : Fin n → ℚ
  u : Submodule ℚ (Fin n → ℚ)
  deg : adjointMatrix L ℚ w * (adjointMatrix L ℚ w - 1) * (adjointMatrix L ℚ w - 2) = 0
  cen : ∀ x ∈ gradedPart L w ℚ 0, x ⬝ᵥ killingMatrix L ℚ *ᵥ w = 0 → ∀ s ∈ gradedPart L w ℚ 2, adjointMatrix L ℚ x *ᵥ s = 0
  low : (u : Set (Fin n → ℚ)) ⊆ gradedPart L w ℚ 2


