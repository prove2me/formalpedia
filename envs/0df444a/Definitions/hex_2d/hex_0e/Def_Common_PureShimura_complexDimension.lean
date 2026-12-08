-- Prove2me | Definitions.hex_2d.hex_0e.Def_Common_PureShimura_complexDimension
-- name    : Common_PureShimura_complexDimension
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:45:41.5705+00:00
-- url     : https://prove2.me/theorems/2d0ea40d-bd74-5eef-a80b-77b922f52135
-- title:
--   Complex dimension of the domain
-- statement:
--   Half the rank of the adjoint matrix at the base point.
-- source:
--   alpo.ge/statements_only, ZilberPinkConjecture.lean:35 (identical copy shared by ZilberPinkConjecture.lean, ZilberPinkHeights.lean)

import Mathlib
import Definitions.hex_ad.hex_f6.Def_Common_PureShimura_adjointMatrix

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace Common
namespace PureShimura
open Matrix Complex
variable {n : ℕ} (L : LieLattice n)
variable (J₀ : Fin n → ℝ)

def complexDimension : ℕ := (adjointMatrix L ℝ J₀).rank / 2


