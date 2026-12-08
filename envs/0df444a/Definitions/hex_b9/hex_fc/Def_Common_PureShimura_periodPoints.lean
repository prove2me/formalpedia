-- Prove2me | Definitions.hex_b9.hex_fc.Def_Common_PureShimura_periodPoints
-- name    : Common_PureShimura_periodPoints
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:45:44.845535+00:00
-- url     : https://prove2.me/theorems/b9fcbb4b-668e-5569-b453-dcf6c5c7b0db
-- title:
--   Period points of a Lie lattice
-- statement:
--   The real vectors $J$ whose adjoint satisfies $\mathrm{ad}(J)^3=-\mathrm{ad}(J)$ and for which a certain matrix built from the Killing form is positive definite.
-- source:
--   alpo.ge/statements_only, ZilberPinkConjecture.lean:28 (identical copy shared by ZilberPinkConjecture.lean, ZilberPinkHeights.lean)

import Mathlib
import Definitions.hex_ad.hex_f6.Def_Common_PureShimura_adjointMatrix
import Definitions.hex_f6.hex_c7.Def_Common_PureShimura_killingMatrix

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace Common
namespace PureShimura
open Matrix Complex
variable {n : ℕ} (L : LieLattice n)

def periodPoints : Set (Fin n → ℝ) :=
  {J | adjointMatrix L ℝ J ^ 3 = - adjointMatrix L ℝ J ∧ (-(killingMatrix L ℝ * (1 + (2 : ℝ) • adjointMatrix L ℝ J ^ 2))).PosDef}


