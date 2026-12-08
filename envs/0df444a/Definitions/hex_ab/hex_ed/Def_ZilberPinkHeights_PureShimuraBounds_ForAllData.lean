-- Prove2me | Definitions.hex_ab.hex_ed.Def_ZilberPinkHeights_PureShimuraBounds_ForAllData
-- name    : ZilberPinkHeights_PureShimuraBounds_ForAllData
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:55:17.194866+00:00
-- url     : https://prove2.me/theorems/abedfa3c-61cc-58aa-ad20-3c35eb5aeb3c
-- title:
--   For all small data
-- statement:
--   A wrapper turning a property of a Lie lattice, a base point, and two numbers into a statement quantified over all small data with $M$ divisible by 3 and at most $s$.
-- source:
--   alpo.ge/statements_only, ZilberPinkHeights.lean:254

import Mathlib
import Definitions.hex_1e.hex_43.Def_Common_MixedShimura_FrameMatrix
import Definitions.hex_20.hex_82.Def_Common_PureShimuraBounds_Small
import Definitions.hex_09.hex_2d.Def_Common_PureShimura_FrameMatrix
import Definitions.hex_b9.hex_fc.Def_Common_PureShimura_periodPoints

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ZilberPinkHeights
namespace PureShimuraBounds
open MvPolynomial
variable {n : ℕ} (L : Common.PureShimura.LieLattice n) (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ))
variable {r : ℕ} (θ : Fin r → Common.PureShimura.FrameMatrix L J₀ → ℂ)

def ForAllData (P : ∀ {n : ℕ} (_ : Common.PureShimura.LieLattice n) (_ : Fin n → ℝ) (_ _ : ℕ), Prop) : Prop :=
  ∀ (n : ℕ) (L : Common.PureShimura.LieLattice n) (J₀ : Fin n → ℝ) (M s : ℕ), J₀ ∈ Common.PureShimura.periodPoints L → Common.PureShimuraBounds.Small L s → 0 < M → 3 ∣ M → M ≤ s → P L J₀ M s


