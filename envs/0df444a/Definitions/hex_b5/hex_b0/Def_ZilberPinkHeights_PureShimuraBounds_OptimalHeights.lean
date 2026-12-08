-- Prove2me | Definitions.hex_b5.hex_b0.Def_ZilberPinkHeights_PureShimuraBounds_OptimalHeights
-- name    : ZilberPinkHeights_PureShimuraBounds_OptimalHeights
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T12:09:33.138615+00:00
-- url     : https://prove2.me/theorems/b5b06b04-0519-5ab0-8daf-b216c97bcda8
-- title:
--   Optimal heights bound
-- statement:
--   A predicate saying that for sets cut out over the integers at size $b$, optimal subvarieties are finitely many, at most $c(b)$ in number, cut out at size $c(b)$, and zero-dimensional ones have coordinate ratios of bounded size.
-- source:
--   alpo.ge/statements_only, ZilberPinkHeights.lean:304

import Mathlib
import Definitions.hex_07.hex_7d.Def_Common_PureShimura_Optimal
import Definitions.hex_52.hex_c2.Def_ZilberPinkHeights_PureShimuraBounds_CutOutOverIntegers

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ZilberPinkHeights
namespace PureShimuraBounds
open MvPolynomial
variable {n : ℕ} (L : Common.PureShimura.LieLattice n) (J₀ : Fin n → ℝ) {r : ℕ} (θ : Fin r → Common.PureShimura.FrameMatrix L J₀ → ℂ) (Γ : Subgroup (GL (Fin n) ℤ))

def OptimalHeights (c : ℕ → ℕ) : Prop :=
  ∀ V, Common.PureShimura.Closed L J₀ Γ V → ∀ b, CutOutOverIntegers L J₀ θ b V →
    {W | Common.PureShimura.Optimal L J₀ Γ V W}.Finite ∧ {W | Common.PureShimura.Optimal L J₀ Γ V W}.ncard ≤ c b ∧ ∀ W, Common.PureShimura.Optimal L J₀ Γ V W → CutOutOverIntegers L J₀ θ (c b) W ∧
      (Common.PureShimura.krullDimension L J₀ Γ W = 0 → ∀ x ∈ cone L J₀ θ W, ∀ i j,
        ∃ P : MvPolynomial Unit ℤ, P ≠ 0 ∧ SizeAtMost (c b) P ∧ aeval (fun _ => x i / x j) P = 0)


