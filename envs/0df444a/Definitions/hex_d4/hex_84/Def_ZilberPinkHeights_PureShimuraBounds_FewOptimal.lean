-- Prove2me | Definitions.hex_d4.hex_84.Def_ZilberPinkHeights_PureShimuraBounds_FewOptimal
-- name    : ZilberPinkHeights_PureShimuraBounds_FewOptimal
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T12:09:05.313487+00:00
-- url     : https://prove2.me/theorems/d4840845-52f4-5b62-81f4-0a39c16cc7ae
-- title:
--   Few optimal subvarieties
-- statement:
--   A predicate saying optimal subvarieties are finite, at most $\omega$ in number, each lies in a component cut out over $K$, and the least special set containing it has complexity at most $\omega'$.
-- source:
--   alpo.ge/statements_only, ZilberPinkHeights.lean:245

import Mathlib
import Definitions.hex_a8.hex_50.Def_Common_PureShimuraBounds_Comp
import Definitions.hex_07.hex_7d.Def_Common_PureShimura_Optimal
import Definitions.hex_d0.hex_bb.Def_ZilberPinkHeights_PureShimuraBounds_ComplexityAtMost
import Definitions.hex_b4.hex_d0.Def_ZilberPinkHeights_PureShimuraBounds_CutOutOverField

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ZilberPinkHeights
namespace PureShimuraBounds
open MvPolynomial
variable {n : ℕ} (L : Common.PureShimura.LieLattice n) (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ))
variable {r : ℕ} (θ : Fin r → Common.PureShimura.FrameMatrix L J₀ → ℂ)

def FewOptimal (K : Set ℂ) (ω ω' : ℝ) (V : Set (Fin n → ℝ)) : Prop :=
  {W | Common.PureShimura.Optimal L J₀ Γ V W}.Finite ∧ ({W | Common.PureShimura.Optimal L J₀ Γ V W}.ncard : ℝ) ≤ ω ∧
    ∀ W, Common.PureShimura.Optimal L J₀ Γ V W → (∃ Z, CutOutOverField L J₀ θ K ω Z ∧ Common.PureShimuraBounds.Comp L J₀ Γ W Z) ∧
      ∃ S, IsLeast {S | Common.PureShimura.Special L J₀ Γ S ∧ W ⊆ S} S ∧ ComplexityAtMost L J₀ Γ ω' S


