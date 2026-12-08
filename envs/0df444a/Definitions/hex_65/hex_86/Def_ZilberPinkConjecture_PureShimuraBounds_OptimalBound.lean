-- Prove2me | Definitions.hex_65.hex_86.Def_ZilberPinkConjecture_PureShimuraBounds_OptimalBound
-- name    : ZilberPinkConjecture_PureShimuraBounds_OptimalBound
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T12:09:19.450643+00:00
-- url     : https://prove2.me/theorems/6586a876-0ab6-5e6d-aa02-bba8ca01190f
-- title:
--   Optimal subvariety bound
-- statement:
--   A predicate saying that for each closed set, optimal subvarieties are finite in number, bounded by a function $C(\delta)$ of the cutting weight, and each lies in a component of a set cut out by forms of weight $C(\delta)$.
-- source:
--   alpo.ge/statements_only, ZilberPinkConjecture.lean:264

import Mathlib
import Definitions.hex_a8.hex_50.Def_Common_PureShimuraBounds_Comp
import Definitions.hex_07.hex_7d.Def_Common_PureShimura_Optimal
import Definitions.hex_68.hex_b4.Def_ZilberPinkConjecture_PureShimuraBounds_CutOutInWeight

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ZilberPinkConjecture
namespace PureShimuraBounds
open MvPolynomial
variable {n : ℕ} (L : Common.PureShimura.LieLattice n) (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ))

def OptimalBound (C : ℕ → ℕ) : Prop := ∀ V, Common.PureShimura.Closed L J₀ Γ V → (∃ δ, CutOutInWeight L J₀ Γ δ V) ∧ ∀ δ, CutOutInWeight L J₀ Γ δ V →
  {W | Common.PureShimura.Optimal L J₀ Γ V W}.Finite ∧ {W | Common.PureShimura.Optimal L J₀ Γ V W}.ncard ≤ C δ ∧
    ∀ W, Common.PureShimura.Optimal L J₀ Γ V W → ∃ Z, CutOutInWeight L J₀ Γ (C δ) Z ∧ Common.PureShimuraBounds.Comp L J₀ Γ W Z


