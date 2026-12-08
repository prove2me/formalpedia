-- Prove2me | Definitions.hex_c3.hex_a8.Def_ZilberPinkConjecture_PureShimura_WellDefined
-- name    : ZilberPinkConjecture_PureShimura_WellDefined
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T12:01:56.341282+00:00
-- url     : https://prove2.me/theorems/c3a8ab2e-d7d2-5f86-a9e1-1a59b3a75333
-- title:
--   Well-definedness conditions
-- statement:
--   A predicate collecting basic conditions: orbit points are subvarieties, special sets are subvarieties, the maximal chain length equals the complex dimension, and every subvariety has a least special set containing it.
-- source:
--   alpo.ge/statements_only, ZilberPinkConjecture.lean:97

import Mathlib
import Definitions.hex_0b.hex_85.Def_Common_PureShimura_Special
import Definitions.hex_bc.hex_96.Def_Common_PureShimura_chains

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ZilberPinkConjecture
namespace PureShimura
open Matrix Complex
variable {n : ℕ} (L : Common.PureShimura.LieLattice n)
variable (J₀ : Fin n → ℝ)
variable (Γ : Subgroup (GL (Fin n) ℤ))

def WellDefined : Prop :=
  (∀ J ∈ Common.PureShimura.hermitianDomain L J₀, Common.PureShimura.Subvariety L J₀ Γ {J' | ∃ γ ∈ Γ, J' = Common.PureShimura.arithmeticAction γ J}) ∧
  (∀ S, Common.PureShimura.Special L J₀ Γ S → Common.PureShimura.Subvariety L J₀ Γ S) ∧
  IsGreatest (Common.PureShimura.chains L J₀ Γ (Common.PureShimura.hermitianDomain L J₀)) (Common.PureShimura.complexDimension L J₀) ∧
  ∀ W, Common.PureShimura.Subvariety L J₀ Γ W → ∃ S, IsLeast {S | Common.PureShimura.Special L J₀ Γ S ∧ W ⊆ S} S


