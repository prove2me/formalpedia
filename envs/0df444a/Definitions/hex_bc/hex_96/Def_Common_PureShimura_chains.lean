-- Prove2me | Definitions.hex_bc.hex_96.Def_Common_PureShimura_chains
-- name    : Common_PureShimura_chains
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:59:06.28594+00:00
-- url     : https://prove2.me/theorems/bc964cf4-f8f5-5917-abe7-b0a1d1571e2f
-- title:
--   Chain lengths of subvarieties
-- statement:
--   The set of lengths $m$ for which there is a strictly increasing chain of $m+1$ subvarieties inside a given set.
-- source:
--   alpo.ge/statements_only, ZilberPinkConjecture.lean:70 (identical copy shared by ZilberPinkConjecture.lean, ZilberPinkHeights.lean)

import Mathlib
import Definitions.hex_48.hex_74.Def_Common_PureShimura_Subvariety

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace Common
namespace PureShimura
open Matrix Complex
variable {n : ℕ} (L : LieLattice n)
variable (J₀ : Fin n → ℝ)
variable (Γ : Subgroup (GL (Fin n) ℤ))

def chains (W : Set (Fin n → ℝ)) : Set ℕ :=
  {m | ∃ c : Fin (m + 1) → Set (Fin n → ℝ), StrictMono c ∧ ∀ i, Subvariety L J₀ Γ (c i) ∧ c i ⊆ W}


