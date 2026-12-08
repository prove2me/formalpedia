-- Prove2me | Definitions.hex_07.hex_7d.Def_Common_PureShimura_Optimal
-- name    : Common_PureShimura_Optimal
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T12:07:11.911676+00:00
-- url     : https://prove2.me/theorems/077dff2a-1ca8-5d93-b183-2a7e856b762e
-- title:
--   Optimal subvariety
-- statement:
--   A predicate saying a subvariety $W$ of $V$ is optimal: every strictly larger subvariety inside $V$ has strictly larger defect.
-- source:
--   alpo.ge/statements_only, ZilberPinkConjecture.lean:85 (identical copy shared by ZilberPinkConjecture.lean, ZilberPinkHeights.lean)

import Mathlib
import Definitions.hex_ec.hex_91.Def_Common_PureShimura_defect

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

def Optimal (V W : Set (Fin n → ℝ)) : Prop :=
  Subvariety L J₀ Γ W ∧ W ⊆ V ∧
    ∀ W', Subvariety L J₀ Γ W' → W ⊂ W' → W' ⊆ V → defect L J₀ Γ W < defect L J₀ Γ W'


