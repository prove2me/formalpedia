-- Prove2me | Definitions.hex_9d.hex_29.Def_ZilberPinkConjecture_PureShimura_Atypical
-- name    : ZilberPinkConjecture_PureShimura_Atypical
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T12:03:42.551219+00:00
-- url     : https://prove2.me/theorems/9d2988ac-6f70-5c37-a6fe-295f34d72b68
-- title:
--   Atypical component
-- statement:
--   A predicate saying $W$ is an atypical component of the intersection of $V$ with a special set inside $S$, because its dimension exceeds the expected one.
-- source:
--   alpo.ge/statements_only, ZilberPinkConjecture.lean:89

import Mathlib
import Definitions.hex_0b.hex_85.Def_Common_PureShimura_Special
import Definitions.hex_fd.hex_b3.Def_Common_PureShimura_krullDimension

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

def Atypical (S V W : Set (Fin n → ℝ)) : Prop :=
  ∃ T, Common.PureShimura.Special L J₀ Γ T ∧ T ⊆ S ∧ Maximal (fun Y => Common.PureShimura.Subvariety L J₀ Γ Y ∧ Y ⊆ V ∩ T) W ∧
    Common.PureShimura.krullDimension L J₀ Γ V + Common.PureShimura.krullDimension L J₀ Γ T < Common.PureShimura.krullDimension L J₀ Γ W + Common.PureShimura.krullDimension L J₀ Γ S


