-- Prove2me | Definitions.hex_ec.hex_91.Def_Common_PureShimura_defect
-- name    : Common_PureShimura_defect
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T12:03:47.278998+00:00
-- url     : https://prove2.me/theorems/ec918d3c-4bfe-5ff2-a2ef-a2e8e1153d29
-- title:
--   Defect of a subvariety
-- statement:
--   The difference between the smallest dimension of a special set containing the subvariety and its own dimension.
-- source:
--   alpo.ge/statements_only, ZilberPinkConjecture.lean:82 (identical copy shared by ZilberPinkConjecture.lean, ZilberPinkHeights.lean)

import Mathlib
import Definitions.hex_0b.hex_85.Def_Common_PureShimura_Special
import Definitions.hex_fd.hex_b3.Def_Common_PureShimura_krullDimension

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

def defect (W : Set (Fin n → ℝ)) : ℤ :=
  (sInf {m | ∃ S, Special L J₀ Γ S ∧ W ⊆ S ∧ krullDimension L J₀ Γ S = m} : ℕ) - (krullDimension L J₀ Γ W : ℤ)


