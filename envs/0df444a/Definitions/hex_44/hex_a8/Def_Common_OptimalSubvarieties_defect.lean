-- Prove2me | Definitions.hex_44.hex_a8.Def_Common_OptimalSubvarieties_defect
-- name    : Common_OptimalSubvarieties_defect
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:50:27.148938+00:00
-- url     : https://prove2.me/theorems/44a8b969-6557-54d5-ade7-a27600be10f1
-- title:
--   Defect in an abstract setting
-- statement:
--   The difference between the least dimension of a special set containing $W$ and the dimension of $W$.
-- source:
--   alpo.ge/statements_only, ZilberPinkConjecture.lean:130 (identical copy shared by ZilberPinkConjecture.lean, ZilberPinkHeights.lean)

import Mathlib
import Definitions.hex_b2.hex_e2.Def_Common_OptimalSubvarieties_krullDimension

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace Common
namespace OptimalSubvarieties
open Matrix Complex
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
section
variable {A : Type} (X : Set A) (𝓕 : Set (A → ℂ)) (SpecialSet : Set A → Prop)

def defect (W : Set A) : ℤ := (sInf {n | ∃ S, SpecialSet S ∧ W ⊆ S ∧ krullDimension X 𝓕 S = n} : ℕ) - (krullDimension X 𝓕 W : ℤ)


