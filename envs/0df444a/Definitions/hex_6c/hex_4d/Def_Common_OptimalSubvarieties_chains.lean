-- Prove2me | Definitions.hex_6c.hex_4d.Def_Common_OptimalSubvarieties_chains
-- name    : Common_OptimalSubvarieties_chains
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:45:42.463118+00:00
-- url     : https://prove2.me/theorems/6c4d8634-1050-56d8-8bb2-8ae725f3f942
-- title:
--   Chain lengths in an abstract setting
-- statement:
--   The set of lengths of strictly increasing chains of subvarieties inside a set.
-- source:
--   alpo.ge/statements_only, ZilberPinkConjecture.lean:125 (identical copy shared by ZilberPinkConjecture.lean, ZilberPinkHeights.lean)

import Mathlib
import Definitions.hex_a5.hex_ca.Def_Common_OptimalSubvarieties_Subvariety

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

def chains (W : Set A) : Set ℕ :=
  {n | ∃ c : Fin (n + 1) → Set A, StrictMono c ∧ ∀ i, Subvariety X 𝓕 (c i) ∧ c i ⊆ W}


