-- Prove2me | Definitions.hex_b2.hex_e2.Def_Common_OptimalSubvarieties_krullDimension
-- name    : Common_OptimalSubvarieties_krullDimension
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:47:53.366068+00:00
-- url     : https://prove2.me/theorems/b2e2e5c7-3e7c-5ce7-8c67-914d829ab66b
-- title:
--   Krull dimension in an abstract setting
-- statement:
--   The supremum of the chain lengths of subvarieties contained in a set.
-- source:
--   alpo.ge/statements_only, ZilberPinkConjecture.lean:128 (identical copy shared by ZilberPinkConjecture.lean, ZilberPinkHeights.lean)

import Mathlib
import Definitions.hex_6c.hex_4d.Def_Common_OptimalSubvarieties_chains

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

def krullDimension (W : Set A) : ℕ := sSup (chains X 𝓕 W)


