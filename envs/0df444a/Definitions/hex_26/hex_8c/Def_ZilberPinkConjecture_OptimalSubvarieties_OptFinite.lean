-- Prove2me | Definitions.hex_26.hex_8c.Def_ZilberPinkConjecture_OptimalSubvarieties_OptFinite
-- name    : ZilberPinkConjecture_OptimalSubvarieties_OptFinite
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:55:26.478334+00:00
-- url     : https://prove2.me/theorems/268ce153-f708-52f8-93e1-272ab6427845
-- title:
--   Finitely many optimal subvarieties
-- statement:
--   A predicate saying every subvariety has only finitely many optimal subvarieties.
-- source:
--   alpo.ge/statements_only, ZilberPinkConjecture.lean:139

import Mathlib
import Definitions.hex_ee.hex_1d.Def_Common_OptimalSubvarieties_Optimal

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ZilberPinkConjecture
namespace OptimalSubvarieties
open Matrix Complex
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
section
variable {A : Type} (X : Set A) (𝓕 : Set (A → ℂ)) (SpecialSet : Set A → Prop)

def OptFinite : Prop := ∀ V, Common.OptimalSubvarieties.Subvariety X 𝓕 V → {W | Common.OptimalSubvarieties.Optimal X 𝓕 SpecialSet V W}.Finite


