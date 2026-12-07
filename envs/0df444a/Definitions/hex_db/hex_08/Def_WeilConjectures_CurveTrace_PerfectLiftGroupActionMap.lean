-- Prove2me | Definitions.hex_db.hex_08.Def_WeilConjectures_CurveTrace_PerfectLiftGroupActionMap
-- name    : WeilConjectures_CurveTrace_PerfectLiftGroupActionMap
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T18:03:33.496552+00:00
-- url     : https://prove2.me/theorems/db08edec-ee52-55fe-96e0-6f1776b8a68c
-- title:
--   Equivariant maps of complexes with group action
-- statement:
--   An equivariant map between complexes with $G$-action defines a map between the corresponding complexes of $G$-representations (`liftGroupActionMap`), equal degreewise to the given map.
-- source:
--   Auxiliary material of this formalization (homological algebra), with no single counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.Homology.Additive
import Mathlib.CategoryTheory.Action.Limits
import Definitions.hex_53.hex_bd.Def_WeilConjectures_CurveTrace_PerfectLiftGroupAction

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Equivariant maps of complexes with group action -/

noncomputable section
open CategoryTheory
namespace WeilConjectures.CurveTrace
variable {C : Type*} [Category* C] [Preadditive C]
  {I : Type*} {c : ComplexShape I} {K L : HomologicalComplex C c}
  {G : Type} [Monoid G] (ρ : G →* End K) (σ : G →* End L)
  (a : K ⟶ L) (ha : ∀ g, a ≫ σ g = ρ g ≫ a)

def liftGroupActionMap : liftGroupAction K ρ ⟶ liftGroupAction L σ where
  f i := ⟨a.f i, fun g => congrArg (fun z => z.f i) (ha g).symm⟩
  comm' i j _ := Action.hom_ext _ _ (a.comm i j)

@[simp] theorem liftGroupActionMap_f_hom (i : I) :
    ((liftGroupActionMap ρ σ a ha).f i).hom = a.f i := rfl

end WeilConjectures.CurveTrace


