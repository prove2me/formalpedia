-- Prove2me | Definitions.hex_8e.hex_62.Def_WeilConjectures_PoincareDuality_FundSuccLCLerayOpenAdj
-- name    : WeilConjectures_PoincareDuality_FundSuccLCLerayOpenAdj
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T00:04:14.389123+00:00
-- url     : https://prove2.me/theorems/8e627c88-9df5-5637-8268-2d0af95f753a
-- title:
--   Extension by zero and restriction on derived categories
-- statement:
--   Here `pullPlus` is the functor induced on bounded-below derived categories by an exact functor. $j_!\dashv j^*$ on derived categories, with unit an isomorphism and counit an isomorphism on objects in the image of $j_!$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_45.hex_20.Def_WeilConjectures_Etale_RfShriekAbsolute
import Definitions.hex_3d.hex_89.Def_WeilConjectures_PoincareDuality_FundSuccLCDerivedExactAdj

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Extension by zero and restriction on derived categories -/

noncomputable section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale DerivedCategory
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (pullPlus pullPlusιIso)

namespace WeilConjectures.PoincareDuality.FundSucc.LC

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

local instance shriekFiniteLimitsLerayOpenAdj {X Y : Scheme.{0}} (j : X ⟶ Y) [IsOpenImmersion j] :
    PreservesFiniteLimits (shriek j) := RfShriek.preservesFiniteLimits_shriek j

variable {X Y : Scheme.{0}} (j : X ⟶ Y) [IsOpenImmersion j]

/-- The adjunction `j_! ⊣ j^*` on bounded-below derived categories. -/
private def openShriekAdjunction : pullPlus (shriek j) ⊣ pullPlus (restr j) :=
  (exactDerivedAdjunction (shriekAdj j)).restrictFullyFaithful
    (Functor.FullyFaithful.ofFullyFaithful (DerivedCategory.Plus.ι :
      DerivedCategory.Plus (SmallEtaleAbelianSheaf X) ⥤ _))
    (Functor.FullyFaithful.ofFullyFaithful (DerivedCategory.Plus.ι :
      DerivedCategory.Plus (SmallEtaleAbelianSheaf Y) ⥤ _))
    (pullPlusιIso (shriek j)).symm (pullPlusιIso (restr j)).symm

set_option backward.isDefEq.respectTransparency.types false in
private lemma isIso_openShriekUnit_app (L : DerivedCategory.Plus (SmallEtaleAbelianSheaf X)) :
    IsIso ((openShriekAdjunction j).unit.app L) := by
  have : IsIso (DerivedCategory.Plus.ι.map ((openShriekAdjunction j).unit.app L)) := by
    unfold openShriekAdjunction
    rw [Adjunction.map_restrictFullyFaithful_unit_app]
    have := isIso_exactDerivedAdjunction_unit_app (shriekAdj j) (DerivedCategory.Plus.ι.obj L)
    infer_instance
  exact isIso_of_reflects_iso _ DerivedCategory.Plus.ι

/-- The unit of `j_! ⊣ j^*` is an isomorphism. -/
def openShriekUnitNatIso :
    𝟭 _ ≅ pullPlus (shriek j) ⋙ pullPlus (restr j) :=
  have := fun L ↦ isIso_openShriekUnit_app j L
  have := NatIso.isIso_of_isIso_app (openShriekAdjunction j).unit
  asIso (openShriekAdjunction j).unit

/-- The counit is an isomorphism on objects in the image of `j_!`. -/
def openShriekCounitNatIso {D : Type*} [Category* D]
    (E : D ⥤ DerivedCategory.Plus (SmallEtaleAbelianSheaf Y))
    (hE : ∀ x, ∃ L, Nonempty (E.obj x ≅ (pullPlus (shriek j)).obj L)) :
    E ⋙ pullPlus (restr j) ⋙ pullPlus (shriek j) ≅ E := by
  let a := openShriekAdjunction j
  let η := Functor.whiskerLeft E a.counit
  have (L : DerivedCategory.Plus (SmallEtaleAbelianSheaf X)) : IsIso (a.unit.app L) :=
    isIso_openShriekUnit_app j L
  haveI : IsIso a.unit := NatIso.isIso_of_isIso_app _
  let F := pullPlus (shriek j)
  letI : F.Full := a.fullyFaithfulLOfIsIsoUnit.full
  letI : F.Faithful := a.fullyFaithfulLOfIsIsoUnit.faithful
  have (x : D) : IsIso (η.app x) := by
    obtain ⟨L, ⟨e⟩⟩ := hE x
    exact a.isIso_counit_app_of_iso e
  letI : IsIso η := NatIso.isIso_of_isIso_app η
  exact asIso η ≪≫ E.rightUnitor

end WeilConjectures.PoincareDuality.FundSucc.LC


