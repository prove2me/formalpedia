-- Prove2me | Definitions.hex_8d.hex_8a.Def_WeilConjectures_Homological_ExactLeftDerivedRightAdjunction
-- name    : WeilConjectures_Homological_ExactLeftDerivedRightAdjunction
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T21:10:00.446153+00:00
-- url     : https://prove2.me/theorems/8d8a9716-5499-596d-870a-73cf1301837e
-- title:
--   For $F\dashv G$ with $F$ exact, $F\dashv R^+G$ on $D^+$
-- statement:
--   Let $F:\mathcal C\to\mathcal D$, $G:\mathcal D\to\mathcal C$ be additive functors between abelian categories with $F\dashv G$, $F$ exact, and $\mathcal D$ with enough injectives.
--
--   - `pullPlus_isLeftDerivedFunctor`: the termwise extension of $F$ to $D^+$ is a left derived functor of $F$ (with respect to quasi-isomorphisms);
--   - `pullPlus_comp_rightDerivedFunctorPlus_isLeftDerivedFunctor`, `rightDerivedFunctorPlus_comp_pullPlus_isRightDerivedFunctor`: the composites $R^+G\circ F$ and $F\circ R^+G$ are derived functors of the corresponding composites;
--   - `exactLeftDerivedRightAdjunction adj`: the adjunction $F\dashv R^+G$ between $D^+(\mathcal C)$ and $D^+(\mathcal D)$;
--   - `exactLeftDerivedHomEquiv adj K L`: its hom-set bijection $\operatorname{Hom}(FK,L)\cong\operatorname{Hom}(K,R^+G\,L)$.
-- source:
--   Stacks Project, chapter Cohomology on Sites (chapter PDF compiled 2026-07-14), Lemma 19.1 (tag 07A6), p. 37. Stacks Project, chapter Derived Categories (chapter PDF compiled 2026-07-14), Lemma 30.3 (tag 09T5), p. 97. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_8b.hex_a1.Def_WeilConjectures_Homological_MapHomologicalComplexUnit
import Definitions.hex_1d.hex_11.Def_WeilConjectures_TraceFormula_AdditivityNaturalPull

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # For $F\dashv G$ with $F$ exact, $F\dashv R^+G$ on $D^+$ -/

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits
open WeilConjectures.TraceFormula.Additivity (pullPlus pullFactors)

namespace WeilConjectures.Homological

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D]

section Derivabilite

variable (F : C ⥤ D) (G : D ⥤ C) [F.Additive] [G.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]

theorem pullPlus_isLeftDerivedFunctor :
    (pullPlus F).IsLeftDerivedFunctor (pullFactors F).hom (HomotopyCategory.Plus.quasiIso C) :=
  Functor.isLeftDerivedFunctor_of_inverts (HomotopyCategory.Plus.quasiIso C) (pullPlus F)
    (pullFactors F)

variable [EnoughInjectives D]

theorem pullPlus_comp_rightDerivedFunctorPlus_isLeftDerivedFunctor :
    (pullPlus F ⋙ G.rightDerivedFunctorPlus).IsLeftDerivedFunctor
      ((Functor.associator DerivedCategory.Plus.Qh (pullPlus F) G.rightDerivedFunctorPlus).inv ≫
        Functor.whiskerRight (pullFactors F).hom G.rightDerivedFunctorPlus)
      (HomotopyCategory.Plus.quasiIso C) :=
  Functor.isLeftDerivedFunctor_of_inverts (HomotopyCategory.Plus.quasiIso C)
    (pullPlus F ⋙ G.rightDerivedFunctorPlus)
    ((Functor.associator DerivedCategory.Plus.Qh (pullPlus F) G.rightDerivedFunctorPlus).symm ≪≫
      Functor.isoWhiskerRight (pullFactors F) G.rightDerivedFunctorPlus)

theorem rightDerivedFunctorPlus_comp_pullPlus_isRightDerivedFunctor :
    (G.rightDerivedFunctorPlus ⋙ pullPlus F).IsRightDerivedFunctor
      (Functor.whiskerRight G.rightDerivedFunctorPlusUnit (pullPlus F) ≫
        (Functor.associator DerivedCategory.Plus.Qh G.rightDerivedFunctorPlus (pullPlus F)).hom)
      (HomotopyCategory.Plus.quasiIso D) := by
  have hderives : (HomotopyCategory.Plus.localizerMorphism D).Derives
      ((G.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh) ⋙ pullPlus F) :=
    HomotopyCategory.Plus.localizerMorphism_derives _
  exact hderives.isRightDerivedFunctor_of_isIso _ (fun I ↦ by
    change IsIso ((pullPlus F).map (G.rightDerivedFunctorPlusUnit.app
      ((InjectiveObject.ι D).mapHomotopyCategoryPlus.obj I)) ≫ 𝟙 _)
    infer_instance)

end Derivabilite

variable {F : C ⥤ D} {G : D ⥤ C} [F.Additive] [G.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F] [EnoughInjectives D]

/-- For `F ⊣ G` with `F` exact, the adjunction between `F` on `D⁺` and the right derived functor `R⁺G`. -/
def exactLeftDerivedRightAdjunction (adj : F ⊣ G) : pullPlus F ⊣ G.rightDerivedFunctorPlus :=
  have := pullPlus_isLeftDerivedFunctor F
  have := pullPlus_comp_rightDerivedFunctorPlus_isLeftDerivedFunctor F G
  have := rightDerivedFunctorPlus_comp_pullPlus_isRightDerivedFunctor F G
  (mapHomotopyCategoryPlusAdjunction adj).derived
    (HomotopyCategory.Plus.quasiIso C) (HomotopyCategory.Plus.quasiIso D)
    (pullFactors F).hom G.rightDerivedFunctorPlusUnit

/-- The hom-set bijection of the derived adjunction `F ⊣ R⁺G`. -/
def exactLeftDerivedHomEquiv (adj : F ⊣ G) (K : DerivedCategory.Plus C)
    (L : DerivedCategory.Plus D) :
    ((pullPlus F).obj K ⟶ L) ≃ (K ⟶ G.rightDerivedFunctorPlus.obj L) :=
  (exactLeftDerivedRightAdjunction adj).homEquiv K L

end WeilConjectures.Homological


