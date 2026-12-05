-- Prove2me | Definitions.hex_43.hex_77.Def_WeilConjectures_PoincareDuality_TraceFKChartTopGlobalSections
-- name    : WeilConjectures_PoincareDuality_TraceFKChartTopGlobalSections
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T22:00:36.183505+00:00
-- url     : https://prove2.me/theorems/43775d67-a142-562b-a096-b37c75fb00a0
-- title:
--   Cohomology as higher sections
-- statement:
--   Over a separably closed field, $H^n(X,-)$ is the $n$-th higher direct image to the point followed by global sections; global sections of constant sheaves on the point are the group.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_8a.hex_83.Def_WeilConjectures_PoincareDuality_TraceFKHigherGlobalSectionCoefficient
import Definitions.hex_bd.hex_8f.Def_WeilConjectures_PoincareDuality_TraceFKHigherGlobalSectionGeometric

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Cohomology as higher sections -/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale
open WeilConjectures.HigherDirectImage.Sp (cAdjX tP bijective_constGerm)

namespace WeilConjectures.PoincareDuality.TraceFK

/-- Sections over the terminal étale object. -/
abbrev terminalEvaluation (S : Scheme.{0}) :=
  (sheafSections (smallEtaleSiteTopology S) Ab.{1}).obj (op (topEtale S))

/-- The free sheaf on the terminal object is the constant sheaf `ℤ`. -/
private abbrev freeTerminalComparison (X : Scheme.{0}) :=
  freeSheafTerminalIso (smallEtaleSiteTopology X) (termIsTerminal X)

/-- The map from `H^n(X, F)` to the sections of `R^n f_* F` over the point. -/
private def cohomologyAsHigherSectionsHom {K : Type} [Field K]
    {X : Scheme.{0}} (f : X ⟶ Spec (.of K)) (n : ℕ) (F : SmallEtaleAbelianSheaf X) :
    (Sheaf.functorH.{1, 1} (smallEtaleSiteTopology X) n).obj F ⟶
      (higherDirectImage f n ⋙ terminalEvaluation (Spec (.of K))).obj F :=
  AddCommGrpCat.ofHom ((higherGlobalSectionHom f n F).comp
    (extPrecompIso (freeTerminalComparison X) F n).toAddMonoidHom)

set_option backward.isDefEq.respectTransparency.types false in

/-- `H^n(X, -)` is the sections over the point of `R^n f_*`. -/
def cohomologyAsHigherSectionsNatIso {K : Type} [Field K] [IsSepClosed K]
    {X : Scheme.{0}} (f : X ⟶ Spec (.of K)) (n : ℕ) :
    Sheaf.functorH.{1, 1} (smallEtaleSiteTopology X) n ≅
      higherDirectImage f n ⋙ terminalEvaluation (Spec (.of K)) :=
  NatIso.ofComponents
    (fun F ↦ @asIso _ _ _ _ (cohomologyAsHigherSectionsHom f n F)
      ((ConcreteCategory.isIso_iff_bijective _).2
        ((bijective_higherGlobalSection_sepClosed f n F).comp
          (extPrecompIso (freeTerminalComparison X) F n).bijective)))
    (fun {F G} a ↦ ConcreteCategory.hom_ext _ _ (fun x ↦ by
      let e := freeTerminalComparison X
      have he : (extPrecompIso e G n) (x.comp (Ext.mk₀ a) (add_zero n)) =
          ((extPrecompIso e F n) x).comp (Ext.mk₀ a) (add_zero n) := by
        change (Ext.mk₀ e.hom).comp (x.comp (Ext.mk₀ a) (add_zero n)) (zero_add n) =
          ((Ext.mk₀ e.hom).comp x (zero_add n)).comp (Ext.mk₀ a) (add_zero n)
        exact (Ext.comp_assoc_of_third_deg_zero (Ext.mk₀ e.hom) x (Ext.mk₀ a) (zero_add n)).symm
      change higherGlobalSection f n ((extPrecompIso e G n) (x.comp (Ext.mk₀ a) (add_zero n))) =
        ((higherDirectImage f n).map a).hom.app (op (topEtale (Spec (.of K))))
          (higherGlobalSection f n ((extPrecompIso e F n) x))
      rw [he]
      exact (higherGlobalSection_coefficient f n a ((extPrecompIso e F n) x)).symm))

set_option backward.isDefEq.respectTransparency.types false in
private lemma isIso_pointConstantUnit {K : Type} [Field K] [IsSepClosed K] (A : Ab.{1}) :
    IsIso ((cAdjX (Spec (.of K))).unit.app A) := by
  let S := Spec (.of K)
  let u := (cAdjX S).unit.app A
  let g := (Scheme.pointSmallEtale (𝟙 S)).toPresheafFiber (topEtale S)
    (tP (𝟙 S)) (const S A).obj
  have hg : IsIso g := isIso_germ_topEtale_id _
  have h : IsIso (u ≫ g) :=
    (ConcreteCategory.isIso_iff_bijective _).2 (bijective_constGerm (𝟙 S) A)
  exact @IsIso.of_isIso_comp_right _ _ _ _ _ u g hg h

/-- Sections of a constant sheaf over a separably closed point are the group. -/
def pointConstantSectionsNatIso (K : Type) [Field K] [IsSepClosed K] :
    constantSheaf (smallEtaleSiteTopology (Spec (.of K))) Ab.{1} ⋙
      terminalEvaluation (Spec (.of K)) ≅ 𝟭 Ab.{1} :=
  (NatIso.ofComponents
    (fun A ↦ @asIso _ _ _ _ ((cAdjX (Spec (.of K))).unit.app A) (isIso_pointConstantUnit A))
    (fun m ↦ (cAdjX (Spec (.of K))).unit.naturality m)).symm

end WeilConjectures.PoincareDuality.TraceFK


