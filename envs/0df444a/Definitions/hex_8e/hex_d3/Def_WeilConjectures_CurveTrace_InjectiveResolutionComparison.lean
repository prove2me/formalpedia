-- Prove2me | Definitions.hex_8e.hex_d3.Def_WeilConjectures_CurveTrace_InjectiveResolutionComparison
-- name    : WeilConjectures_CurveTrace_InjectiveResolutionComparison
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-27T13:25:18.48201+00:00
-- url     : https://prove2.me/theorems/8ed30c09-011d-44e9-bce2-494d1f6b839e
-- title:
--   A map from a resolution to an injective resolution, strictly compatible with the augmentations
-- statement:
--   Let $\mathcal C$ be an abelian category with derived category, $A$ an object, $K$ a cochain complex indexed by $\mathbb Z$ with a quasi-isomorphism $s:A[0]\to K$, and $A\to R^\bullet$ an injective resolution. There exists a map of complexes $\varphi:K\to R^\bullet$ with $s\circ\varphi$ equal to the augmentation $A[0]\to R^\bullet$ (diagrammatic order); a chosen such map is recorded.
--
--   The conclusion is an existence statement: $\varphi$ is a choice and is not unique (it is unique up to homotopy, which is not stated here). The equality with the augmentation is strict, not up to homotopy: maps from $A[0]$ to a complex vanishing in negative degrees that are homotopic are equal.
-- source:
--   Stacks Project, chapter Derived Categories (chapter PDF compiled 2026-07-14), Lemma 18.6 (tag 013P), p. 65, for the existence up to homotopy. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.Homology.Embedding.CochainComplex
import Mathlib.Algebra.Homology.Homotopy
import Mathlib.Algebra.Homology.HomotopyCategory.SingleFunctors
import Mathlib.CategoryTheory.Abelian.Injective.Ext
import Definitions.hex_b3.hex_da.Def_WeilConjectures_CurveTrace_SingleHomotopyEquality

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # A map from a resolution to an injective resolution, strictly compatible with the augmentations -/

noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace WeilConjectures.CurveTrace

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]
  {A : C} (K : CochainComplex C ℤ)
  (s : (CochainComplex.singleFunctor C 0).obj A ⟶ K) [QuasiIso s]
  (R : InjectiveResolution A)

theorem exists_resolutionToInjective : ∃ φ : K ⟶ R.cochainComplex, s ≫ φ = R.ι' := by
  let Q := HomotopyCategory.quotient C (ComplexShape.up ℤ)
  have hs : HomotopyCategory.quasiIso C (ComplexShape.up ℤ) (Q.map s) :=
    (HomotopyCategory.quotient_map_mem_quasiIso_iff s).2
      ((HomologicalComplex.mem_quasiIso_iff s).2 inferInstance)
  haveI : IsIso (DerivedCategory.Qh.map (Q.map s)) :=
    Localization.inverts DerivedCategory.Qh (HomotopyCategory.quasiIso C (ComplexShape.up ℤ)) _ hs
  obtain ⟨a, ha⟩ := (CochainComplex.IsKInjective.Qh_map_bijective (Q.obj K) R.cochainComplex).surjective
    (inv (DerivedCategory.Qh.map (Q.map s)) ≫ DerivedCategory.Qh.map (Q.map R.ι'))
  have hAug : Q.map s ≫ a = Q.map R.ι' := by
    apply (CochainComplex.IsKInjective.Qh_map_bijective
      (Q.obj ((CochainComplex.singleFunctor C 0).obj A)) R.cochainComplex).injective
    rw [Functor.map_comp, ha, IsIso.hom_inv_id_assoc]
  obtain ⟨φ, hφ⟩ := Q.map_surjective a
  refine ⟨φ, single_homotopy_eq (HomotopyCategory.homotopyOfEq _ _ ?_)⟩
  change Q.map (s ≫ φ) = Q.map R.ι'
  rw [Functor.map_comp, hφ]
  exact hAug

/-- A chosen map of complexes from `K` to the injective resolution `R`, compatible with the augmentations. -/
def resolutionToInjective : K ⟶ R.cochainComplex :=
  (exists_resolutionToInjective K s R).choose

theorem resolutionToInjective_augmentation : s ≫ resolutionToInjective K s R = R.ι' :=
  (exists_resolutionToInjective K s R).choose_spec

end WeilConjectures.CurveTrace


