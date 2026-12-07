-- Prove2me | Definitions.hex_6d.hex_da.Def_AlgebraicGeometry_Etale_EtaleDescHeavy1
-- name    : AlgebraicGeometry_Etale_EtaleDescHeavy1
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T03:32:29.776837+00:00
-- url     : https://prove2.me/theorems/6dda1dde-71f6-55d0-a9c0-d38f01c3f806
-- title:
--   Transition isomorphisms of étale lifts and their cocycle condition
-- statement:
--   With the notation of `AlgebraicGeometry_Etale_EtaleDesc` ($i:S_0\to S$ a surjective closed immersion, $Y$ étale over $S_0$, lifted charts $W_j$ of $Y$): private constructions of the isomorphisms between the lifts of overlaps obtained by full faithfulness of base change (`liftedOverlapIso`, `pairTransition`), of the maps from triple overlaps (`tripleToChart`, `tripleTransitionLeft`, `tripleTransition`), and the proof that the transition isomorphisms satisfy the cocycle condition.
--
--   **Formalization Note.** Companion file of `AlgebraicGeometry_Etale_EtaleDesc`: it holds the results of that file whose proofs use separately published theorems (imported as statements), so that the main file stays free of them. All declarations are `private`.
-- source:
--   Stacks Project, chapter Étale Morphisms of Schemes (chapter PDF compiled 2026-07-14), Theorem 15.2 (tag 039R), proof, p. 17. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_7f.hex_fd.Def_AlgebraicGeometry_Etale_LiftIsoThickeningHeavy
import Definitions.hex_05.hex_1b.Def_AlgebraicGeometry_Etale_EtaleDesc

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Transition isomorphisms of étale lifts and their cocycle condition -/

open private WeilConjectures.Descent.EtaleLiftedCharts WeilConjectures.Descent.EtaleLiftedCharts.J WeilConjectures.Descent.EtaleLiftedCharts.W WeilConjectures.Descent.EtaleLiftedCharts.c WeilConjectures.Descent.EtaleLiftedCharts.c_open WeilConjectures.Descent.baseChange_map_comp_left WeilConjectures.Descent.comp_apply_eq WeilConjectures.Descent.liftedChartOpenImmersion WeilConjectures.Descent.pairEtale WeilConjectures.Descent.pairOpen WeilConjectures.Descent.pairReduction WeilConjectures.Descent.pairReduction_open WeilConjectures.Descent.pairReduction_over WeilConjectures.Descent.pairReduction_range WeilConjectures.Descent.range_into_lifted_open WeilConjectures.Descent.reductionMap WeilConjectures.Descent.reductionMap_comp WeilConjectures.Descent.tripleEtale WeilConjectures.Descent.tripleFirst WeilConjectures.Descent.tripleReduction WeilConjectures.Descent.tripleReduction_second WeilConjectures.Descent.tripleSecond from Definitions.hex_05.hex_1b.Def_AlgebraicGeometry_Etale_EtaleDesc
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

open FiniteFields.Etale

namespace WeilConjectures.Descent
open private EtaleLiftedCharts EtaleLiftedCharts.J EtaleLiftedCharts.W EtaleLiftedCharts.c EtaleLiftedCharts.c_open baseChange_map_comp_left comp_apply_eq liftedChartOpenImmersion pairEtale pairOpen pairReduction pairReduction_open pairReduction_over pairReduction_range range_into_lifted_open reductionMap reductionMap_comp tripleEtale tripleFirst tripleReduction tripleReduction_second tripleSecond from Definitions.hex_05.hex_1b.Def_AlgebraicGeometry_Etale_EtaleDesc

open scoped TensorProduct

/-- The isomorphism between the lifts of an overlap, from full faithfulness of base change. -/
private def liftedOverlapIso
    {S0 S : Scheme.{u}} (i : S0 ⟶ S)
    [closedI : IsClosedImmersion i] [surjectiveI : Surjective i]
    {A B : S.Etale} {Y : S0.Etale}
    (a : ((smallEtaleBaseChange i).obj A).left ⟶ Y.left)
    (b : ((smallEtaleBaseChange i).obj B).left ⟶ Y.left)
    [openA : IsOpenImmersion a] [openB : IsOpenImmersion b]
    (ha : a ≫ Y.hom = ((smallEtaleBaseChange i).obj A).hom)
    (hb : b ≫ Y.hom = ((smallEtaleBaseChange i).obj B).hom)
    (hRange : Set.range a = Set.range b) :
    {e : A ≅ B // ((smallEtaleBaseChange i).map e.hom).left ≫ b = a} := by
  let e0 : (smallEtaleBaseChange i).obj A ≅ (smallEtaleBaseChange i).obj B :=
    CategoryTheory.MorphismProperty.Over.isoMk
      (IsOpenImmersion.isoOfRangeEq a b hRange) (by
        rw [← hb, ← Category.assoc, IsOpenImmersion.isoOfRangeEq_hom_fac, ha])
  obtain ⟨e, he⟩ := AlgebraicGeometry.Etale.liftIso_thickening i e0
  refine ⟨e, ?_⟩
  have hhom := congrArg (fun z => z.hom.left) he
  change ((smallEtaleBaseChange i).map e.hom).left = e0.hom.left at hhom
  rw [hhom]
  exact IsOpenImmersion.isoOfRangeEq_hom_fac a b hRange

section LiftedPairs

variable {S0 S : Scheme.{u}} (i : S0 ⟶ S)
  [closedI : IsClosedImmersion i] [surjectiveI : Surjective i]
  (Y : S0.Etale) (C : EtaleLiftedCharts i Y)

/-- The transition isomorphism between two pairwise overlaps of lifted charts. -/
private def pairTransition (j k : (EtaleLiftedCharts.J C)) :
    {e : pairEtale i Y C j k ≅ pairEtale i Y C k j //
      ((smallEtaleBaseChange i).map e.hom).left ≫ pairReduction i Y C k j =
        pairReduction i Y C j k} := by
  letI openFirst : IsOpenImmersion (pairReduction i Y C j k) :=
    pairReduction_open i Y C j k
  letI openSecond : IsOpenImmersion (pairReduction i Y C k j) :=
    pairReduction_open i Y C k j
  apply liftedOverlapIso i _ _ (pairReduction_over i Y C j k)
    (pairReduction_over i Y C k j)
  rw [pairReduction_range, pairReduction_range, Set.inter_comm]

private theorem pairTransition_over (j k : (EtaleLiftedCharts.J C)) :
    ((pairTransition i Y C j k).val.hom.left ≫ (pairOpen i Y C k j).ι) ≫
        ((EtaleLiftedCharts.W C) k).hom =
      (pairOpen i Y C j k).ι ≫ ((EtaleLiftedCharts.W C) j).hom :=
  CategoryTheory.MorphismProperty.Over.w (pairTransition i Y C j k).val.hom

private theorem pair_second_reduction (j k : (EtaleLiftedCharts.J C)) :
    reductionMap i ((pairOpen i Y C j k).ι ≫ ((EtaleLiftedCharts.W C) j).hom) ((EtaleLiftedCharts.W C) k).hom
        ((pairTransition i Y C j k).val.hom.left ≫ (pairOpen i Y C k j).ι)
        (pairTransition_over i Y C j k) ≫ (EtaleLiftedCharts.c C) k =
      pairReduction i Y C j k := by
  have h1 := reductionMap_comp i (pairEtale i Y C j k).hom
    (pairEtale i Y C k j).hom ((EtaleLiftedCharts.W C) k).hom (pairTransition i Y C j k).val.hom.left
    (CategoryTheory.MorphismProperty.Over.w (pairTransition i Y C j k).val.hom)
    (pairOpen i Y C k j).ι rfl
  have h2 : reductionMap i (pairEtale i Y C j k).hom (pairEtale i Y C k j).hom
      (pairTransition i Y C j k).val.hom.left
      (CategoryTheory.MorphismProperty.Over.w (pairTransition i Y C j k).val.hom) ≫
      pairReduction i Y C k j = pairReduction i Y C j k :=
    (pairTransition i Y C j k).property
  exact ((congrArg (· ≫ (EtaleLiftedCharts.c C) k) h1).trans (Category.assoc _ _ _)).trans h2

private theorem pair_reduction_isPullback (j k : (EtaleLiftedCharts.J C)) :
    IsPullback
      (reductionMap i ((pairOpen i Y C j k).ι ≫ ((EtaleLiftedCharts.W C) j).hom) ((EtaleLiftedCharts.W C) j).hom
        (pairOpen i Y C j k).ι rfl)
      (reductionMap i ((pairOpen i Y C j k).ι ≫ ((EtaleLiftedCharts.W C) j).hom) ((EtaleLiftedCharts.W C) k).hom
        ((pairTransition i Y C j k).val.hom.left ≫ (pairOpen i Y C k j).ι)
        (pairTransition_over i Y C j k))
      ((EtaleLiftedCharts.c C) j) ((EtaleLiftedCharts.c C) k) := by
  let a := reductionMap i ((pairOpen i Y C j k).ι ≫ ((EtaleLiftedCharts.W C) j).hom) ((EtaleLiftedCharts.W C) j).hom
    (pairOpen i Y C j k).ι rfl
  let b := reductionMap i ((pairOpen i Y C j k).ι ≫ ((EtaleLiftedCharts.W C) j).hom) ((EtaleLiftedCharts.W C) k).hom
    ((pairTransition i Y C j k).val.hom.left ≫ (pairOpen i Y C k j).ι)
    (pairTransition_over i Y C j k)
  let openJ : IsOpenImmersion ((EtaleLiftedCharts.c C) j) := (EtaleLiftedCharts.c_open C) j
  let openK : IsOpenImmersion ((EtaleLiftedCharts.c C) k) := (EtaleLiftedCharts.c_open C) k
  have hb : b ≫ (EtaleLiftedCharts.c C) k = pairReduction i Y C j k := pair_second_reduction i Y C j k
  let openBComp : IsOpenImmersion (b ≫ (EtaleLiftedCharts.c C) k) := by
    rw [hb]
    exact pairReduction_open i Y C j k
  let openB : IsOpenImmersion b :=
    @IsOpenImmersion.of_comp _ _ _ b ((EtaleLiftedCharts.c C) k) openK openBComp
  have hpreimage : (EtaleLiftedCharts.c C) k ⁻¹ᵁ ((EtaleLiftedCharts.c C) j).opensRange = b.opensRange := by
    apply TopologicalSpace.Opens.ext
    apply Set.Subset.antisymm
    · intro z hz
      have hm : (EtaleLiftedCharts.c C) k z ∈ Set.range (pairReduction i Y C j k) := by
        rw [pairReduction_range]
        exact ⟨hz, ⟨z, rfl⟩⟩
      obtain ⟨r, hr⟩ := hm
      refine ⟨r, ((EtaleLiftedCharts.c C) k).isOpenEmbedding.injective ?_⟩
      calc
        (EtaleLiftedCharts.c C) k (b r) = pairReduction i Y C j k r := comp_apply_eq hb r
        _ = (EtaleLiftedCharts.c C) k z := hr
    · rintro z ⟨r, rfl⟩
      have hm : pairReduction i Y C j k r ∈ Set.range ((EtaleLiftedCharts.c C) j) :=
        ((pairReduction_range i Y C j k).le ⟨r, rfl⟩).1
      have he : (EtaleLiftedCharts.c C) k (b r) = pairReduction i Y C j k r := comp_apply_eq hb r
      change (EtaleLiftedCharts.c C) k (b r) ∈ Set.range ((EtaleLiftedCharts.c C) j)
      rw [he]
      exact hm
  exact @IsOpenImmersion.isPullback _ _ _ _ a b ((EtaleLiftedCharts.c C) j) ((EtaleLiftedCharts.c C) k) openB openJ hb hpreimage

/-- The map from a triple overlap to a lifted chart. -/
private def tripleToChart (j k l : (EtaleLiftedCharts.J C)) :
    (tripleEtale i Y C j k l).left ⟶ ((EtaleLiftedCharts.W C) k).left :=
  (tripleFirst i Y C j k l).left ≫
    (pairTransition i Y C j k).val.hom.left ≫ (pairOpen i Y C k j).ι

private theorem tripleToChart_over (j k l : (EtaleLiftedCharts.J C)) :
    tripleToChart i Y C j k l ≫ ((EtaleLiftedCharts.W C) k).hom =
      (tripleEtale i Y C j k l).hom := by
  calc
    tripleToChart i Y C j k l ≫ ((EtaleLiftedCharts.W C) k).hom =
        (tripleFirst i Y C j k l).left ≫
          (((pairTransition i Y C j k).val.hom.left ≫ (pairOpen i Y C k j).ι) ≫
            ((EtaleLiftedCharts.W C) k).hom) := by simp only [tripleToChart, Category.assoc]
    _ = (tripleFirst i Y C j k l).left ≫
        ((pairOpen i Y C j k).ι ≫ ((EtaleLiftedCharts.W C) j).hom) :=
      congrArg ((tripleFirst i Y C j k l).left ≫ ·) (pairTransition_over i Y C j k)
    _ = (tripleEtale i Y C j k l).hom :=
      CategoryTheory.MorphismProperty.Over.w (tripleFirst i Y C j k l)

private theorem tripleToChart_reduction (j k l : (EtaleLiftedCharts.J C)) :
    reductionMap i (tripleEtale i Y C j k l).hom ((EtaleLiftedCharts.W C) k).hom
        (tripleToChart i Y C j k l) (tripleToChart_over i Y C j k l) ≫ (EtaleLiftedCharts.c C) k =
      tripleReduction i Y C j k l := by
  have h1 := reductionMap_comp i (tripleEtale i Y C j k l).hom
      (pairEtale i Y C j k).hom ((EtaleLiftedCharts.W C) k).hom
      (tripleFirst i Y C j k l).left
      (CategoryTheory.MorphismProperty.Over.w (tripleFirst i Y C j k l))
      ((pairTransition i Y C j k).val.hom.left ≫ (pairOpen i Y C k j).ι)
      (pairTransition_over i Y C j k)
  have h2 := pair_second_reduction i Y C j k
  exact ((congrArg (· ≫ (EtaleLiftedCharts.c C) k) h1).trans (Category.assoc _ _ _)).trans
    (congrArg (reductionMap i (tripleEtale i Y C j k l).hom (pairEtale i Y C j k).hom
      (tripleFirst i Y C j k l).left
      (CategoryTheory.MorphismProperty.Over.w (tripleFirst i Y C j k l)) ≫ ·) h2)

private theorem tripleToChart_range (j k l : (EtaleLiftedCharts.J C)) :
    Set.range (tripleToChart i Y C j k l) ⊆
      Set.range (pairOpen i Y C k l).ι := by
  apply range_into_lifted_open i (tripleEtale i Y C j k l).hom ((EtaleLiftedCharts.W C) k)
    (tripleToChart i Y C j k l) (tripleToChart_over i Y C j k l)
  intro r
  change (EtaleLiftedCharts.c C) k
    (reductionMap i (tripleEtale i Y C j k l).hom ((EtaleLiftedCharts.W C) k).hom
      (tripleToChart i Y C j k l) (tripleToChart_over i Y C j k l) r) ∈
        Set.range ((EtaleLiftedCharts.c C) l)
  have hm : tripleReduction i Y C j k l r ∈ Set.range ((EtaleLiftedCharts.c C) l) := by
    rw [tripleReduction_second]
    exact ((pairReduction_range i Y C j l).le
      ⟨((smallEtaleBaseChange i).map (tripleSecond i Y C j k l)).left r, rfl⟩).2
  have he' : (EtaleLiftedCharts.c C) k
      (reductionMap i (tripleEtale i Y C j k l).hom ((EtaleLiftedCharts.W C) k).hom
        (tripleToChart i Y C j k l) (tripleToChart_over i Y C j k l) r) =
      tripleReduction i Y C j k l r :=
    comp_apply_eq (tripleToChart_reduction i Y C j k l) r
  rw [he']
  exact hm

/-- The transition map on a triple overlap, first factor. -/
private def tripleTransitionLeft (j k l : (EtaleLiftedCharts.J C)) :
    (tripleEtale i Y C j k l).left ⟶ (tripleEtale i Y C k l j).left :=
  pullback.lift
    (IsOpenImmersion.lift (pairOpen i Y C k l).ι
      (tripleToChart i Y C j k l) (tripleToChart_range i Y C j k l))
    ((tripleFirst i Y C j k l).left ≫ (pairTransition i Y C j k).val.hom.left)
    ((IsOpenImmersion.lift_fac (pairOpen i Y C k l).ι
          (tripleToChart i Y C j k l) (tripleToChart_range i Y C j k l)).trans
      (Category.assoc (tripleFirst i Y C j k l).left
        (pairTransition i Y C j k).val.hom.left (pairOpen i Y C k j).ι).symm)

private theorem tripleTransitionLeft_fac (j k l : (EtaleLiftedCharts.J C)) :
    tripleTransitionLeft i Y C j k l ≫
        (tripleSecond i Y C k l j).left =
      (tripleFirst i Y C j k l).left ≫ (pairTransition i Y C j k).val.hom.left :=
  pullback.lift_snd _ _ _

private theorem tripleTransitionLeft_fst (j k l : (EtaleLiftedCharts.J C)) :
    tripleTransitionLeft i Y C j k l ≫
        pullback.fst (pairOpen i Y C k l).ι (pairOpen i Y C k j).ι ≫
          (pairOpen i Y C k l).ι =
      tripleToChart i Y C j k l := by
  have h1 : tripleTransitionLeft i Y C j k l ≫
      pullback.fst (pairOpen i Y C k l).ι (pairOpen i Y C k j).ι =
        IsOpenImmersion.lift (pairOpen i Y C k l).ι
          (tripleToChart i Y C j k l) (tripleToChart_range i Y C j k l) :=
    pullback.lift_fst _ _ _
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ (pairOpen i Y C k l).ι) h1).trans
      (IsOpenImmersion.lift_fac (pairOpen i Y C k l).ι
        (tripleToChart i Y C j k l) (tripleToChart_range i Y C j k l)))

/-- The transition map on a triple overlap. -/
private def tripleTransition (j k l : (EtaleLiftedCharts.J C)) :
    tripleEtale i Y C j k l ⟶ tripleEtale i Y C k l j :=
  CategoryTheory.MorphismProperty.Over.homMk (tripleTransitionLeft i Y C j k l) (by
    change tripleTransitionLeft i Y C j k l ≫
      (pullback.fst (pairOpen i Y C k l).ι (pairOpen i Y C k j).ι ≫
        ((pairOpen i Y C k l).ι ≫ ((EtaleLiftedCharts.W C) k).hom)) =
          (tripleEtale i Y C j k l).hom
    have h1 := reassoc_of% (tripleTransitionLeft_fst i Y C j k l)
    exact (h1 ((EtaleLiftedCharts.W C) k).hom).trans (tripleToChart_over i Y C j k l))

private theorem tripleTransition_fac (j k l : (EtaleLiftedCharts.J C)) :
    tripleTransition i Y C j k l ≫ tripleSecond i Y C k l j =
      tripleFirst i Y C j k l ≫ (pairTransition i Y C j k).val.hom := by
  apply CategoryTheory.MorphismProperty.Over.Hom.ext
  exact tripleTransitionLeft_fac i Y C j k l

private theorem tripleTransition_reduction (j k l : (EtaleLiftedCharts.J C)) :
    ((smallEtaleBaseChange i).map (tripleTransition i Y C j k l)).left ≫
        tripleReduction i Y C k l j = tripleReduction i Y C j k l := by
  calc
    ((smallEtaleBaseChange i).map (tripleTransition i Y C j k l)).left ≫
        tripleReduction i Y C k l j =
      ((smallEtaleBaseChange i).map (tripleTransition i Y C j k l)).left ≫
        ((smallEtaleBaseChange i).map (tripleSecond i Y C k l j)).left ≫
          pairReduction i Y C k j := by rw [tripleReduction_second]
    _ = ((smallEtaleBaseChange i).map
        (tripleTransition i Y C j k l ≫ tripleSecond i Y C k l j)).left ≫
          pairReduction i Y C k j := by
      rw [baseChange_map_comp_left, Category.assoc]
    _ = ((smallEtaleBaseChange i).map
        (tripleFirst i Y C j k l ≫ (pairTransition i Y C j k).val.hom)).left ≫
          pairReduction i Y C k j := by rw [tripleTransition_fac]
    _ = ((smallEtaleBaseChange i).map (tripleFirst i Y C j k l)).left ≫
        (((smallEtaleBaseChange i).map (pairTransition i Y C j k).val.hom).left ≫
          pairReduction i Y C k j) := by
      rw [baseChange_map_comp_left, Category.assoc]
    _ = tripleReduction i Y C j k l := by
      rw [(pairTransition i Y C j k).property]
      rfl

end LiftedPairs

end WeilConjectures.Descent


