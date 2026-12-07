-- Prove2me | Definitions.hex_55.hex_77.Def_AlgebraicGeometry_Etale_EtaleDescHeavy2
-- name    : AlgebraicGeometry_Etale_EtaleDescHeavy2
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T06:57:11.812992+00:00
-- url     : https://prove2.me/theorems/5577424d-c243-5734-b8da-a026704103fb
-- title:
--   Every étale scheme over a thickening lifts
-- statement:
--   Let $i:S_0\to S$ be a surjective closed immersion. `AlgebraicGeometry.Etale.liftObject_thickening i Y` gives, for every étale $S_0$-scheme $Y$, an étale $S$-scheme $X$ with an isomorphism $X\times_SS_0\cong Y$ over $S_0$: lift $Y$ locally (affine étale lifts of a square presentation), then glue with the transition isomorphisms.
--
--   **Formalization Note.** Companion file of `AlgebraicGeometry_Etale_EtaleDesc`: it holds the results of that file whose proofs use separately published theorems (imported as statements), so that the main file stays free of them.
-- source:
--   Stacks Project, chapter Étale Morphisms of Schemes (chapter PDF compiled 2026-07-14), Theorem 15.2 (tag 039R), proof, p. 17. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_1b.hex_db.Thm_AlgebraicGeometry_Etale_identity_of_pullback_thickening
import Definitions.hex_6d.hex_da.Def_AlgebraicGeometry_Etale_EtaleDescHeavy1

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Every étale scheme over a thickening lifts -/

open private WeilConjectures.Descent.EtaleLiftedCharts WeilConjectures.Descent.EtaleLiftedCharts.J WeilConjectures.Descent.EtaleLiftedCharts.W WeilConjectures.Descent.EtaleLiftedCharts.c WeilConjectures.Descent.EtaleLiftedCharts.c_cover WeilConjectures.Descent.EtaleLiftedCharts.c_open WeilConjectures.Descent.EtaleLiftedCharts.c_over WeilConjectures.Descent.EtaleLiftedGlueData WeilConjectures.Descent.EtaleLiftedGlueData.mk WeilConjectures.Descent.baseChange_map_comp_left WeilConjectures.Descent.gluedEtaleReduction WeilConjectures.Descent.liftedCharts_thickening WeilConjectures.Descent.pairEtale WeilConjectures.Descent.pairOpen WeilConjectures.Descent.pairOpen_self WeilConjectures.Descent.pairReduction WeilConjectures.Descent.pairReduction_open WeilConjectures.Descent.tripleEtale WeilConjectures.Descent.tripleReduction WeilConjectures.Descent.tripleReduction_open from Definitions.hex_05.hex_1b.Def_AlgebraicGeometry_Etale_EtaleDesc
open private WeilConjectures.Descent.pairTransition WeilConjectures.Descent.pairTransition_over WeilConjectures.Descent.pair_reduction_isPullback WeilConjectures.Descent.tripleTransition WeilConjectures.Descent.tripleTransitionLeft WeilConjectures.Descent.tripleTransitionLeft_fac WeilConjectures.Descent.tripleTransition_reduction from Definitions.hex_6d.hex_da.Def_AlgebraicGeometry_Etale_EtaleDescHeavy1
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

open FiniteFields.Etale

namespace WeilConjectures.Descent
open private EtaleLiftedCharts EtaleLiftedCharts.J EtaleLiftedCharts.W EtaleLiftedCharts.c EtaleLiftedCharts.c_cover EtaleLiftedCharts.c_open EtaleLiftedCharts.c_over EtaleLiftedGlueData EtaleLiftedGlueData.mk baseChange_map_comp_left gluedEtaleReduction liftedCharts_thickening pairEtale pairOpen pairOpen_self pairReduction pairReduction_open tripleEtale tripleReduction tripleReduction_open from Definitions.hex_05.hex_1b.Def_AlgebraicGeometry_Etale_EtaleDesc
open private pairTransition pairTransition_over pair_reduction_isPullback tripleTransition tripleTransitionLeft tripleTransitionLeft_fac tripleTransition_reduction from Definitions.hex_6d.hex_da.Def_AlgebraicGeometry_Etale_EtaleDescHeavy1

open scoped TensorProduct

section LiftedPairs

variable {S0 S : Scheme.{u}} (i : S0 ⟶ S)
  [closedI : IsClosedImmersion i] [surjectiveI : Surjective i]
  (Y : S0.Etale) (C : EtaleLiftedCharts i Y)

private theorem pairTransition_self (j : (EtaleLiftedCharts.J C)) :
    (pairTransition i Y C j j).val.hom.left = 𝟙 _ := by
  let openPair : IsOpenImmersion (pairReduction i Y C j j) :=
    pairReduction_open i Y C j j
  have he : (smallEtaleBaseChange i).map (pairTransition i Y C j j).val.hom =
      𝟙 ((smallEtaleBaseChange i).obj (pairEtale i Y C j j)) := by
    apply CategoryTheory.MorphismProperty.Over.Hom.ext
    apply (cancel_mono (pairReduction i Y C j j)).mp
    exact (pairTransition i Y C j j).property.trans (Category.id_comp _).symm
  have h := AlgebraicGeometry.Etale.identity_of_pullback_thickening i
    (pairTransition i Y C j j).val.hom he
  exact congrArg (fun a => a.left) h

private theorem tripleTransition_cocycle (j k l : (EtaleLiftedCharts.J C)) :
    tripleTransitionLeft i Y C j k l ≫ tripleTransitionLeft i Y C k l j ≫
      tripleTransitionLeft i Y C l j k = 𝟙 _ := by
  let openTriple : IsOpenImmersion (tripleReduction i Y C j k l) :=
    tripleReduction_open i Y C j k l
  have ha : (smallEtaleBaseChange i).map (tripleTransition i Y C j k l ≫
      tripleTransition i Y C k l j ≫ tripleTransition i Y C l j k) =
      𝟙 ((smallEtaleBaseChange i).obj (tripleEtale i Y C j k l)) := by
    apply CategoryTheory.MorphismProperty.Over.Hom.ext
    apply (cancel_mono (tripleReduction i Y C j k l)).mp
    rw [baseChange_map_comp_left, baseChange_map_comp_left]
    simp only [Category.assoc]
    rw [tripleTransition_reduction i Y C l j k, tripleTransition_reduction i Y C k l j,
      tripleTransition_reduction i Y C j k l]
    exact (Category.id_comp _).symm
  have h := AlgebraicGeometry.Etale.identity_of_pullback_thickening i _ ha
  exact congrArg (fun b => b.left) h

private theorem fixedOverlapTripleLaws :
    ∃ (t' : ∀ j k l : (EtaleLiftedCharts.J C),
        pullback (pairOpen i Y C j k).ι (pairOpen i Y C j l).ι ⟶
          pullback (pairOpen i Y C k l).ι (pairOpen i Y C k j).ι),
      (∀ j k l, t' j k l ≫ pullback.snd _ _ =
        pullback.fst _ _ ≫ (pairTransition i Y C j k).val.hom.left) ∧
      (∀ j k l, t' j k l ≫ t' k l j ≫ t' l j k = 𝟙 _) :=
  ⟨tripleTransitionLeft i Y C, tripleTransitionLeft_fac i Y C,
    tripleTransition_cocycle i Y C⟩

end LiftedPairs

private theorem liftedOverlapGlueData_thickening
    {S0 S : Scheme.{u}} (i : S0 ⟶ S)
    [closedI : IsClosedImmersion i] [surjectiveI : Surjective i]
    (Y : S0.Etale) (C : EtaleLiftedCharts i Y) :
    Nonempty (EtaleLiftedGlueData i Y) := by
  classical
  obtain ⟨t', ht', hcocycle⟩ := fixedOverlapTripleLaws i Y C
  let D : Scheme.GlueData.{u} :=
    { J := (EtaleLiftedCharts.J C)
      U j := ((EtaleLiftedCharts.W C) j).left
      V jk := (pairOpen i Y C jk.1 jk.2).toScheme
      f j k := (pairOpen i Y C j k).ι
      f_id j := by
        rw [pairOpen_self i Y C j]
        exact (Scheme.topIso ((EtaleLiftedCharts.W C) j).left).isIso_hom
      t j k := (pairTransition i Y C j k).val.hom.left
      t_id := pairTransition_self i Y C
      t' := t'
      t_fac := ht'
      cocycle := hcocycle
      f_open j k := inferInstance }
  refine ⟨(EtaleLiftedGlueData.mk (D) (fun j => ((EtaleLiftedCharts.W C) j).hom) (fun j => ((EtaleLiftedCharts.W C) j).prop) (fun j k => (pairTransition_over i Y C j k).symm) ((EtaleLiftedCharts.c C)) ((EtaleLiftedCharts.c_over C)) ((EtaleLiftedCharts.c_open C)) ((EtaleLiftedCharts.c_cover C)) (pair_reduction_isPullback i Y C))⟩

end WeilConjectures.Descent

/-- Every étale scheme over `S₀` is the base change of an étale scheme over `S`. -/
def AlgebraicGeometry.Etale.liftObject_thickening
    {S0 S : Scheme.{u}} (i : S0 ⟶ S) [IsClosedImmersion i] [Surjective i]
    (Y : S0.Etale) :
    Σ X : S.Etale, (smallEtaleBaseChange i).obj X ≅ Y := by
  classical
  exact WeilConjectures.Descent.gluedEtaleReduction i Y
    (Classical.choice (WeilConjectures.Descent.liftedOverlapGlueData_thickening i Y
      (Classical.choice (WeilConjectures.Descent.liftedCharts_thickening i Y))))


