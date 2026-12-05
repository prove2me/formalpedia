-- Prove2me | Definitions.hex_f0.hex_32.Def_WeilConjectures_TraceFormula_FinitenessCoverMono
-- name    : WeilConjectures_TraceFormula_FinitenessCoverMono
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T14:56:21.348469+00:00
-- url     : https://prove2.me/theorems/f032d240-052d-58b2-950b-c6314e3acbbc
-- title:
--   The unit of pullback–pushforward along an étale surjection is a monomorphism
-- statement:
--   Let $\pi:U'\to U$ be étale and surjective and $L$ an abelian sheaf on $U_{\mathrm{et}}$. The unit $L\to\pi_*\pi^*L$ is a monomorphism: through the description of $\pi^*$ as restriction along the étale site of $U'$, its components are restriction maps of $L$ along the étale coverings $W\times_UU'\to W$, which are injective. In particular this holds for $\pi$ finite étale surjective.
-- source:
--   Stacks Project, Lemma 0BAL (end of proof), as cited in the source file; not checked in the PDF in this pass. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.AlgebraicGeometry.Sites.Proetale
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import Mathlib.CategoryTheory.Adjunction.CompositionIso
import Mathlib.CategoryTheory.Sites.Pullback
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_5f.hex_cd.Def_FiniteFields_Etale_CohomologyComplement
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_cf.hex_4b.Def_FiniteFields_Etale_FunctorialityIdentity
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_28.hex_6e.Def_FiniteFields_Etale_SitesComplement
import Definitions.hex_74.hex_0d.Def_WeilConjectures_Etale_FreeSheaf
import Definitions.hex_0c.hex_a3.Def_WeilConjectures_Etale_LowerShriek
import Definitions.hex_76.hex_31.Def_WeilConjectures_Etale_SheafLocalCriteria
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The unit of pullback–pushforward along an étale surjection is a monomorphism -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

universe u

variable {U U' : Scheme.{u}} (π : U' ⟶ U) [AlgebraicGeometry.Etale π]

lemma unit_restrAdj_app (L : SmallEtaleAbelianSheaf U) (W : U.Etale) :
    ((restrAdj π).unit.app L).hom.app (op W) =
      L.obj.map ((etaleMapAdj π).counit.app W).op :=
  rfl

lemma counit_etaleMapAdj_left (W : U.Etale) :
    ((etaleMapAdj π).counit.app W).left = pullback.fst W.hom π :=
  rfl

theorem injective_unit_restrAdj_app (hπ : Surjective π) (L : SmallEtaleAbelianSheaf U)
    (W : U.Etale) : Function.Injective (((restrAdj π).unit.app L).hom.app (op W)) := by
  intro x y hxy
  rw [unit_restrAdj_app] at hxy
  have hsurj : Surjective (pullback.fst W.hom π) :=
    MorphismProperty.pullback_fst (P := @Surjective) _ _ hπ
  let f : (fun _ : PUnit.{1} ↦ (etaleMap π).obj ((smallEtaleBaseChange π).obj W)) ⟨⟩ ⟶ W :=
    (etaleMapAdj π).counit.app W
  have hcov : Sieve.ofArrows _ (fun _ : PUnit.{1} ↦ f) ∈ smallEtaleSiteTopology U W := by
    refine (Scheme.ofArrows_mem_smallEtaleTopology_iff (fun _ : PUnit.{1} ↦ f)).2 ?_
    refine Set.eq_univ_of_forall fun w ↦ Set.mem_iUnion.2 ⟨⟨⟩, ?_⟩
    rw [show f.left = pullback.fst W.hom π from rfl]
    exact hsurj.surj w
  refine eq_of_locally L _ hcov x y ?_
  rintro Y g ⟨Z, a, _, ⟨⟨⟩⟩, rfl⟩
  rw [op_comp, Functor.map_comp, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
  exact congrArg _ hxy

theorem mono_unit_restrAdj (hπ : Surjective π) (L : SmallEtaleAbelianSheaf U) :
    Mono ((restrAdj π).unit.app L) :=
  mono_of_injective _ fun W ↦ injective_unit_restrAdj_app π hπ L W

theorem mono_unit_of_etale_surjective (hπ : Surjective π) (L : SmallEtaleAbelianSheaf U) :
    Mono ((smallEtalePullbackPushforwardAdjunction π).unit.app L) := by
  have h := Adjunction.unit_leftAdjointUniq_hom_app (restrAdj π)
    (smallEtalePullbackPushforwardAdjunction π) L
  have : Mono ((restrAdj π).unit.app L) := mono_unit_restrAdj π hπ L
  rw [← h]
  infer_instance

end WeilConjectures.TraceFormula.Finiteness

namespace WeilConjectures.TraceFormula.Finiteness

theorem mono_unit_pushforward_pullback {U U' : Scheme.{0}} (π : U' ⟶ U) [IsFinite π]
    [AlgebraicGeometry.Etale π] (hπ : Surjective π) (L : SmallEtaleAbelianSheaf U) :
    Mono ((smallEtalePullbackPushforwardAdjunction π).unit.app L) :=
  mono_unit_of_etale_surjective π hπ L

end WeilConjectures.TraceFormula.Finiteness


