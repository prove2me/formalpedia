-- Prove2me | Definitions.hex_fc.hex_44.Def_WeilConjectures_Etale_OpenImmersion
-- name    : WeilConjectures_Etale_OpenImmersion
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-26T05:38:35.505855+00:00
-- url     : https://prove2.me/theorems/fc44fae7-f51d-5633-a9e2-359f5768be19
-- title:
--   Restriction after pushforward or extension by zero along an open immersion
-- statement:
--   Let $j\colon U\to X$ be an étale monomorphism of schemes (for instance an open immersion). Then for abelian étale sheaves:
--
--   - the unit of the adjunction between $j_\sharp$ and base change along $j$ is an isomorphism;
--   - the counit $j^*j_*\to\mathrm{id}$ is an isomorphism;
--   - the unit $\mathrm{id}\to j^*j_!$ is an isomorphism, so $j_!$ is fully faithful.
--
--   These are registered as instances.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 70.4 (tag 0F70), p. 114. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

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
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_0c.hex_a3.Def_WeilConjectures_Etale_LowerShriek
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Restriction after pushforward or extension by zero along an open immersion -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.Etale

universe u

set_option backward.isDefEq.respectTransparency.types false

section General

variable {C D : Type*} [Category* C] [Category* D] {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G)
  (E : Type*) [Category* E] (J : GrothendieckTopology C) (K : GrothendieckTopology D)
  [F.IsContinuous J K] [G.IsContinuous K J]

lemma isIso_sheafPushforwardContinuous_counit [IsIso adj.unit] :
    IsIso (adj.sheafPushforwardContinuous (E := E) J K).counit := by
  have : ∀ P : Sheaf J E, IsIso ((adj.sheafPushforwardContinuous (E := E) J K).counit.app P) := by
    intro P
    have : IsIso ((sheafToPresheaf J E).map
        ((adj.sheafPushforwardContinuous (E := E) J K).counit.app P)) := by
      change IsIso ((adj.op.whiskerLeft E).counit.app P.obj)
      have : IsIso adj.op.counit := by
        change IsIso (NatTrans.op adj.unit)
        infer_instance
      dsimp [Adjunction.whiskerLeft]
      infer_instance
    exact isIso_of_reflects_iso _ (sheafToPresheaf J E)
  exact NatIso.isIso_of_isIso_app _

end General

variable {U X : Scheme.{u}} (j : U ⟶ X) [Etale j] [Mono j]

omit [Etale j] in
lemma isIso_lift_id_of_mono {A : Scheme.{u}} (a : A ⟶ U) :
    IsIso (pullback.lift (𝟙 A) a (by simp) : A ⟶ pullback (a ≫ j) j) := by
  refine ⟨pullback.fst _ _, pullback.lift_fst _ _ _, ?_⟩
  apply pullback.hom_ext
  · rw [Category.assoc, pullback.lift_fst, Category.comp_id, Category.id_comp]
  · rw [Category.assoc, pullback.lift_snd, Category.id_comp, ← cancel_mono j, Category.assoc,
      ← pullback.condition]

/-- For an étale monomorphism `j`, the unit of the adjunction between `j_♯` and base change along `j` is an isomorphism. -/
instance isIso_etaleMapAdj_unit : IsIso (etaleMapAdj j).unit := by
  have : ∀ W : SmallEtaleSite U, IsIso ((etaleMapAdj j).unit.app W) := by
    intro W
    have hl : IsIso ((etaleMapAdj j).unit.app W).left := by
      exact isIso_lift_id_of_mono j W.hom
    have : IsIso ((Scheme.Etale.forget U ⋙ CategoryTheory.Over.forget U).map
      ((etaleMapAdj j).unit.app W)) := hl
    exact isIso_of_reflects_iso _ (Scheme.Etale.forget U ⋙ CategoryTheory.Over.forget U)
  exact NatIso.isIso_of_isIso_app _

/-- For an étale monomorphism `j`, the counit `j^* j_* ⟶ 𝟭` is an isomorphism. -/
instance isIso_restrAdj_counit : IsIso (restrAdj j).counit :=
  isIso_sheafPushforwardContinuous_counit (etaleMapAdj j) _ _ _

/-- For an étale monomorphism `j`, the unit `𝟭 ⟶ j^* j_!` is an isomorphism. -/
instance isIso_shriekAdj_unit : IsIso (shriekAdj j).unit :=
  (shriekTriple j).isIso_unit_iff_isIso_counit.2 (isIso_restrAdj_counit j)

end WeilConjectures.Etale


