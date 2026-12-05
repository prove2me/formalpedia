-- Prove2me | Definitions.hex_47.hex_aa.Def_WeilConjectures_Etale_QcqsFilteredColimit
-- name    : WeilConjectures_Etale_QcqsFilteredColimit
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T04:56:36.987145+00:00
-- url     : https://prove2.me/theorems/47aaaeb2-325e-5264-9d3d-65aafab84217
-- title:
--   Finite affine refinements of étale coverings and filtered colimits of sections
-- statement:
--   For a scheme $X$ (universe $u$): every covering sieve of an étale object $U$ contains, near each point, a morphism from an affine étale object; for $U$ quasi-compact it is refined by finitely many affine étale objects covering $U$; for $U$ quasi-compact quasi-separated by a finite covering family of such objects; such objects are stable under fibre products. Hence sections over quasi-compact quasi-separated étale objects preserve filtered colimits of abelian sheaves (`preservesColimit_sections_etale`).
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Section 51 (tag 03Q4): sections of a filtered colimit of sheaves over a quasi-compact object, p. 74. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_c0.hex_af.Def_WeilConjectures_Etale_EtaleQcqs
import Definitions.hex_9e.hex_e9.Def_WeilConjectures_Etale_FilteredColimitSections
import Definitions.hex_e2.hex_4e.Def_WeilConjectures_Etale_FinitePushforwardStalk

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Finite affine refinements of étale coverings and filtered colimits of sections -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

namespace WeilConjectures.Etale.FilteredColim

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

universe u

open WeilConjectures.Etale.ProLim (etale_left)

variable {X : Scheme.{u}}

lemma exists_affine_arrow {U : X.Etale} {S : Sieve U} (hS : S ∈ Scheme.smallEtaleTopology X U)
    (x : U.left) : ∃ (W : X.Etale) (f : W ⟶ U), IsAffine W.left ∧ S.arrows f ∧
      x ∈ Set.range f.left := by
  obtain ⟨𝒰, h𝒰, hP, hle⟩ := (Scheme.mem_smallGrothendieckTopology _ _).1 hS
  obtain ⟨j, y, rfl⟩ := 𝒰.exists_eq x
  obtain ⟨R, ι, hι, ⟨r, hr⟩, -⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (U := ⊤) (x := y) trivial
  let W : X.Etale := @Scheme.Etale.mk _ _ (ι ≫ (𝒰.X j ↘ X))
    (MorphismProperty.comp_mem (@Etale) _ _ inferInstance (hP j))
  let g : W ⟶ (𝒰.X j).asOverProp X (hP j) := MorphismProperty.Over.homMk ι rfl trivial
  have hmem := hle _ _ (Presieve.ofArrows.mk j)
  refine ⟨W, g ≫ (𝒰.f j).asOverProp X, inferInstanceAs (IsAffine (Spec R)),
    S.downward_closed hmem g, ⟨r, ?_⟩⟩
  change (𝒰.f j) (ι r) = 𝒰.f j y
  rw [hr]

theorem exists_affine_refinement {U : X.Etale} [CompactSpace U.left] {S : Sieve U}
    (hS : S ∈ Scheme.smallEtaleTopology X U) :
    ∃ (ι : Type u) (_ : Finite ι) (W : ι → X.Etale) (f : ∀ α, W α ⟶ U),
      (∀ α, IsAffine (W α).left) ∧ (∀ α, S.arrows (f α)) ∧
        ∀ x, ∃ α, x ∈ Set.range (f α).left := by
  choose W f hW hfS hx using exists_affine_arrow hS
  have hopen : ∀ x, IsOpen (Set.range (f x).left) := fun x ↦ by
    have := etale_left (f x)
    exact (f x).left.isOpenMap.isOpen_range
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover _ hopen
    (fun x _ ↦ Set.mem_iUnion.2 ⟨x, hx x⟩)
  refine ⟨t, inferInstance, fun α ↦ W α, fun α ↦ f α, fun α ↦ hW α, fun α ↦ hfS α, fun y ↦ ?_⟩
  obtain ⟨α, hα, hy⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ y))
  exact ⟨⟨α, hα⟩, hy⟩

lemma qcqs_refinement (U : X.Etale) (hU : qcqsProp X U) (S : Sieve U)
    (hS : S ∈ Scheme.smallEtaleTopology X U) :
    ∃ (ι : Type u) (_ : Finite ι) (W : ι → X.Etale) (f : ∀ α, W α ⟶ U),
      (∀ α, qcqsProp X (W α)) ∧ (∀ α, S.arrows (f α)) ∧
        Sieve.ofArrows W f ∈ Scheme.smallEtaleTopology X U := by
  have := hU.1
  obtain ⟨ι, hι, W, f, hW, hfS, hsurj⟩ := exists_affine_refinement hS
  refine ⟨ι, hι, W, f, fun α ↦ ⟨inferInstance, inferInstance⟩, hfS, ?_⟩
  exact (Scheme.ofArrows_mem_smallEtaleTopology_iff f).2
    (Set.eq_univ_of_forall fun x ↦ Set.mem_iUnion.2 (hsurj x))

lemma qcqs_pullback_etale {A B D : X.Etale} (f : A ⟶ D) (g : B ⟶ D) (hA : qcqsProp X A)
    (hB : qcqsProp X B) (hD : qcqsProp X D) : qcqsProp X (pullback f g) :=
  (qcqsProp X).prop_limit (cospan f g) fun j ↦ match j with
    | none => hD
    | some WalkingPair.left => hA
    | some WalkingPair.right => hB

variable {K : Type u} [SmallCategory K] [IsFiltered K]
  (G : K ⥤ Sheaf (Scheme.smallEtaleTopology X) AddCommGrpCat.{u + 1})

theorem preservesColimit_sections_etale (U : X.Etale) [CompactSpace U.left]
    [QuasiSeparatedSpace U.left] :
    PreservesColimit G ((sheafSections (Scheme.smallEtaleTopology X) AddCommGrpCat.{u + 1}).obj
      (op U)) :=
  preservesColimit_sections_of_finite G (qcqsProp X) qcqs_refinement
    (fun f g hA hB hD ↦ qcqs_pullback_etale f g hA hB hD) ⟨inferInstance, inferInstance⟩

end WeilConjectures.Etale.FilteredColim


