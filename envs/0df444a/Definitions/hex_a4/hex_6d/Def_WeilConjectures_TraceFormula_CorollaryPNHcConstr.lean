-- Prove2me | Definitions.hex_a4.hex_6d.Def_WeilConjectures_TraceFormula_CorollaryPNHcConstr
-- name    : WeilConjectures_TraceFormula_CorollaryPNHcConstr
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T18:23:52.53726+00:00
-- url     : https://prove2.me/theorems/a46dfce8-379d-55bd-b34f-3194e3d2084e
-- title:
--   Constructible stratification of an extension by zero
-- statement:
--   Let $j:U\to X$ be an open immersion with $X$ quasi-separated and $U$ quasi-compact.
--   - `isEmpty_pullback_complι`: $U$ does not meet the closed complement of $j(U)$;
--   - `isRetrocompact_range`: $j(U)$ is retrocompact;
--   - `shriekStrat S`: a constructible étale stratification $S$ of $U$ extends to one of $X$ by adding the complement of $j(U)$ as a stratum.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_44.hex_fe.Def_WeilConjectures_TraceFormula_FinitenessDevissageMidIso

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Constructible stratification of an extension by zero -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Topology

namespace WeilConjectures.TraceFormula.ModEll.PNHc

open WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

universe u

variable {X U : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j]

/-- An open immersion does not meet the complement of its image. Registered as an instance. -/
instance isEmpty_pullback_complι : IsEmpty ↑(pullback j (complι j.opensRange)) := by
  refine ⟨fun p ↦ ?_⟩
  have h₁ : complι j.opensRange (pullback.snd j (complι j.opensRange) p) ∈
      ((j.opensRange : X.Opens) : Set X)ᶜ := by
    rw [← range_complι j.opensRange]; exact ⟨_, rfl⟩
  apply h₁
  rw [← Scheme.Hom.comp_apply, ← pullback.condition, Scheme.Hom.comp_apply]
  exact ⟨_, rfl⟩

variable [QuasiSeparatedSpace X] [CompactSpace U]

lemma isRetrocompact_range : IsRetrocompact (Set.range j) := by
  have hc : IsCompact (Set.range j) := isCompact_range j.continuous
  exact hc.isRetrocompact j.isOpenEmbedding.isOpen_range

/-- The stratification of `X` obtained from one of `U` by adding the complement of `j(U)`. -/
def shriekStrat (S : ConstructibleEtaleStratification U) : ConstructibleEtaleStratification X where
  ι := Option S.ι
  stratum o := o.elim (complScheme j.opensRange) S.stratum
  map o := match o with
    | none => complι j.opensRange
    | some i => S.map i ≫ j
  map_isImmersion o := by
    rcases o with _ | i <;> dsimp <;> infer_instance
  range_constructible' o := by
    have hc : IsConstructible (Set.range j) :=
      (isRetrocompact_range j).isConstructible j.isOpenEmbedding.isOpen_range
    rcases o with _ | i
    · change IsConstructible (Set.range (complι j.opensRange))
      rw [range_complι]
      exact hc.compl
    · change IsConstructible (Set.range (S.map i ≫ j))
      rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp]
      exact (S.range_constructible i).image_of_isOpenEmbedding j.isOpenEmbedding
        (isRetrocompact_range j)
  pairwise_disjoint' := by
    have hr : Set.range (complι j.opensRange) = (Set.range j)ᶜ := by
      rw [range_complι]; rfl
    rintro (_ | a) (_ | b) hab
    · exact absurd rfl hab
    · change Disjoint (Set.range (complι j.opensRange)) (Set.range (S.map b ≫ j))
      simp only [hr, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp]
      exact disjoint_compl_left.mono_right (Set.image_subset_range _ _)
    · change Disjoint (Set.range (S.map a ≫ j)) (Set.range (complι j.opensRange))
      simp only [hr, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp]
      exact disjoint_compl_right.mono_left (Set.image_subset_range _ _)
    · change Disjoint (Set.range (S.map a ≫ j)) (Set.range (S.map b ≫ j))
      have hab' : a ≠ b := fun h ↦ hab (by rw [h])
      simp only [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp]
      exact (S.pairwise_disjoint hab').image j.isOpenEmbedding.injective.injOn
        (Set.subset_univ _) (Set.subset_univ _)
  iUnion_range' := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    by_cases hx : x ∈ Set.range j
    · obtain ⟨y, rfl⟩ := hx
      have hy : y ∈ ⋃ i, Set.range (S.map i) := by rw [S.iUnion_range]; exact Set.mem_univ _
      obtain ⟨i, z, hz⟩ := Set.mem_iUnion.mp hy
      refine ⟨some i, ?_⟩
      change j y ∈ Set.range (S.map i ≫ j)
      exact ⟨z, by rw [Scheme.Hom.comp_apply, hz]⟩
    · refine ⟨none, ?_⟩
      change x ∈ Set.range (complι j.opensRange)
      rw [range_complι]
      exact hx

end WeilConjectures.TraceFormula.ModEll.PNHc


