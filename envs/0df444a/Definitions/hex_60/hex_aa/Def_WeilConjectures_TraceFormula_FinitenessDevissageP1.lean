-- Prove2me | Definitions.hex_60.hex_aa.Def_WeilConjectures_TraceFormula_FinitenessDevissageP1
-- name    : WeilConjectures_TraceFormula_FinitenessDevissageP1
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T14:47:27.557157+00:00
-- url     : https://prove2.me/theorems/60aaf667-7936-511f-831f-0bfb5dc89536
-- title:
--   The projective line over a ring is smooth of relative dimension one and geometrically integral
-- statement:
--   For a commutative ring $B$, the structure map $\mathbb P^1_B\to\operatorname{Spec}B$ (`P1.π`, from `ProjectiveLine`) is smooth of relative dimension $1$ (its two charts are affine lines, $B[t]$ being standard smooth of relative dimension $1$) and geometrically integral; for a field $K$, $\mathbb P^1_K$ is reduced, irreducible and integral (instances). Every point lies in one of the two charts.
-- source:
--   Auxiliary material of this formalization (algebraic geometry), with no single counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_b4.hex_a5.Def_WeilConjectures_Etale_ProjLineCharts
import Definitions.hex_7f.hex_82.Def_WeilConjectures_ProjectiveLine
import Theorems.hex_57.hex_49.Thm_MvPolynomial_isStandardSmoothOfRelativeDimension_natCard

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The projective line over a ring is smooth of relative dimension one and geometrically integral -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.ProjLine

set_option backward.isDefEq.respectTransparency.types false

universe u

theorem isStandardSmoothOfRelativeDimension_polynomial (B : Type u) [CommRing B] :
    Algebra.IsStandardSmoothOfRelativeDimension 1 B (Polynomial B) := by
  have h := MvPolynomial.isStandardSmoothOfRelativeDimension_natCard B PUnit.{1}
  rw [Nat.card_unique] at h
  exact Algebra.IsStandardSmoothOfRelativeDimension.of_algEquiv (n := 1)
    (e := MvPolynomial.uniqueAlgEquiv B PUnit.{1})

theorem smoothOfRelativeDimension_SpecMap_C (B : Type u) [CommRing B] :
    SmoothOfRelativeDimension 1
      (Spec.map (CommRingCat.ofHom (Polynomial.C : B →+* Polynomial B))) := by
  rw [HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension 1)]
  refine RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _ ?_
  have := isStandardSmoothOfRelativeDimension_polynomial B
  exact (RingHom.isStandardSmoothOfRelativeDimension_algebraMap 1).mpr this

theorem smoothOfRelativeDimension_ι_P1_π_aux {B : Type u} [CommRing B] (V : (P1 B).Opens)
    (g : Spec (.of (Polynomial B)) ⟶ P1 B) [IsOpenImmersion g] (hV : V = g.opensRange)
    (hg : g ≫ P1.π B = Spec.map (CommRingCat.ofHom (Polynomial.C : B →+* Polynomial B))) :
    SmoothOfRelativeDimension 1 (V.ι ≫ P1.π B) := by
  have hC := smoothOfRelativeDimension_SpecMap_C B
  subst hV
  have hr : Set.range g.opensRange.ι = Set.range g := by rw [Scheme.Opens.range_ι]; rfl
  rw [← IsOpenImmersion.isoOfRangeEq_hom_fac g.opensRange.ι g hr, Category.assoc,
    MorphismProperty.cancel_left_of_respectsIso (@SmoothOfRelativeDimension 1), hg]
  exact hC

/-- `ℙ¹_B → Spec B` is smooth of relative dimension `1`. -/
instance smoothOfRelativeDimension_P1_π (B : Type u) [CommRing B] :
    SmoothOfRelativeDimension 1 (P1.π B) := by
  let U : Fin 2 → (P1 B).Opens := ![(P1.ιU B).opensRange, (P1.ιV B).opensRange]
  refine IsZariskiLocalAtSource.of_iSup_eq_top U ?_ fun j ↦ ?_
  · rw [eq_top_iff]
    intro x _
    rcases P1.mem_range B x with h | h
    · exact TopologicalSpace.Opens.mem_iSup.mpr ⟨0, h⟩
    · exact TopologicalSpace.Opens.mem_iSup.mpr ⟨1, h⟩
  · match j with
    | 0 => exact smoothOfRelativeDimension_ι_P1_π_aux (U 0) (P1.ιU B) rfl (P1.ιU_π B)
    | 1 => exact smoothOfRelativeDimension_ι_P1_π_aux (U 1) (P1.ιV B) rfl (P1.ιV_π B)

section Field

variable (K : Type u) [CommRing K] [IsDomain K]

/-- `ℙ¹_K` is reduced. -/
instance isReduced_P1 : IsReduced (P1 K) := by
  have : ∀ x : P1 K, _root_.IsReduced ((P1 K).presheaf.stalk x) := by
    intro x
    rcases P1.mem_range K x with ⟨y, rfl⟩ | ⟨y, rfl⟩
    · exact isReduced_of_injective ((P1.ιU K).stalkMap y).hom
        (ConcreteCategory.injective_of_mono_of_preservesPullback _)
    · exact isReduced_of_injective ((P1.ιV K).stalkMap y).hom
        (ConcreteCategory.injective_of_mono_of_preservesPullback _)
  exact isReduced_of_isReduced_stalk _

lemma exists_mem_range_ιU_ιV : ∃ x : P1 K, x ∈ Set.range (P1.ιU K) ∧ x ∈ Set.range (P1.ιV K) := by
  have : IsDomain (LaurentRing K) :=
    IsLocalization.isDomain_localization
      (powers_le_nonZeroDivisors_of_noZeroDivisors Polynomial.X_ne_zero)
  obtain ⟨z⟩ : Nonempty (Spec (.of (LaurentRing K))) := inferInstance
  let w := (P1.interIso K).inv z
  exact ⟨P1.ιU K (pullback.fst (P1.ιU K) (P1.ιV K) w), ⟨_, rfl⟩,
    ⟨pullback.snd (P1.ιU K) (P1.ιV K) w, by
    rw [← Scheme.Hom.comp_apply, ← pullback.condition, Scheme.Hom.comp_apply]⟩⟩

/-- `ℙ¹_K` is irreducible. -/
instance irreducibleSpace_P1 : IrreducibleSpace (P1 K) := by
  have hU : IsIrreducible (Set.range (P1.ιU K)) := by
    rw [← Set.image_univ]
    exact (IrreducibleSpace.isIrreducible_univ _).image _ (P1.ιU K).continuous.continuousOn
  have hV : IsIrreducible (Set.range (P1.ιV K)) := by
    rw [← Set.image_univ]
    exact (IrreducibleSpace.isIrreducible_univ _).image _ (P1.ιV K).continuous.continuousOn
  obtain ⟨x, hxU, hxV⟩ := exists_mem_range_ιU_ιV K
  have hd : closure (Set.range (P1.ιU K)) = Set.univ := by
    refine Set.eq_univ_of_forall fun y ↦ ?_
    rcases P1.mem_range K y with h | h
    · exact subset_closure h
    · have := subset_closure_inter_of_isPreirreducible_of_isOpen hV.2
        (P1.ιU K).isOpenEmbedding.isOpen_range ⟨x, hxV, hxU⟩ h
      exact closure_mono Set.inter_subset_right this
  rw [irreducibleSpace_def]
  have := hU.closure
  rwa [hd] at this

/-- `ℙ¹_K` is integral. -/
instance isIntegral_P1 : AlgebraicGeometry.IsIntegral (P1 K) :=
  isIntegral_of_irreducibleSpace_of_isReduced _

end Field

/-- `ℙ¹_B → Spec B` is geometrically integral. -/
instance geometricallyIntegral_P1_π (B : Type u) [CommRing B] :
    GeometricallyIntegral (P1.π B) := by
  rw [geometricallyIntegral_iff, geometrically_iff_of_commRing]
  intro K _ _ Y fst snd h
  have e : Y ≅ P1 K := h.isoIsPullback _ _ (P1.isPullback_bcMap B K)
  obtain ⟨x⟩ : Nonempty (P1 K) := inferInstance
  have : Nonempty Y := ⟨e.inv x⟩
  exact isIntegral_of_isOpenImmersion e.hom

end WeilConjectures.TraceFormula.Finiteness


