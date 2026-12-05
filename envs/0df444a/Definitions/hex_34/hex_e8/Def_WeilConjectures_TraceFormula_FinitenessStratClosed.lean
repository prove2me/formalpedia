-- Prove2me | Definitions.hex_34.hex_e8.Def_WeilConjectures_TraceFormula_FinitenessStratClosed
-- name    : WeilConjectures_TraceFormula_FinitenessStratClosed
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T07:08:17.914771+00:00
-- url     : https://prove2.me/theorems/34e86bf4-d5b1-5c98-bd56-3ead82a58ac7
-- title:
--   Finite étale divisors of the projective line from monic separable polynomials
-- statement:
--   For $g\in B[X]$ monic: `rootι B g` embeds $\operatorname{Spec}B[X]/(g)$ into $\mathbb P^1_B$ and `infι B` embeds the section at infinity; both are closed immersions, disjoint, finite over $B$, and étale when $g$ is separable; every other point lies in $D(g)$ of the affine chart. Also: $B[X]/(g)$ is finite, and étale for $g$ separable.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_21.hex_f1.Def_FiniteFields_Etale_ConstructibleSerreComplement
import Definitions.hex_f4.hex_28.Def_WeilConjectures_Coherent_P1Charts
import Definitions.hex_96.hex_0c.Def_WeilConjectures_Etale_Excision
import Definitions.hex_48.hex_de.Def_WeilConjectures_TraceFormula_FinitenessStratCoprod
import Definitions.hex_a2.hex_e8.Def_WeilConjectures_TraceFormula_FinitenessStratGeneric

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Finite étale divisors of the projective line from monic separable polynomials -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Polynomial

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.ProjLine WeilConjectures.Etale WeilConjectures.P1Coherent WeilConjectures.P1Coherent.P1Open

open CommRingCat (ofHom)

universe u

set_option backward.isDefEq.respectTransparency.types false

theorem isFiniteLocallyConstant_pullback_pullback {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    {F : SmallEtaleAbelianSheaf Z} (h : IsFiniteLocallyConstant ((smallEtalePullback (f ≫ g)).obj F)) :
    IsFiniteLocallyConstant ((smallEtalePullback f).obj ((smallEtalePullback g).obj F)) :=
  (isFiniteLocallyConstant_iso ((smallEtalePullbackComp f g).app F)).mp h

section algebra

variable {B : Type u} [CommRing B]

theorem algebraEtale_adjoinRoot {g : B[X]} (hg : g.Monic) (hsep : IsCoprime g (derivative g)) :
    Algebra.Etale B (AdjoinRoot g) := by
  obtain ⟨a, b, hab⟩ := hsep
  let P : StandardEtalePair B := ⟨g, hg, 1, b, a, 1, by rw [one_pow]; linear_combination hab⟩
  have hu : IsUnit (AdjoinRoot.mk P.f P.g) := by simp [P]
  let e : P.Ring ≃ₐ[B] AdjoinRoot g :=
    P.equivAwayAdjoinRoot.trans
      (((IsLocalization.atUnit (AdjoinRoot g) (Localization.Away (AdjoinRoot.mk P.f P.g))
        (AdjoinRoot.mk P.f P.g) hu).symm).restrictScalars B)
  exact Algebra.Etale.of_equiv e

theorem moduleFinite_adjoinRoot {g : B[X]} (hg : g.Monic) : Module.Finite B (AdjoinRoot g) :=
  (AdjoinRoot.powerBasis' hg).finite

end algebra

section geometry

attribute [local instance] ULift.algebra'

variable (B : Type u) [CommRing B]

/-- The closed subscheme `Spec B[X]/(g)` of `ℙ¹_B`. -/
def rootι (g : B[X]) : Spec (.of (AdjoinRoot g)) ⟶ P1 B :=
  Spec.map (ofHom (AdjoinRoot.mk g)) ≫ P1.ιU B

/-- The section at infinity `Spec B ⟶ ℙ¹_B`. -/
def infι : Spec (.of B) ⟶ P1 B :=
  Spec.map (ofHom (Polynomial.evalRingHom (0 : B))) ≫ P1.ιV B

theorem rootι_π (g : B[X]) :
    rootι B g ≫ P1.π B = Spec.map (ofHom (algebraMap B (AdjoinRoot g))) := by
  rw [rootι, Category.assoc, P1.ιU_π, ← Spec.map_comp]
  rfl

theorem infι_π : infι B ≫ P1.π B = 𝟙 _ := by
  rw [infι, Category.assoc, P1.ιV_π, ← Spec.map_comp, ← Spec.map_id]
  congr 1
  ext b
  simp

/-- `rootι B g` is an immersion. Registered as an instance. -/
instance instIsImmersionRootiota (g : B[X]) : IsImmersion (rootι B g) := by
  have : IsClosedImmersion (Spec.map (ofHom (AdjoinRoot.mk g))) :=
    IsClosedImmersion.spec_of_surjective _ (AdjoinRoot.mk_surjective)
  unfold rootι; infer_instance

/-- `infι B` is an immersion. Registered as an instance. -/
instance instIsImmersionInfiota : IsImmersion (infι B) := by
  have : IsClosedImmersion (Spec.map (ofHom (Polynomial.evalRingHom (0 : B)))) :=
    IsClosedImmersion.spec_of_surjective _ (fun b ↦ ⟨C b, by simp⟩)
  unfold infι; infer_instance

theorem isFinite_rootι_π {g : B[X]} (hg : g.Monic) : IsFinite (rootι B g ≫ P1.π B) := by
  rw [rootι_π, IsFinite.SpecMap_iff]
  have := moduleFinite_adjoinRoot hg
  exact RingHom.finite_algebraMap.mpr this

theorem etale_rootι_π {g : B[X]} (hg : g.Monic) (hsep : IsCoprime g (derivative g)) :
    Etale (rootι B g ≫ P1.π B) := by
  rw [rootι_π, HasRingHomProperty.Spec_iff (P := @Etale)]
  have := algebraEtale_adjoinRoot hg hsep
  exact RingHom.etale_algebraMap.mpr this

theorem isClosedImmersion_rootι {g : B[X]} (hg : g.Monic) : IsClosedImmersion (rootι B g) := by
  have := isFinite_rootι_π B hg
  have : IsFinite (rootι B g) := IsFinite.of_comp _ (P1.π B)
  exact (IsClosedImmersion.iff_isFinite_and_mono _).mpr ⟨inferInstance, inferInstance⟩

theorem isClosedImmersion_infι : IsClosedImmersion (infι B) := by
  have : IsFinite (infι B ≫ P1.π B) := by rw [infι_π]; infer_instance
  have : IsFinite (infι B) := IsFinite.of_comp _ (P1.π B)
  exact (IsClosedImmersion.iff_isFinite_and_mono _).mpr ⟨inferInstance, inferInstance⟩

theorem not_mem_of_ιV_mem_range_ιU (p : Spec (.of B[X])) (hp : P1.ιV B p ∈ Set.range (P1.ιU B)) :
    (X : B[X]) ∉ p.asIdeal := by
  have hW : P1.ιV B p ∈ (opW B : Set (P1 B)) := by
    rw [opW_eq_inf]
    refine ⟨?_, ?_⟩
    · rw [opU, Scheme.Hom.image_top_eq_opensRange]; exact hp
    · rw [opV, Scheme.Hom.image_top_eq_opensRange]; exact ⟨p, rfl⟩
  rw [opW, Scheme.Hom.image_top_eq_opensRange] at hW
  obtain ⟨w, hw⟩ := hW
  rw [← jW_eq_V, Scheme.Hom.comp_apply] at hw
  have hpw := (P1.ιV B).isOpenEmbedding.injective hw
  rw [← hpw]
  change (X : B[X]) ∉ Ideal.comap (invMap B) w.asIdeal
  rw [Ideal.mem_comap]
  have hu : IsUnit (invMap B X) :=
    @IsLocalization.Away.algebraMap_isUnit _ _ _ _ (invMap B).toAlgebra X (isLocalization_invMap B)
  exact fun h ↦ w.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h hu)

theorem mem_range_ιU_of_not_mem (p : Spec (.of B[X])) (hp : (X : B[X]) ∉ p.asIdeal) :
    P1.ιV B p ∈ Set.range (P1.ιU B) := by
  have hr : Set.range (PrimeSpectrum.comap (invMap B)) =
      (PrimeSpectrum.basicOpen (X : B[X]) : Set (PrimeSpectrum B[X])) :=
    @PrimeSpectrum.localization_away_comap_range _ _ (LaurentRing B) _
      (invMap B).toAlgebra X (isLocalization_invMap B)
  let p' : PrimeSpectrum B[X] := p
  have hp' : p' ∈ Set.range (PrimeSpectrum.comap (invMap B)) := by
    rw [hr]; exact hp
  obtain ⟨w, hw⟩ := hp'
  refine ⟨Spec.map (ofHom (algebraMap B[X] (LaurentRing B))) w, ?_⟩
  rw [← Scheme.Hom.comp_apply, jW_eq_U, ← jW_eq_V, Scheme.Hom.comp_apply]
  congr 1

theorem disjoint_range_rootι_infι (g : B[X]) :
    Disjoint (Set.range (rootι B g)) (Set.range (infι B)) := by
  rw [Set.disjoint_iff_forall_ne]
  rintro _ ⟨z, rfl⟩ _ ⟨y, rfl⟩ h
  have h1 : infι B y ∈ Set.range (P1.ιU B) := by
    rw [← h, rootι, Scheme.Hom.comp_apply]; exact ⟨_, rfl⟩
  rw [infι, Scheme.Hom.comp_apply] at h1
  apply not_mem_of_ιV_mem_range_ιU B _ h1
  change (X : B[X]) ∈ Ideal.comap (Polynomial.evalRingHom (0 : B)) y.asIdeal
  rw [Ideal.mem_comap, coe_evalRingHom, eval_X]
  exact y.asIdeal.zero_mem

theorem exists_of_not_mem_range (g : B[X]) (x : P1 B) (h1 : x ∉ Set.range (rootι B g))
    (h2 : x ∉ Set.range (infι B)) :
    ∃ q : Spec (.of B[X]), P1.ιU B q = x ∧ g ∉ q.asIdeal := by
  have hU : x ∈ Set.range (P1.ιU B) := by
    rcases P1.mem_range B x with hx | ⟨p, rfl⟩
    · exact hx
    · apply mem_range_ιU_of_not_mem B p
      intro hp
      apply h2
      have hr := range_comap_of_surjective _ _
        (show Function.Surjective (Polynomial.evalRingHom (0 : B)) from fun b ↦ ⟨C b, by simp⟩)
      let p' : PrimeSpectrum B[X] := p
      have hp' : p' ∈
          Set.range (PrimeSpectrum.comap (Polynomial.evalRingHom (0 : B))) := by
        rw [hr, Polynomial.ker_evalRingHom, map_zero, sub_zero, PrimeSpectrum.mem_zeroLocus,
          SetLike.coe_subset_coe, Ideal.span_le, Set.singleton_subset_iff]
        exact hp
      obtain ⟨y, hy⟩ := hp'
      exact ⟨y, by rw [infι, Scheme.Hom.comp_apply]; exact congrArg _ hy⟩
  obtain ⟨q, rfl⟩ := hU
  refine ⟨q, rfl, fun hq ↦ h1 ?_⟩
  have hr := range_comap_of_surjective _ _ (AdjoinRoot.mk_surjective (g := g))
  let q' : PrimeSpectrum B[X] := q
  have hq' : q' ∈ Set.range (PrimeSpectrum.comap (AdjoinRoot.mk g)) := by
    rw [hr, (show RingHom.ker (AdjoinRoot.mk g) = Ideal.span {g} from Ideal.mk_ker),
      PrimeSpectrum.mem_zeroLocus, SetLike.coe_subset_coe, Ideal.span_le,
      Set.singleton_subset_iff]
    exact hq
  obtain ⟨y, hy⟩ := hq'
  exact ⟨y, by rw [rootι, Scheme.Hom.comp_apply]; exact congrArg _ hy⟩

end geometry

attribute [local instance] ULift.algebra'

end WeilConjectures.TraceFormula.Finiteness


