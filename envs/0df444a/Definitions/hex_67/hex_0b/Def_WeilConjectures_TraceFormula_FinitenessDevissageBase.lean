-- Prove2me | Definitions.hex_67.hex_0b.Def_WeilConjectures_TraceFormula_FinitenessDevissageBase
-- name    : WeilConjectures_TraceFormula_FinitenessDevissageBase
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T18:56:49.190773+00:00
-- url     : https://prove2.me/theorems/670b7f0c-6c3e-5617-9725-36d19a72edbe
-- title:
--   Generic points of fibres of the projective line avoid a finite divisor
-- statement:
--   Let $i_0:D_0\to\mathbb P^1_A$ be a closed immersion finite over $\operatorname{Spec}A$ and $\mathbb P^1_\kappa\to\mathbb P^1_A$ a fibre over a field point. The generic point of $\mathbb P^1_\kappa$ avoids $D_0$, lifts to the complement (`not_mem_range_i0`, `exists_generic_lift`), and the pullback of $j_!L$ to it is finite locally constant for $L$ finite locally constant (`lcc_generic_shriek`); `exists_ne_P1`: $\mathbb P^1_\kappa$ has two distinct points; `isPullback_kap`: the fibre over the closed point of a strict henselization.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_8f.hex_49.Def_WeilConjectures_HigherDirectImage_CurveFibre
import Definitions.hex_91.hex_1e.Def_WeilConjectures_TraceFormula_FinitenessCdCurveSepClosed
import Definitions.hex_60.hex_aa.Def_WeilConjectures_TraceFormula_FinitenessDevissageP1
import Definitions.hex_63.hex_e2.Def_WeilConjectures_TraceFormula_FinitenessDevissageSp

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Generic points of fibres of the projective line avoid a finite divisor -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale WeilConjectures.ProjLine WeilConjectures.HigherDirectImage.Sp

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

lemma exists_ne_P1 (κ : Type) [Field κ] : ∃ a b : P1 κ, a ≠ b := by
  let p0 : Spec (.of (Polynomial κ)) := ⟨⊥, Ideal.isPrime_bot⟩
  let p1 : Spec (.of (Polynomial κ)) :=
    ⟨Ideal.span {Polynomial.X}, (Ideal.span_singleton_prime Polynomial.X_ne_zero).2
      Polynomial.prime_X⟩
  have hne : p0 ≠ p1 := by
    intro e
    have h : Polynomial.X ∈ p1.asIdeal := Ideal.subset_span rfl
    rw [← e] at h
    exact Polynomial.X_ne_zero ((Submodule.mem_bot _).1 h)
  exact ⟨P1.ιU κ p0, P1.ιU κ p1, fun e ↦ hne ((P1.ιU κ).isOpenEmbedding.injective e)⟩

section Generic

variable {A : Type} [CommRing A] {D0 : Scheme.{0}} (i0 : D0 ⟶ P1 A) [IsClosedImmersion i0]
  [IsFinite (i0 ≫ P1.π A)] {κ : Type} [Field κ] {y : Spec (.of κ) ⟶ Spec (.of A)}
  {h : P1 κ ⟶ P1 A}

include i0 in

theorem not_mem_range_i0 (hp : IsPullback h (P1.π κ) (P1.π A) y) :
    h (genericPoint (P1 κ)) ∉ Set.range i0 := by
  intro hη
  have hZ : IsPullback (pullback.fst i0 h) (pullback.snd i0 h ≫ P1.π κ) (i0 ≫ P1.π A) y :=
    (IsPullback.of_hasPullback i0 h).paste_vert hp
  have : IsFinite (pullback.snd i0 h ≫ P1.π κ) :=
    MorphismProperty.of_isPullback (P := @IsFinite) hZ inferInstance
  obtain ⟨z, hz⟩ : genericPoint (P1 κ) ∈ Set.range (pullback.snd i0 h) := by
    rw [Scheme.Pullback.range_snd]
    exact hη

  let pt : Spec (.of κ) := (pullback.snd i0 h ≫ P1.π κ) z
  have hd := (pullback.snd i0 h ≫ P1.π κ).isDiscrete_preimage_singleton pt
  have huniv : (pullback.snd i0 h ≫ P1.π κ) ⁻¹' {pt} = Set.univ :=
    Set.eq_univ_of_forall fun w ↦ Subsingleton.elim _ _
  rw [huniv, isDiscrete_iff_discreteTopology] at hd
  have hcl : IsClosed ({z} : Set ↥(Limits.pullback i0 h)) := by
    have h1 : IsClosed ({⟨z, trivial⟩} : Set (Set.univ : Set ↥(Limits.pullback i0 h))) :=
      isClosed_discrete _
    have h2 := isClosed_univ.isClosedMap_subtype_val _ h1
    rwa [Set.image_singleton] at h2
  have hη' : IsClosed ({genericPoint (P1 κ)} : Set (P1 κ)) := by
    rw [← hz, ← Set.image_singleton]
    exact (pullback.snd i0 h).isClosedEmbedding.isClosedMap _ hcl
  have hu : (Set.univ : Set (P1 κ)) = {genericPoint (P1 κ)} := by
    rw [← hη'.closure_eq]
    exact (genericPoint_spec (P1 κ)).def.symm
  obtain ⟨a, b, hab⟩ := exists_ne_P1 κ
  have ha : a ∈ ({genericPoint (P1 κ)} : Set (P1 κ)) := hu ▸ Set.mem_univ a
  have hb : b ∈ ({genericPoint (P1 κ)} : Set (P1 κ)) := hu ▸ Set.mem_univ b
  exact hab (ha.trans hb.symm)

include i0 in

theorem exists_generic_lift (hp : IsPullback h (P1.π κ) (P1.π A) y) :
    ∃ g' : Spec (P1 κ).functionField ⟶ (openCompl i0).toScheme,
      g' ≫ jCompl i0 = genericMap (P1 κ) ≫ h := by
  have hr : Set.range (genericMap (P1 κ) ≫ h) ⊆ Set.range (jCompl i0) := by
    rintro _ ⟨w, rfl⟩
    have hw : genericMap (P1 κ) w = genericPoint (P1 κ) := by
      have h1 : genericMap (P1 κ) w ⤳ genericPoint (P1 κ) := by
        have := Set.mem_range_self (f := genericMap (P1 κ)) w
        rwa [Scheme.range_fromSpecStalk] at this
      exact (h1.antisymm ((genericPoint_spec (P1 κ)).specializes (Set.mem_univ _))).eq
    rw [Scheme.Hom.comp_apply, hw]
    exact (openCompl_cover i0 _).resolve_right (not_mem_range_i0 i0 hp)
  exact ⟨IsOpenImmersion.lift (jCompl i0) _ hr, IsOpenImmersion.lift_fac _ _ _⟩

theorem lcc_generic_shriek (hp : IsPullback h (P1.π κ) (P1.π A) y)
    (L : SmallEtaleAbelianSheaf (openCompl i0).toScheme) (hL : IsFiniteLocallyConstant L) :
    IsFiniteLocallyConstant ((smallEtalePullback (genericMap (P1 κ))).obj
      ((smallEtalePullback h).obj ((shriek (jCompl i0)).obj L))) := by
  obtain ⟨g', hg'⟩ := exists_generic_lift i0 hp
  have e : (smallEtalePullback (genericMap (P1 κ))).obj
      ((smallEtalePullback h).obj ((shriek (jCompl i0)).obj L)) ≅
        (smallEtalePullback g').obj L :=
    ((smallEtalePullbackComp (genericMap (P1 κ)) h).app _).symm ≪≫
      eqToIso (by rw [← hg']) ≪≫ (smallEtalePullbackComp g' (jCompl i0)).app _ ≪≫
        (smallEtalePullback g').mapIso (((restrIsoPullback (jCompl i0)).app _).symm ≪≫
          (asIso ((shriekAdj (jCompl i0)).unit.app L)).symm)
  exact (isFiniteLocallyConstant_iso e).mpr (isFiniteLocallyConstant_pullback g' hL)

end Generic

section Main

open WeilConjectures.HigherDirectImage.Curve WeilConjectures.P1Proper.ElemFib WeilConjectures.Etale.ProperBaseChangeP1

variable (K : Type) [Field K] [PerfectField K] {A : Type} [CommRing A] [Algebra K A]
  [Algebra.FiniteType K A] {D0 : Scheme.{0}} (i0 : D0 ⟶ P1 A) [IsClosedImmersion i0]
  [IsFinite (i0 ≫ P1.π A)]
  (L : SmallEtaleAbelianSheaf (openCompl i0).toScheme) (hL : IsFiniteLocallyConstant L)
  (n : ℕ) (hn : IsUnit (n : A)) (hnL : n • 𝟙 L = 0)

lemma isPullback_kap {Ω : Type} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ Spec (.of A)) :
    IsPullback (iP1 (IsLocalRing.maximalIdeal (OSh s)) ≫ P1.bcMap A (OSh s))
      (P1.π (kap s)) (P1.π A)
      (Spec.map (CommRingCat.ofHom (algebraMap (OSh s) (kap s))) ≫
        Spec.map (CommRingCat.ofHom (algebraMap A (OSh s)))) :=
  (P1.isPullback_bcMap (OSh s) (kap s)).paste_horiz (P1.isPullback_bcMap A (OSh s))

end Main

end WeilConjectures.TraceFormula.Finiteness


