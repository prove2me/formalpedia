-- Prove2me | Definitions.hex_3a.hex_20.Def_WeilConjectures_PoincareDuality_FundSuccProjective
-- name    : WeilConjectures_PoincareDuality_FundSuccProjective
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T23:46:49.896791+00:00
-- url     : https://prove2.me/theorems/3a20b02a-4069-5be2-9f40-4e281f29ae02
-- title:
--   Closed immersions into projective space and local projectivity
-- statement:
--   Proper immersions are closed; finite schemes over a closed subscheme of $\mathbb P^n$ embed into projective space; elementary fibrations and finite covers of locally projective schemes are locally projective.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_12.hex_57.Def_WeilConjectures_TraceFormula_GlueProjective
import Theorems.hex_20.hex_c9.Thm_AlgebraicGeometry_exists_isImmersion_projSpace_comp_of_isFinite_of_isImmersion_of_isNoetherianRing

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Closed immersions into projective space and local projectivity -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace WeilConjectures.PoincareDuality.FundSucc

open WeilConjectures.TraceFormula.Additivity WeilConjectures.TraceFormula.Glue WeilConjectures.ProjLine WeilConjectures.P1Proper.ElemFib

set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] MvPolynomial.gradedAlgebra

lemma isClosedImmersion_of_isImmersion_of_isProper' {A B : Scheme.{0}} (j : A ⟶ B)
    [IsImmersion j] [IsProper j] : IsClosedImmersion j :=
  .of_isPreimmersion j j.isClosedMap.isClosed_range

theorem exists_closedImmersion_PN_of_finite {𝒪 : Type} [CommRing 𝒪] [IsNoetherianRing 𝒪]
    {Z M : Scheme.{0}} (πM : M ⟶ Spec (.of 𝒪)) (ζ : Z ⟶ M) [IsFinite ζ] (n : ℕ)
    (ι : M ⟶ PN 𝒪 n) [IsImmersion ι] (hι : ι ≫ PN.toSpec 𝒪 n = πM) [IsProper (ζ ≫ πM)] :
    ∃ (m : ℕ) (ιZ : Z ⟶ PN 𝒪 m), IsClosedImmersion ιZ ∧ ιZ ≫ PN.toSpec 𝒪 m = ζ ≫ πM := by
  obtain ⟨m, ιZ, hZ, hZπ⟩ :=
    AlgebraicGeometry.exists_isImmersion_projSpace_comp_of_isFinite_of_isImmersion_of_isNoetherianRing
      πM ζ ⟨n, ι, inferInstance, by rw [← PN.toSpec_eq_π]; exact hι⟩
  have : IsImmersion ιZ := hZ
  have hZπ' : ιZ ≫ PN.toSpec 𝒪 m = ζ ≫ πM := by rw [PN.toSpec_eq_π]; exact hZπ
  have : IsProper (ιZ ≫ PN.toSpec 𝒪 m) := by rw [hZπ']; infer_instance
  have : IsProper ιZ := IsProper.of_comp ιZ (PN.toSpec 𝒪 m)
  exact ⟨m, ιZ, isClosedImmersion_of_isImmersion_of_isProper' ιZ, hZπ'⟩

theorem locallyProjective_of_closedImmersion (K : Type) [Field K] (A : Type) [CommRing A]
    [Algebra K A] [Algebra.FiniteType K A] {Z : Scheme.{0}} (f : Z ⟶ Spec (.of A)) (m : ℕ)
    (ιZ : Z ⟶ PN A m) [IsClosedImmersion ιZ] (hιZ : ιZ ≫ PN.toSpec A m = f) :
    LocallyProjective K f := by
  intro x
  refine ⟨A, inferInstance, inferInstance, inferInstance, 𝟙 _, inferInstance, m,
    pullback.snd (𝟙 _) f ≫ ιZ, inferInstance, ⟨x, rfl⟩, ?_⟩
  rw [Category.assoc, hιZ, ← pullback.condition, Category.comp_id]

theorem locallyProjective_elemFib (K : Type) [Field K] {B : Type} [CommRing B] [Algebra K B]
    [Algebra.FiniteType K B] (D : ElemFibData B) : LocallyProjective K D.f := by
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing K B
  have hι : (P1IsoPS B).hom ≫ PN.toSpec B 1 = P1.π B := by
    rw [PN.toSpec_eq_π]; exact P1IsoPS_hom_π B
  have : IsProper (D.π ≫ P1.π B) := by rw [D.fac]; infer_instance
  obtain ⟨m, ιZ, hZ, hZπ⟩ :=
    exists_closedImmersion_PN_of_finite (P1.π B) D.π 1 (P1IsoPS B).hom hι
  have : IsClosedImmersion ιZ := hZ
  exact locallyProjective_of_closedImmersion K B D.f m ιZ (by rw [hZπ, D.fac])

theorem locallyProjective_of_finite (K : Type) [Field K] {Xb C : Scheme.{0}}
    (g : Xb ⟶ Spec (.of K)) [IsProper g] (hproj : LocallyProjective K g) (c : C ⟶ Xb)
    [IsFinite c] : LocallyProjective K (c ≫ g) := by
  intro x
  obtain ⟨A, _, _, _, u, _, N, jP, _, hx, hj⟩ := hproj x

  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing K A
  let ζ : pullback u (c ≫ g) ⟶ pullback u g :=
    pullback.lift (pullback.fst u (c ≫ g)) (pullback.snd u (c ≫ g) ≫ c)
      (by rw [pullback.condition, Category.assoc])
  have hζ₁ : ζ ≫ pullback.fst u g = pullback.fst u (c ≫ g) := pullback.lift_fst _ _ _
  have hζ₂ : ζ ≫ pullback.snd u g = pullback.snd u (c ≫ g) ≫ c := pullback.lift_snd _ _ _
  have hsq : IsPullback (pullback.snd u (c ≫ g)) ζ c (pullback.snd u g) :=
    IsPullback.of_bot (by rw [hζ₁]; exact (IsPullback.of_hasPullback u (c ≫ g)).flip)
      hζ₂.symm (IsPullback.of_hasPullback u g).flip
  have : IsFinite ζ := MorphismProperty.of_isPullback hsq inferInstance
  have : IsProper (ζ ≫ pullback.fst u g) := by
    rw [hζ₁]
    exact MorphismProperty.pullback_fst _ _ inferInstance
  obtain ⟨m, ιZ, hZ, hZπ⟩ :=
    exists_closedImmersion_PN_of_finite (pullback.fst u g) ζ N jP hj
  have : IsClosedImmersion ιZ := hZ
  refine ⟨A, inferInstance, inferInstance, inferInstance, u, inferInstance, m, ιZ, hZ, hx, ?_⟩
  rw [hZπ, hζ₁]

end WeilConjectures.PoincareDuality.FundSucc


