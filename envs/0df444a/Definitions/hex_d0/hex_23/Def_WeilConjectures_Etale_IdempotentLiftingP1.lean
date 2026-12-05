-- Prove2me | Definitions.hex_d0.hex_23.Def_WeilConjectures_Etale_IdempotentLiftingP1
-- name    : WeilConjectures_Etale_IdempotentLiftingP1
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T15:10:19.567326+00:00
-- url     : https://prove2.me/theorems/d023c9ba-5066-5efe-8955-fc1962b05d74
-- title:
--   Idempotent lifting for finite schemes over $\mathbb P^1$ of a henselian local ring
-- statement:
--   - A morphism of schemes injective and surjective on clopen subsets (in the sense of preimages) is bijective on idempotents of global functions (`bijective_idemMap_of_clopens`).
--   - For $I$ in the Jacobson radical and $\pi:Y\to\mathbb P^1_A$ finite, a closed subset of $Y$ missing the closed fibre is empty; $Y\times_{\mathbb P^1_A}\mathbb P^1_{A/I}$ is also the fibre product of $Y$ and $\operatorname{Spec}A/I$ over $\operatorname{Spec}A$.
--   - For $A$ noetherian henselian local, every clopen subset of the closed fibre of $Y$ comes from a clopen of $Y$; hence for every finite $\pi:Y\to\mathbb P^1_A$, restriction induces a bijection between idempotents of $\Gamma(Y,\mathcal O)$ and of $\Gamma(Y\times_{\mathbb P^1_A}\mathbb P^1_{A/\mathfrak m},\mathcal O)$ (`idempotentLiftingHyp_of_finite`).
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 91.1 (tag 0A0B): for $f:X\to\operatorname{Spec}A$ proper over a henselian pair, $\Gamma(X,F)=\Gamma(X\times_A A/I,F|)$, p. 181. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_2a.hex_99.Def_WeilConjectures_Etale_ProperBaseChangeP1Embedding
import Theorems.hex_6f.hex_95.Thm_AlgebraicGeometry_exists_isClopen_preimage_eq_of_isProper_of_henselianLocalRing

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Idempotent lifting for finite schemes over $\mathbb P^1$ of a henselian local ring -/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open IsLocalRing

namespace WeilConjectures.Etale.ProperBaseChangeP1

open WeilConjectures.Etale.HenselPair WeilConjectures.ProjLine

theorem bijective_idemMap_of_clopens {S T : Scheme.{u}} (g : S ⟶ T)
    (hinj : ∀ W : Set T, IsClopen W → g.base ⁻¹' W = ∅ → W = ∅)
    (hsurj : ∀ W : Set S, IsClopen W → ∃ U : Set T, IsClopen U ∧ g.base ⁻¹' U = W) :
    Function.Bijective (idemMap g.appTop) := by
  constructor
  · rintro ⟨e, he⟩ ⟨e', he'⟩ h
    have h1 : g.appTop e = g.appTop e' := congrArg Subtype.val h
    have hpre : g.base ⁻¹' (T.basicOpen e : Set T) = g.base ⁻¹' (T.basicOpen e' : Set T) := by
      rw [preimage_basicOpen_top, preimage_basicOpen_top, h1]
    have hU := isClopen_basicOpen_of_isIdempotentElem he
    have hV := isClopen_basicOpen_of_isIdempotentElem he'
    have h2 : (T.basicOpen e : Set T) \ (T.basicOpen e' : Set T) = ∅ :=
      hinj _ (hU.diff hV) (by rw [Set.preimage_sdiff, hpre, Set.sdiff_self])
    have h3 : (T.basicOpen e' : Set T) \ (T.basicOpen e : Set T) = ∅ :=
      hinj _ (hV.diff hU) (by rw [Set.preimage_sdiff, hpre, Set.sdiff_self])
    have hUV : (T.basicOpen e : Set T) = (T.basicOpen e' : Set T) :=
      Set.Subset.antisymm (Set.sdiff_eq_empty.1 h2) (Set.sdiff_eq_empty.1 h3)
    exact Subtype.ext (eq_of_basicOpen_eq he he' (SetLike.coe_injective hUV))
  · rintro ⟨ε, hε⟩
    obtain ⟨U, hU, hpre⟩ := hsurj _ (isClopen_basicOpen_of_isIdempotentElem hε)
    obtain ⟨e, he, rfl⟩ := exists_isIdempotentElem_basicOpen_eq hU
    refine ⟨⟨e, he⟩, Subtype.ext ?_⟩
    change g.appTop e = ε
    refine eq_of_basicOpen_eq (he.map _) hε (SetLike.coe_injective ?_)
    rw [← preimage_basicOpen_top, hpre]

variable {A : Type u} [CommRing A]

theorem eq_empty_of_preimage_fst_eq_empty (I : Ideal A) (hI : I ≤ Ideal.jacobson ⊥)
    {Y : Scheme.{u}} (π : Y ⟶ P1 A) [IsFinite π] (W : Set Y) (hW : IsClosed W)
    (h : (pullback.fst π (iP1 I)).base ⁻¹' W = ∅) : W = ∅ := by
  have hC : IsClosed (π.base '' W) := π.isClosedMap _ hW
  have hsub : Set.range (iP1 I).base ⊆ (π.base '' W)ᶜ := by
    rintro _ ⟨z, rfl⟩ ⟨y, hyW, hy⟩
    obtain ⟨w, hw, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := π) (g := iP1 I) y z hy
    have : w ∈ (pullback.fst π (iP1 I)).base ⁻¹' W := by
      change (pullback.fst π (iP1 I)).base w ∈ W
      rw [hw]
      exact hyW
    rw [h] at this
    exact this
  have hU := openNbhdTotal_P1 I hI _ hC.isOpen_compl hsub
  refine Set.eq_empty_of_forall_notMem fun y hy ↦ ?_
  have : π.base y ∈ (π.base '' W)ᶜ := hU ▸ Set.mem_univ _
  exact this ⟨y, hy, rfl⟩

theorem isPullback_fst_comp {Y : Scheme.{u}} (π : Y ⟶ P1 A) (I : Ideal A) :
    IsPullback (pullback.fst π (iP1 I)) (pullback.snd π (iP1 I) ≫ P1.π (A ⧸ I))
      (π ≫ P1.π A) (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))) :=
  (IsPullback.of_hasPullback π (iP1 I)).paste_vert (P1.isPullback_bcMap A (A ⧸ I))

theorem exists_isClopen_preimage_fst_eq [IsNoetherianRing A] [HenselianLocalRing A]
    {Y : Scheme.{u}} (π : Y ⟶ P1 A) [IsFinite π]
    (W : Set ↥(pullback π (iP1 (maximalIdeal A)))) (hW : IsClopen W) :
    ∃ V : Set Y, IsClopen V ∧ (pullback.fst π (iP1 (maximalIdeal A))).base ⁻¹' V = W := by
  have : IsClosedImmersion (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (maximalIdeal A)))) :=
    IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  have hpb := isPullback_fst_comp π (maximalIdeal A)
  let _ : Field (A ⧸ maximalIdeal A) := Ideal.Quotient.field _
  have : IsProper (π ≫ P1.π A) := inferInstance
  have hK : IsClopen (hpb.isoPullback.inv.base ⁻¹' W) :=
    hW.preimage hpb.isoPullback.inv.base.hom.continuous
  obtain ⟨V, hV, hVV⟩ :=
    AlgebraicGeometry.exists_isClopen_preimage_eq_of_isProper_of_henselianLocalRing
      (π ≫ P1.π A) (K := A ⧸ maximalIdeal A)
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (maximalIdeal A)))) _ hK
  refine ⟨V, hV, ?_⟩
  ext x
  rw [← hpb.isoPullback_hom_fst, Set.mem_preimage, Scheme.Hom.comp_apply, ← Set.mem_preimage,
    hVV, Set.mem_preimage, ← Scheme.Hom.comp_apply, Iso.hom_inv_id]
  rfl

theorem idempotentLiftingHyp_of_finite [IsNoetherianRing A] [HenselianLocalRing A] :
    IdempotentLiftingHyp A (maximalIdeal A) := by
  intro Y π hπ
  refine bijective_idemMap_of_clopens _ (fun W hW h ↦ ?_) (fun W hW ↦ ?_)
  · exact eq_empty_of_preimage_fst_eq_empty _ HenselianRing.jac π W hW.isClosed h
  · exact exists_isClopen_preimage_fst_eq π W hW

end WeilConjectures.Etale.ProperBaseChangeP1


