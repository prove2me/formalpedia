-- Prove2me | Definitions.hex_6f.hex_9c.Def_WeilConjectures_Etale_EtaleGenericFinitenessSchemes
-- name    : WeilConjectures_Etale_EtaleGenericFinitenessSchemes
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-26T09:05:45.005885+00:00
-- url     : https://prove2.me/theorems/6f9c86c4-797a-5241-a4f7-0ea88aa292fc
-- title:
--   Generic finiteness of étale morphisms: schemes
-- statement:
--   - An étale morphism of schemes is locally quasi-finite.
--   - Let $f\colon X\to S$ be a morphism and $g_i\colon P_i\to X$ a finite family of morphisms whose images cover $X$. If every $f\circ g_i$ is universally closed, then $f$ is universally closed.
--   - Let $R$ be a noetherian ring, $\mathfrak p$ a minimal prime and $R\to S$ an étale ring map. Then there is $s\notin\mathfrak p$ such that, for every $c\in R$, the base change of $\operatorname{Spec}S\to\operatorname{Spec}R$ to $\operatorname{Spec}R_{cs}$ is a finite morphism.
-- source:
--   Elementary; no published statement was used. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_e1.hex_37.Def_WeilConjectures_Etale_EtaleGenericFiniteness

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Generic finiteness of étale morphisms: schemes -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Topology

namespace WeilConjectures.Etale

universe u

set_option backward.isDefEq.respectTransparency.types false

lemma locallyQuasiFinite_of_etale {X Y : Scheme.{u}} (f : X ⟶ Y) [Etale f] :
    LocallyQuasiFinite f := by
  rw [HasRingHomProperty.iff_appLE (P := @LocallyQuasiFinite)]
  intro U V e
  have h := HasRingHomProperty.appLE @Etale f inferInstance U V e
  algebraize [(f.appLE U V e).hom]
  have : Algebra.Etale Γ(Y, U) Γ(X, V) := h
  change Algebra.QuasiFinite Γ(Y, U) Γ(X, V)
  infer_instance

lemma universallyClosed_of_jointly_surjective {X S : Scheme.{u}} (f : X ⟶ S) {ι : Type*}
    [Finite ι] {P : ι → Scheme.{u}} (g : ∀ i, P i ⟶ X)
    (hg : ∀ x, ∃ i, x ∈ Set.range (g i)) (h : ∀ i, UniversallyClosed (g i ≫ f)) :
    UniversallyClosed f := by
  refine ⟨fun X' S' i₁ i₂ f' hsq ↦ ?_⟩
  have hc : ∀ i, IsClosedMap (pullback.snd (g i) i₁ ≫ f') := fun i ↦ by
    have sq := (IsPullback.of_hasPullback (g i) i₁).flip.paste_horiz hsq
    have : UniversallyClosed (pullback.snd (g i) i₁ ≫ f') :=
      MorphismProperty.of_isPullback (P := @UniversallyClosed) sq.flip (h i)
    exact Scheme.Hom.isClosedMap _
  change IsClosedMap f'
  intro C hC
  have e : f' '' C = ⋃ i, (pullback.snd (g i) i₁ ≫ f') '' (pullback.snd (g i) i₁ ⁻¹' C) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨i, hi⟩ := hg (i₁ x)
      have hx' : x ∈ Set.range (pullback.snd (g i) i₁) := by
        rw [Scheme.Pullback.range_snd]; exact hi
      obtain ⟨z, rfl⟩ := hx'
      exact Set.mem_iUnion.2 ⟨i, z, hx, by rw [Scheme.Hom.comp_apply]⟩
    · intro hy
      obtain ⟨i, z, hz, rfl⟩ := Set.mem_iUnion.1 hy
      exact ⟨_, hz, by rw [Scheme.Hom.comp_apply]⟩
  rw [e]
  exact isClosed_iUnion_of_finite fun i ↦ hc i _ (hC.preimage (Scheme.Hom.continuous _))

lemma exists_isFinite_pullback_away_Spec {R S : CommRingCat.{u}} [IsNoetherianRing R]
    (p : Ideal R) [p.IsPrime] (hp : p ∈ minimalPrimes R) (φ : R ⟶ S) (hφ : φ.hom.Etale) :
    ∃ s ∉ p, ∀ c : R, IsFinite (pullback.snd (Spec.map φ)
      (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away (c * s)))))) := by
  algebraize [φ.hom]
  have : Algebra.Etale R S := hφ
  obtain ⟨s, hsp, hs⟩ := exists_notMem_forall_isIntegral_of_etale (B := S) p hp
  refine ⟨s, hsp, fun c ↦ ?_⟩
  have hfin : IsFinite (Spec.map (CommRingCat.ofHom (RingHomClass.toRingHom
      (Algebra.TensorProduct.includeRight (R := R) (A := S)
        (B := Localization.Away (c * s)))))) :=
    (IsFinite.SpecMap_iff _).mpr (finite_includeRight_away (c * s) (isIntegral_pow_smul_mul c hs))
  have e := pullbackSpecIso_hom_snd R S (Localization.Away (c * s))
  change IsFinite (pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap R S))) _)
  rw [← e]
  infer_instance

end WeilConjectures.Etale


