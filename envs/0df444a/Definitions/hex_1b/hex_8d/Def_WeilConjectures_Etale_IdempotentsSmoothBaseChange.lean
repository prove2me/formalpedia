-- Prove2me | Definitions.hex_1b.hex_8d.Def_WeilConjectures_Etale_IdempotentsSmoothBaseChange
-- name    : WeilConjectures_Etale_IdempotentsSmoothBaseChange
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-26T08:51:10.806452+00:00
-- url     : https://prove2.me/theorems/1b8d4239-03d4-530c-85d5-a949a49ecd55
-- title:
--   Idempotents after a smooth base change come from finitely many integral elements
-- statement:
--   Let $A\to C$ be a smooth ring map and $K$ an $A$-algebra.
--
--   - Every idempotent $e$ of $C\otimes_AK$ is defined over a finitely generated integral subalgebra: there is a finite set $S\subset K$ of elements integral over $A$ such that, for every $A$-subalgebra $B\subseteq K$ containing $S$, $e$ is the image of an idempotent of $C\otimes_AB$.
--   - An idempotent is integral over any base ring.
--   - For a ring map $\varphi\colon R\to R'$ and a locally constant function $F$ on $\operatorname{Spec}R'$ with values in an abelian group, if every fibre of $F$ is the basic open set of the image of an idempotent of $R$, then $F$ is the pullback of a locally constant function on $\operatorname{Spec}R$.
--
--   The first statement rests on Mathlib's theorem that integral closure commutes with smooth base change.
-- source:
--   Mathlib, `TensorProduct.toIntegralClosure_bijective_of_smooth`. No published text was used for the statements of this bundle. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Idempotents after a smooth base change come from finitely many integral elements -/

open TensorProduct

namespace WeilConjectures.Etale.Embed

section LC

variable {R R' : Type*} [CommRing R] [CommRing R'] {M : Type*} [AddCommGroup M]

lemma lc_sum_apply {X : Type*} [TopologicalSpace X] {ι : Type*} (s : Finset ι)
    (f : ι → LocallyConstant X M) (y : X) : (∑ i ∈ s, f i) y = ∑ i ∈ s, f i y :=
  map_sum (LocallyConstant.evalAddMonoidHom y) f s

theorem exists_locallyConstant_comap (φ : R →+* R') (F : LocallyConstant (PrimeSpectrum R') M)
    (h : ∀ m ∈ Set.range F, ∃ e : R, IsIdempotentElem e ∧
      (PrimeSpectrum.basicOpen (φ e) : Set (PrimeSpectrum R')) = F ⁻¹' {m}) :
    ∃ F' : LocallyConstant (PrimeSpectrum R) M,
      F'.comap ⟨PrimeSpectrum.comap φ, PrimeSpectrum.continuous_comap φ⟩ = F := by
  classical
  have hfin := F.range_finite
  choose e he hU using h
  let U : ∀ m ∈ Set.range F, Set (PrimeSpectrum R) := fun m hm ↦ PrimeSpectrum.basicOpen (e m hm)
  have hUc : ∀ m (hm : m ∈ Set.range F), IsClopen (U m hm) := fun m hm ↦
    PrimeSpectrum.isClopen_iff.2 ⟨e m hm, he m hm, rfl⟩
  refine ⟨∑ m ∈ hfin.toFinset.attach, (LocallyConstant.const _ m.1).indicator
    (hUc m.1 ((Set.Finite.mem_toFinset hfin).1 m.2)), ?_⟩
  ext x
  have hcomap : ∀ m (hm : m ∈ Set.range F),
      PrimeSpectrum.comap φ x ∈ U m hm ↔ F x = m := by
    intro m hm
    have := congrArg (x ∈ ·) (hU m hm)
    simpa [U, PrimeSpectrum.mem_basicOpen] using this
  rw [LocallyConstant.coe_comap_apply, lc_sum_apply]
  rw [Finset.sum_eq_single ⟨F x, (Set.Finite.mem_toFinset hfin).2 ⟨x, rfl⟩⟩]
  · rw [LocallyConstant.indicator_of_mem]
    · rfl
    · exact (hcomap _ _).2 rfl
  · rintro ⟨m, hm⟩ - hne
    rw [LocallyConstant.indicator_of_notMem]
    intro hx
    apply hne
    exact Subtype.ext ((hcomap _ _).1 hx).symm
  · intro h
    exact absurd (Finset.mem_attach _ _) h

end LC

section Idem

variable {A C K : Type*} [CommRing A] [CommRing C] [CommRing K] [Algebra A C] [Algebra A K]

variable (A C K) in

/-- The map `C ⊗[A] B → C ⊗[A] K` induced by the inclusion of a subalgebra `B` of `K`. -/
abbrev mapSub (B : Subalgebra A K) : C ⊗[A] B →ₐ[A] C ⊗[A] K :=
  Algebra.TensorProduct.map (AlgHom.id A C) B.val

lemma isIntegral_of_isIdempotentElem {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    {e : S} (he : IsIdempotentElem e) : IsIntegral R e := by
  refine ⟨Polynomial.X * (Polynomial.X - Polynomial.C 1),
    Polynomial.monic_X.mul (Polynomial.monic_X_sub_C 1), ?_⟩
  simp [mul_sub, he.eq]

lemma exists_finset_mem_range (t : C ⊗[A] integralClosure A K) :
    ∃ S : Finset K, (∀ s ∈ S, IsIntegral A s) ∧ ∀ B : Subalgebra A K, (↑S : Set K) ⊆ B →
      ∃ t' : C ⊗[A] B, mapSub A C K B t' =
        Algebra.TensorProduct.map (AlgHom.id A C) (integralClosure A K).val t := by
  classical
  induction t using TensorProduct.induction_on with
  | zero => exact ⟨∅, by simp, fun B _ ↦ ⟨0, by simp⟩⟩
  | tmul c n =>
    refine ⟨{(n : K)}, fun s hs ↦ ?_, fun B hB ↦ ?_⟩
    · rw [Finset.mem_singleton] at hs
      subst hs
      exact n.2
    have hn : (n : K) ∈ B := hB (by simp)
    exact ⟨c ⊗ₜ ⟨n, hn⟩, by simp⟩
  | add t₁ t₂ h₁ h₂ =>
    obtain ⟨S₁, hS₁, H₁⟩ := h₁
    obtain ⟨S₂, hS₂, H₂⟩ := h₂
    refine ⟨S₁ ∪ S₂, fun s hs ↦ ?_, fun B hB ↦ ?_⟩
    · rcases Finset.mem_union.1 hs with h | h
      exacts [hS₁ s h, hS₂ s h]
    · obtain ⟨t₁', e₁⟩ := H₁ B (fun x hx ↦ hB (by simp [Finset.coe_union, Set.mem_union, hx]))
      obtain ⟨t₂', e₂⟩ := H₂ B (fun x hx ↦ hB (by simp [Finset.coe_union, Set.mem_union, hx]))
      exact ⟨t₁' + t₂', by rw [map_add, map_add, e₁, e₂]⟩

omit [Algebra A C] in
lemma toIntegralClosure_val [Algebra A C] (t : C ⊗[A] integralClosure A K) :
    (TensorProduct.toIntegralClosure A C K t : C ⊗[A] K) =
      Algebra.TensorProduct.map (AlgHom.id A C) (integralClosure A K).val t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul c n => rfl
  | add x y hx hy => rw [map_add, map_add, Subalgebra.coe_add, hx, hy]

variable [Algebra.Smooth A C]

theorem exists_finset_idempotent {e : C ⊗[A] K} (he : IsIdempotentElem e) :
    ∃ S : Finset K, (∀ s ∈ S, IsIntegral A s) ∧ ∀ B : Subalgebra A K, (↑S : Set K) ⊆ B →
      ∃ t : C ⊗[A] B, IsIdempotentElem t ∧ mapSub A C K B t = e := by
  have hint : IsIntegral C e := isIntegral_of_isIdempotentElem he
  obtain ⟨t, ht⟩ := (TensorProduct.toIntegralClosure_bijective_of_smooth (R := A) (S := C)
    (B := K)).2 ⟨e, hint⟩
  have ht' : Algebra.TensorProduct.map (AlgHom.id A C) (integralClosure A K).val t = e := by
    have := congrArg Subtype.val ht
    simp only at this
    rw [← this, toIntegralClosure_val]
  obtain ⟨S, hS, H⟩ := exists_finset_mem_range (C := C) t
  refine ⟨S, hS, fun B hB ↦ ?_⟩
  obtain ⟨t', e'⟩ := H B hB
  rw [ht'] at e'
  have hinj : Function.Injective (mapSub A C K B) := by
    change Function.Injective (LinearMap.lTensor C B.val.toLinearMap)
    exact Module.Flat.lTensor_preserves_injective_linearMap _ Subtype.val_injective
  refine ⟨t', ?_, e'⟩
  apply hinj
  rw [map_mul, e', he.eq]

end Idem

end WeilConjectures.Etale.Embed


