-- Prove2me | Definitions.hex_aa.hex_10.Def_WeilConjectures_Etale_FiniteSplitResidueFields
-- name    : WeilConjectures_Etale_FiniteSplitResidueFields
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-28T17:25:50.766727+00:00
-- url     : https://prove2.me/theorems/aa1036a1-6ba0-50b3-9159-6fc8405d05bb
-- title:
--   Splitting of a polynomial whose separable image has all its roots in the image, and transport of residue field embeddings
-- statement:
--   - Let $f:K\to L$ be a map of fields and $h\in K[X]$ such that $f(h)$ is separable, splits in $L$, and has all its roots in $f(K)$. Then $h$ splits in $K$.
--   - Let $A\to B$ be finite. Embeddings of residue fields at the primes of $A_1\otimes_AB$ over the kernel of an $A$-algebra map $A_1\to\Omega$ ($\Omega$ a field) are transported along an $A$-algebra map $\tau:A_1\to A_2$ compatible with the maps to $\Omega$ (`ratPt_transport`).
--
--   These are field-theoretic steps of the local étale splitting of a finite morphism at a geometric point.
-- source:
--   Auxiliary statement of this formalization (standard commutative algebra, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_02.hex_e9.Def_WeilConjectures_Etale_EtaleSectionTransport
import Definitions.hex_07.hex_b1.Def_WeilConjectures_Etale_FiniteEtaleRankOne
import Definitions.hex_b7.hex_b6.Def_WeilConjectures_Etale_RationalPointBaseChange
import Definitions.hex_7f.hex_b3.Def_WeilConjectures_Etale_ResidueFieldFractions

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Splitting of a polynomial whose separable image has all its roots in the image, and transport of residue field embeddings -/

open TensorProduct Polynomial

namespace WeilConjectures.Etale

universe u v

section Splits

set_option backward.isDefEq.respectTransparency false in

theorem splits_of_roots_mem_range {K L : Type*} [Field K] [Field L] (f : K →+* L) (h : K[X])
    (hs : (h.map f).Separable) (hspl : (h.map f).Splits)
    (hr : ∀ γ ∈ (h.map f).roots, γ ∈ Set.range f) : h.Splits := by
  rw [splits_iff_card_roots]
  refine le_antisymm (card_roots' h) ?_
  have hnd : (h.map f).roots.Nodup := nodup_roots hs
  have hsub : (h.map f).roots ≤ h.roots.map f := by
    rw [Multiset.le_iff_subset hnd]
    intro γ hγ
    obtain ⟨y, rfl⟩ := hr γ hγ
    have hh0 : h ≠ 0 := fun h0 ↦ by simp [h0] at hγ
    refine Multiset.mem_map_of_mem f ?_
    rw [mem_roots hh0, IsRoot.def]
    have := (mem_roots (Polynomial.map_ne_zero hh0)).1 hγ
    rw [IsRoot.def, eval_map, eval₂_hom] at this
    exact (map_eq_zero_iff f f.injective).1 this
  have := Multiset.card_le_card hsub
  rw [Multiset.card_map, splits_iff_card_roots.1 hspl, natDegree_map] at this
  exact this

end Splits

section RatPt

variable {A B C : Type u} [CommRing A] [CommRing B] [CommRing C] [Algebra A B] [Module.Finite A B]
  [Algebra B C] [Algebra A C] [IsScalarTower A B C] [Algebra.Etale B C]

end RatPt

section Field

attribute [local instance] Algebra.TensorProduct.rightAlgebra

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B] [Module.Finite A B]

omit [Module.Finite A B] in
set_option backward.isDefEq.respectTransparency false in

theorem ratPt_transport {Ω : Type v} [Field Ω] [Algebra A Ω] {A₁ A₂ : Type u} [CommRing A₁]
    [CommRing A₂] [Algebra A A₁] [Algebra A A₂] (τ : A₁ →ₐ[A] A₂) (φ₁ : A₁ →ₐ[A] Ω)
    (φ₂ : A₂ →ₐ[A] Ω) (hτ : φ₂.comp τ = φ₁) (q : Ideal B) (D : Type u) [CommRing D] [Algebra B D]
    (H : ∀ (q₁ : Ideal (A₁ ⊗[A] B)) [q₁.IsPrime],
      q₁.comap (algebraMap A₁ (A₁ ⊗[A] B)) = RingHom.ker φ₁.toRingHom →
      q₁.comap (algebraMap B (A₁ ⊗[A] B)) = q →
      ∃ ψ : D →+* q₁.ResidueField,
        ψ.comp (algebraMap B D) = (algebraMap (A₁ ⊗[A] B) q₁.ResidueField).comp
          (algebraMap B (A₁ ⊗[A] B))) :
    ∀ (q₂ : Ideal (A₂ ⊗[A] B)) [q₂.IsPrime],
      q₂.comap (algebraMap A₂ (A₂ ⊗[A] B)) = RingHom.ker φ₂.toRingHom →
      q₂.comap (algebraMap B (A₂ ⊗[A] B)) = q →
      ∃ ψ : D →+* q₂.ResidueField,
        ψ.comp (algebraMap B D) = (algebraMap (A₂ ⊗[A] B) q₂.ResidueField).comp
          (algebraMap B (A₂ ⊗[A] B)) := by
  intro q₂ _ hk hq
  let m : A₁ ⊗[A] B →ₐ[A] A₂ ⊗[A] B := Algebra.TensorProduct.map τ (AlgHom.id A B)
  let q₁ := q₂.comap m.toRingHom
  have : q₁.IsPrime := Ideal.comap_isPrime _ _
  obtain ⟨ψ, hψ⟩ := H q₁ (by
    ext x
    change m (x ⊗ₜ 1) ∈ q₂ ↔ φ₁ x = 0
    rw [show m (x ⊗ₜ 1) = algebraMap A₂ (A₂ ⊗[A] B) (τ x) by simp [m], ← Ideal.mem_comap, hk,
      RingHom.mem_ker, ← hτ]
    rfl) (by
    ext b
    change m (1 ⊗ₜ b) ∈ q₂ ↔ b ∈ q
    rw [show m (1 ⊗ₜ b) = algebraMap B (A₂ ⊗[A] B) b by simp [m]; rfl, ← Ideal.mem_comap, hq])
  refine ⟨(Ideal.ResidueField.map q₁ q₂ m.toRingHom rfl).comp ψ, ?_⟩
  ext b
  have := RingHom.congr_fun hψ b
  simp only [RingHom.comp_apply] at this ⊢
  rw [this, Ideal.ResidueField.map_algebraMap]
  congr 1
  change m (1 ⊗ₜ b) = 1 ⊗ₜ b
  simp [m]

end Field

end WeilConjectures.Etale


