-- Prove2me | Definitions.hex_02.hex_e9.Def_WeilConjectures_Etale_EtaleSectionTransport
-- name    : WeilConjectures_Etale_EtaleSectionTransport
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-26T08:51:39.495726+00:00
-- url     : https://prove2.me/theorems/02e95fe1-0f22-4e8c-bade-ceba40efd7e1
-- title:
--   Transport of a local section along a change of étale neighbourhood
-- statement:
--   Let $A\to B$ be a ring map, $C$ a $B$-algebra, $\mathfrak P$ a prime of $A$, $e\in B$ and $r$ an ideal of $B$. Let $A_3\to A_4$ be a map of $A$-algebras compatible with $A$-algebra maps $\chi_3\colon A_3\to\kappa(\mathfrak P)$ and $\chi_4\colon A_4\to\kappa(\mathfrak P)$.
--
--   Suppose given $h\in A_3\otimes_AB$ with $h\,(1\otimes e)=h$ and a ring map $\sigma\colon C\to(A_3\otimes_AB)_h$ compatible with the maps from $B$, such that $h\notin\mathfrak q$ for every prime $\mathfrak q$ of $A_3\otimes_AB$ lying over $\ker\chi_3$ and over $r$.
--
--   Then the same data exist over $A_4$: there are $h'\in A_4\otimes_AB$ with $h'(1\otimes e)=h'$ and $\sigma'\colon C\to(A_4\otimes_AB)_{h'}$ compatible with the maps from $B$, with $h'\notin\mathfrak q$ for every prime $\mathfrak q$ of $A_4\otimes_AB$ over $\ker\chi_4$ and over $r$.
--
--   No finiteness or étaleness hypothesis is used in this statement, and $r$ is an arbitrary ideal. This bundle contains only this theorem.
-- source:
--   Elementary commutative algebra; no published statement was used. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_07.hex_b1.Def_WeilConjectures_Etale_FiniteEtaleRankOne
import Definitions.hex_b7.hex_b6.Def_WeilConjectures_Etale_RationalPointBaseChange
import Definitions.hex_7f.hex_b3.Def_WeilConjectures_Etale_ResidueFieldFractions

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Transport of a local section along a change of étale neighbourhood -/

open TensorProduct

namespace WeilConjectures.Etale

universe u

section Transport

variable {A₂ B₂ C : Type u} [CommRing A₂] [CommRing B₂] [CommRing C] [Algebra A₂ B₂] [Algebra B₂ C]
  (P₂ : Ideal A₂) [P₂.IsPrime]

set_option backward.isDefEq.respectTransparency false in

theorem transport_section {A₃ A₄ : Type u} [CommRing A₃] [CommRing A₄] [Algebra A₂ A₃]
    [Algebra A₂ A₄] (τ : A₃ →ₐ[A₂] A₄) (χ₃ : A₃ →ₐ[A₂] P₂.ResidueField)
    (χ₄ : A₄ →ₐ[A₂] P₂.ResidueField) (hτ : χ₄.comp τ = χ₃) (e : B₂) (r : Ideal B₂)
    (h : A₃ ⊗[A₂] B₂) (σ : C →+* Localization.Away h)
    (hσ : σ.comp (algebraMap B₂ C) = (algebraMap (A₃ ⊗[A₂] B₂) (Localization.Away h)).comp
        (Algebra.TensorProduct.includeRight (R := A₂) (A := A₃) (B := B₂)).toRingHom)
    (he : h * (1 ⊗ₜ e) = h)
    (hav : ∀ 𝔮 : Ideal (A₃ ⊗[A₂] B₂), 𝔮.IsPrime →
        𝔮.comap (algebraMap A₃ (A₃ ⊗[A₂] B₂)) = RingHom.ker χ₃.toRingHom →
        𝔮.comap (Algebra.TensorProduct.includeRight (R := A₂) (A := A₃) (B := B₂)).toRingHom = r →
        h ∉ 𝔮) :
    ∃ (h' : A₄ ⊗[A₂] B₂) (σ' : C →+* Localization.Away h'),
      σ'.comp (algebraMap B₂ C) = (algebraMap (A₄ ⊗[A₂] B₂) (Localization.Away h')).comp
        (Algebra.TensorProduct.includeRight (R := A₂) (A := A₄) (B := B₂)).toRingHom ∧
      h' * (1 ⊗ₜ e) = h' ∧
      ∀ 𝔮 : Ideal (A₄ ⊗[A₂] B₂), 𝔮.IsPrime →
        𝔮.comap (algebraMap A₄ (A₄ ⊗[A₂] B₂)) = RingHom.ker χ₄.toRingHom →
        𝔮.comap (Algebra.TensorProduct.includeRight (R := A₂) (A := A₄) (B := B₂)).toRingHom = r →
        h' ∉ 𝔮 := by
  let m : A₃ ⊗[A₂] B₂ →ₐ[A₂] A₄ ⊗[A₂] B₂ := Algebra.TensorProduct.map τ (AlgHom.id A₂ B₂)
  have hmr : ∀ b : B₂, m (1 ⊗ₜ b) = 1 ⊗ₜ b := fun b ↦ by simp [m]
  have hml : ∀ x : A₃, m (algebraMap A₃ _ x) = algebraMap A₄ _ (τ x) := fun x ↦ by
    simp [m, Algebra.TensorProduct.algebraMap_apply]
  refine ⟨m h, (Localization.awayMap m.toRingHom h).comp σ, ?_, ?_, ?_⟩
  · ext b
    have := congrArg (Localization.awayMap m.toRingHom h) (RingHom.congr_fun hσ b)
    simp only [RingHom.comp_apply] at this
    change Localization.awayMap m.toRingHom h (σ (algebraMap B₂ C b)) =
      algebraMap (A₄ ⊗[A₂] B₂) (Localization.Away (m h)) ((1 : A₄) ⊗ₜ b)
    rw [this, Localization.awayMap, IsLocalization.Away.map, IsLocalization.map_eq]
    simp [hmr]
  · rw [← hmr, ← map_mul, he]
  · intro 𝔮 h𝔮 hk hr𝔮 hh
    refine hav (𝔮.comap m.toRingHom) (Ideal.comap_isPrime _ _) ?_ ?_ hh
    · ext x
      simp only [Ideal.mem_comap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hml]
      rw [← Ideal.mem_comap, hk, RingHom.mem_ker, RingHom.mem_ker, ← hτ]
      rfl
    · ext b
      simp only [Ideal.mem_comap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        Algebra.TensorProduct.includeRight_apply, hmr]
      rw [← hr𝔮]
      rfl

end Transport

end WeilConjectures.Etale


