-- Prove2me | Definitions.hex_33.hex_e2.Def_WeilConjectures_P1Proper_TensorBaseChangeLimitHeavy1
-- name    : WeilConjectures_P1Proper_TensorBaseChangeLimitHeavy1
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T19:14:30.685098+00:00
-- url     : https://prove2.me/theorems/33e25614-a8a5-524d-a2a9-673247806418
-- title:
--   Formal unramifiedness descends to a finitely generated subalgebra
-- statement:
--   Let $R_0$ be noetherian, $R$ a finite type $R_0$-algebra, $S$ a finite type $R$-algebra and $B$ an $R_0$-algebra. If $(R\otimes_{R_0}B)\otimes_RS$ is formally unramified over $R\otimes_{R_0}B$, there is a finitely generated $R_0$-subalgebra $T\subseteq B$ such that the same holds over $R\otimes_{R_0}T'$ for every $T'\supseteq T$ (`exists_fg_formallyUnramified`).
--
--   **Formalization Note.** Companion file of `WeilConjectures_P1Proper_TensorBaseChangeLimit`: it holds the results of that file whose proofs use separately published theorems (imported as statements), so that the main file stays free of them.
-- source:
--   EGA IV₄, 17.7.8 (ii); not checked in the PDF. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Theorems.hex_8b.hex_ff.Thm_WeilConjectures_P1Proper_LimitDescent_exists_fg_eq_zero_finset
import Mathlib
import Definitions.hex_80.hex_92.Def_WeilConjectures_P1Proper_TensorBaseChangeLimit

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Formal unramifiedness descends to a finitely generated subalgebra -/

noncomputable section

open TensorProduct

namespace WeilConjectures.P1Proper.LimitDescent

universe u

section Limits

variable {R₀ : Type u} [CommRing R₀] {B : Type u} [CommRing B] [Algebra R₀ B]
  {R : Type u} [CommRing R] [Algebra R₀ R]

end Limits

section Steps

variable {R₀ : Type u} [CommRing R₀] {B : Type u} [CommRing B] [Algebra R₀ B]
  {R : Type u} [CommRing R] [Algebra R₀ R]
  {S : Type u} [CommRing S] [Algebra R S] [Algebra R₀ S] [IsScalarTower R₀ R S]

end Steps

section Unramified

attribute [local instance] Algebra.TensorProduct.rightAlgebra

variable {R₀ : Type u} [CommRing R₀] {B : Type u} [CommRing B] [Algebra R₀ B]
  {R : Type u} [CommRing R] [Algebra R₀ R]
  {S : Type u} [CommRing S] [Algebra R S] [Algebra R₀ S] [IsScalarTower R₀ R S]

theorem exists_fg_formallyUnramified [Algebra.FiniteType R S]
    (h : Algebra.FormallyUnramified (R ⊗[R₀] B) ((R ⊗[R₀] B) ⊗[R] S)) :
    ∃ T : Subalgebra R₀ B, T.FG ∧ ∀ T' : Subalgebra R₀ B, T ≤ T' →
      Algebra.FormallyUnramified (R ⊗[R₀] T') ((R ⊗[R₀] T') ⊗[R] S) := by
  classical
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := R) (A := S)
  have hB : ∀ y : S, (1 : R ⊗[R₀] B) ⊗ₜ[R] KaehlerDifferential.D R S y = 0 := by
    intro y
    apply (KaehlerDifferential.tensorKaehlerEquivBase R (R ⊗[R₀] B) S
      ((R ⊗[R₀] B) ⊗[R] S)).injective
    exact Subsingleton.elim _ _
  obtain ⟨T, h₀, hT, hzero⟩ := exists_fg_eq_zero_finset (R := R) (Ω[S⁄R])
    (Subalgebra.fg_bot (R := R₀) (A := B)) s
    (fun y ↦ (1 : R ⊗[R₀] (⊥ : Subalgebra R₀ B)) ⊗ₜ[R] KaehlerDifferential.D R S y)
    fun y _ ↦ by rw [rTensor_rmap_one_tmul]; exact hB y
  refine ⟨T, hT, fun T' hT' ↦ ?_⟩
  have hD : ∀ y ∈ s, KaehlerDifferential.D (R ⊗[R₀] T') ((R ⊗[R₀] T') ⊗[R] S)
      ((1 : R ⊗[R₀] T') ⊗ₜ[R] y) = 0 := by
    intro y hy
    rw [← tensorKaehlerEquivBase_one_tmul_D]
    have h2 := congrArg (LinearMap.rTensor (Ω[S⁄R])
      (rmap (R := R) (Subalgebra.inclusion hT')).toLinearMap) (hzero y hy)
    rw [map_zero, rTensor_rmap_inclusion_trans, rTensor_rmap_one_tmul] at h2
    rw [h2, map_zero]
  have hzeroD : ∀ z, KaehlerDifferential.D (R ⊗[R₀] T') ((R ⊗[R₀] T') ⊗[R] S) z = 0 := by
    intro z
    have hadj := Algebra.TensorProduct.adjoin_one_tmul_image_eq_top (A := R ⊗[R₀] T') _ hs
    have hz : z ∈ Algebra.adjoin (R ⊗[R₀] T') (((1 : R ⊗[R₀] T') ⊗ₜ[R] ·) '' (s : Set S)) := by
      rw [hadj]; trivial
    have := Derivation.eqOn_adjoin (D1 := KaehlerDifferential.D (R ⊗[R₀] T')
      ((R ⊗[R₀] T') ⊗[R] S)) (D2 := 0) (s := ((1 : R ⊗[R₀] T') ⊗ₜ[R] ·) '' (s : Set S))
      (by rintro _ ⟨y, hy, rfl⟩; exact hD y hy) hz
    simpa using this
  exact formallyUnramified_of_D_eq_zero hzeroD

end Unramified

section Flat

variable {R₀ : Type u} [CommRing R₀] {B : Type u} [CommRing B] [Algebra R₀ B]
  {R : Type u} [CommRing R] [Algebra R₀ R]
  {S : Type u} [CommRing S] [Algebra R S]

end Flat

section Main

variable {R₀ : Type u} [CommRing R₀] {B : Type u} [CommRing B] [Algebra R₀ B]
  {R : Type u} [CommRing R] [Algebra R₀ R]
  {S : Type u} [CommRing S] [Algebra R S]

end Main

end WeilConjectures.P1Proper.LimitDescent


