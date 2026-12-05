-- Prove2me | Definitions.hex_71.hex_eb.Def_WeilConjectures_P1Proper_TensorBaseChangeLimitHeavy2
-- name    : WeilConjectures_P1Proper_TensorBaseChangeLimitHeavy2
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T19:25:06.443726+00:00
-- url     : https://prove2.me/theorems/71ebc412-3137-5910-a173-1b3c80713a16
-- title:
--   Finiteness descends to a finitely generated subalgebra
-- statement:
--   In the setting of `P1Proper_TensorBaseChangeLimitHeavy1`, if $(R\otimes_{R_0}B)\otimes_RS$ is finite over $R\otimes_{R_0}B$, then finiteness already holds over $R\otimes_{R_0}T'$ for a finitely generated subalgebra $T$ and all $T'\supseteq T$ (`exists_fg_finite`).
--
--   **Formalization Note.** Companion file of `WeilConjectures_P1Proper_TensorBaseChangeLimit`: it holds the results of that file whose proofs use separately published theorems (imported as statements), so that the main file stays free of them.
-- source:
--   EGA IV₃, 8.10.5; not checked in the PDF. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Theorems.hex_8b.hex_ff.Thm_WeilConjectures_P1Proper_LimitDescent_exists_fg_eq_zero_finset
import Theorems.hex_40.hex_8e.Thm_WeilConjectures_P1Proper_LimitDescent_exists_fg_lift_finset
import Mathlib
import Definitions.hex_80.hex_92.Def_WeilConjectures_P1Proper_TensorBaseChangeLimit

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Finiteness descends to a finitely generated subalgebra -/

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

theorem exists_fg_finite [Algebra.FiniteType R S]
    (h : Module.Finite (R ⊗[R₀] B) ((R ⊗[R₀] B) ⊗[R] S)) :
    ∃ T : Subalgebra R₀ B, T.FG ∧ ∀ T' : Subalgebra R₀ B, T ≤ T' →
      Module.Finite (R ⊗[R₀] T') ((R ⊗[R₀] T') ⊗[R] S) := by
  classical
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := R) (A := S)
  have hint : ∀ y : S, IsIntegral (R ⊗[R₀] B) ((1 : R ⊗[R₀] B) ⊗ₜ[R] y) := fun y ↦
    Algebra.IsIntegral.isIntegral _
  choose p hpm hp using hint

  let D : ℕ := s.sup fun y ↦ (p y).natDegree
  obtain ⟨T₁, -, hT₁, hlift⟩ := exists_fg_lift_finset (R := R) (Subalgebra.fg_bot (R := R₀) (A := B))
    (s ×ˢ Finset.range D) fun yi ↦ (p yi.1).coeff yi.2
  choose! x hx using hlift
  have hq : ∀ y ∈ s, ∃ q : Polynomial (R ⊗[R₀] T₁), q.Monic ∧
      q.map (rmap (R := R) T₁.val).toRingHom = p y := by
    intro y hy
    refine exists_monic_map_eq (p y) (hpm y) (fun i ↦ x (y, i)) fun i hi ↦ hx (y, i) ?_
    refine Finset.mem_product.mpr ⟨hy, Finset.mem_range.mpr (hi.trans_le ?_)⟩
    exact Finset.le_sup (f := fun y ↦ (p y).natDegree) hy
  choose! q hqm hqp using hq

  obtain ⟨T₂, h₁₂, hT₂, hzero⟩ := exists_fg_eq_zero_finset (R := R) S hT₁ s
    (fun y ↦ Polynomial.aeval ((1 : R ⊗[R₀] T₁) ⊗ₜ[R] y) (q y)) fun y hy ↦ by
      rw [← smap_apply_eq_rTensor, smap_aeval, hqp y hy]
      exact hp y
  refine ⟨T₂, hT₂, fun T' hT' ↦ ?_⟩
  have hint' : ∀ y ∈ s, IsIntegral (R ⊗[R₀] T') ((1 : R ⊗[R₀] T') ⊗ₜ[R] y) := by
    intro y hy
    refine ⟨((q y).map (rmap (R := R) (Subalgebra.inclusion (h₁₂.trans hT'))).toRingHom),
      (hqm y hy).map _, ?_⟩
    rw [← Polynomial.aeval_def, ← smap_aeval, smap_apply_eq_rTensor,
      ← rTensor_rmap_inclusion_trans S h₁₂ hT', hzero y hy, map_zero]
  have htop : Algebra.adjoin (R ⊗[R₀] T')
      (((1 : R ⊗[R₀] T') ⊗ₜ[R] ·) '' (s : Set S)) = ⊤ :=
    Algebra.TensorProduct.adjoin_one_tmul_image_eq_top _ hs
  have hfg := fg_adjoin_of_finite (R := R ⊗[R₀] T') (A := (R ⊗[R₀] T') ⊗[R] S)
    (s.finite_toSet.image ((1 : R ⊗[R₀] T') ⊗ₜ[R] ·)) (by
    rintro _ ⟨y, hy, rfl⟩
    exact hint' y hy)
  rw [htop] at hfg
  exact ⟨by simpa [Algebra.top_toSubmodule] using hfg⟩

end Steps

section Unramified

attribute [local instance] Algebra.TensorProduct.rightAlgebra

variable {R₀ : Type u} [CommRing R₀] {B : Type u} [CommRing B] [Algebra R₀ B]
  {R : Type u} [CommRing R] [Algebra R₀ R]
  {S : Type u} [CommRing S] [Algebra R S] [Algebra R₀ S] [IsScalarTower R₀ R S]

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


