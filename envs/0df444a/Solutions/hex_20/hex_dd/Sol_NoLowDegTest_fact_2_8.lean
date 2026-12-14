-- Prove2me | solution 1 for NoLowDegTest.fact_2_8
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T06:42:13.886338+00:00
-- url     : https://prove2.me/submissions/2cff29c7-0a5a-482c-8a1f-5151a45bbe97

import Mathlib
import Definitions.hex_97.hex_e8.Def_NoLowDegTest_Basic

set_option autoImplicit false

open Matrix ComplexOrder

open NoLowDegTest

namespace P2M_20ddd6ab

lemma omegaPow_eq_std (q : ℕ) [NeZero q] (a : ZMod q) : omegaPow q a = ZMod.stdAddChar a := by
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]
  unfold omegaPow
  congr 1
  ring

lemma omegaPow_zero (q : ℕ) [NeZero q] : omegaPow q 0 = 1 := by
  rw [omegaPow_eq_std, AddChar.map_zero_eq_one]

lemma omegaPow_add (q : ℕ) [NeZero q] (a b : ZMod q) :
    omegaPow q (a + b) = omegaPow q a * omegaPow q b := by
  simp only [omegaPow_eq_std, AddChar.map_add_eq_mul]

lemma omegaPow_sum (q : ℕ) [NeZero q] {α : Type*} (s : Finset α) (f : α → ZMod q) :
    omegaPow q (∑ j ∈ s, f j) = ∏ j ∈ s, omegaPow q (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [omegaPow_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, omegaPow_add, ih]

lemma omegaPow_eq_one (q : ℕ) [NeZero q] (a : ZMod q) (h : omegaPow q a = 1) : a = 0 := by
  rw [omegaPow_eq_std, ← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := q))] at h
  exact ZMod.injective_stdAddChar h

open Classical in
lemma char_sum {ι : Type*} [Fintype ι] {q : ℕ} [Fact q.Prime]
    (V : Submodule (ZMod q) (ι → ZMod q)) [Fintype V] (ψ : (ι → ZMod q) →ₗ[ZMod q] ZMod q) :
    ∑ v : V, omegaPow q (ψ v) = if ∀ v ∈ V, ψ v = 0 then (Nat.card V : ℂ) else 0 := by
  split_ifs with h
  · have h1 : ∀ v : V, omegaPow q (ψ v) = 1 := fun v => by rw [h v v.2, omegaPow_zero]
    simp [h1, Nat.card_eq_fintype_card]
  · push Not at h
    obtain ⟨w, hwV, hw⟩ := h
    set S := ∑ v : V, omegaPow q (ψ v) with hSdef
    have hS : S = S * omegaPow q (ψ w) := by
      have h2 := Equiv.sum_comp (Equiv.addRight (⟨w, hwV⟩ : V)) (fun v : V => omegaPow q (ψ v))
      calc S = ∑ v : V, omegaPow q (ψ ((Equiv.addRight (⟨w, hwV⟩ : V)) v)) := by
            rw [hSdef]; exact h2.symm
        _ = ∑ v : V, omegaPow q (ψ v) * omegaPow q (ψ w) := by
            apply Finset.sum_congr rfl
            intro v _
            simp only [Equiv.coe_addRight, Submodule.coe_add, map_add, omegaPow_add]
        _ = S * omegaPow q (ψ w) := by rw [hSdef, Finset.sum_mul]
    have hne : omegaPow q (ψ w) ≠ 1 := fun h3 => hw (omegaPow_eq_one q _ h3)
    have h4 : S * (omegaPow q (ψ w) - 1) = 0 := by rw [mul_sub, ← hS, mul_one, sub_self]
    rcases mul_eq_zero.mp h4 with h5 | h5
    · exact h5
    · exact absurd (sub_eq_zero.mp h5) hne


open Classical in
lemma dephase_apply {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ℕ} [Fact q.Prime]
    (V : Submodule (ZMod q) (ι → ZMod q)) (t : ℕ) (σ : Matrix (Fin t → ι) (Fin t → ι) ℂ)
    (a b : Fin t → ι) :
    dephase V t σ a b = if ∀ v ∈ V, (∑ j, v (a j) - ∑ j, v (b j)) = 0 then σ a b else 0 := by
  let ψ : (ι → ZMod q) →ₗ[ZMod q] ZMod q :=
    (∑ j, LinearMap.proj (a j)) - (∑ j, LinearMap.proj (b j))
  have hψ : ∀ v : ι → ZMod q, ψ v = ∑ j, v (a j) - ∑ j, v (b j) := by
    intro v; simp [ψ]
  have hterm : ∀ v : ι → ZMod q, (∏ j, omegaPow q (v (a j))) * σ a b *
      (∏ j, omegaPow q (-v (b j))) = σ a b * omegaPow q (ψ v) := by
    intro v
    rw [hψ, sub_eq_add_neg, omegaPow_add, ← Finset.sum_neg_distrib, omegaPow_sum, omegaPow_sum]
    ring
  unfold dephase
  rw [Matrix.smul_apply, Matrix.sum_apply]
  simp only [Zt, Matrix.diagonal_mul, Matrix.mul_diagonal, Pi.neg_apply, hterm]
  rw [← Finset.mul_sum, char_sum V ψ]
  have hpos : (Nat.card V : ℂ) ≠ 0 := by
    have : 0 < Nat.card V := Nat.card_pos
    exact_mod_cast this.ne'
  simp only [hψ]
  by_cases h : ∀ v ∈ V, (∑ j, v (a j) - ∑ j, v (b j)) = 0
  · rw [if_pos h, if_pos h, smul_eq_mul]
    field_simp
  · rw [if_neg h, if_neg h]
    simp

end P2M_20ddd6ab

open P2M_20ddd6ab in
theorem solution {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ℕ} [Fact q.Prime]
    (V₁ V₂ V : Submodule (ZMod q) (ι → ZMod q)) (t : ℕ) :
    (dephase V₁ t ∘ dephase V₂ t = dephase V₂ t ∘ dephase V₁ t ∧
      dephase V₁ t ∘ dephase V₂ t = dephase (V₁ ⊔ V₂) t) ∧
    (dephase (⊤ : Submodule (ZMod q) (ι → ZMod q)) t =
        dephase (⊤ : Submodule (ZMod q) (ι → ZMod q)) t ∘ dephase V t ∧
      dephase (⊤ : Submodule (ZMod q) (ι → ZMod q)) t =
        dephase V t ∘ dephase (⊤ : Submodule (ZMod q) (ι → ZMod q)) t) := by
  classical
  have hsup : ∀ a b : Fin t → ι,
      (∀ v ∈ V₁ ⊔ V₂, (∑ j, v (a j) - ∑ j, v (b j)) = 0) ↔
        ((∀ v ∈ V₁, (∑ j, v (a j) - ∑ j, v (b j)) = 0) ∧
          (∀ v ∈ V₂, (∑ j, v (a j) - ∑ j, v (b j)) = 0)) := by
    intro a b
    let ψ : (ι → ZMod q) →ₗ[ZMod q] ZMod q :=
      (∑ j, LinearMap.proj (a j)) - (∑ j, LinearMap.proj (b j))
    have hψ : ∀ v : ι → ZMod q, ψ v = ∑ j, v (a j) - ∑ j, v (b j) := by
      intro v; simp [ψ]
    constructor
    · intro h
      exact ⟨fun v hv => h v (Submodule.mem_sup_left hv), fun v hv => h v (Submodule.mem_sup_right hv)⟩
    · rintro ⟨h1, h2⟩ v hv
      have hle : V₁ ⊔ V₂ ≤ LinearMap.ker ψ := by
        apply sup_le
        · intro x hx; rw [LinearMap.mem_ker, hψ]; exact h1 x hx
        · intro x hx; rw [LinearMap.mem_ker, hψ]; exact h2 x hx
      have := hle hv
      rw [LinearMap.mem_ker, hψ] at this
      exact this
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · funext σ; ext a b
    simp only [Function.comp_apply, dephase_apply]
    split_ifs <;> simp
  · funext σ; ext a b
    simp only [Function.comp_apply, dephase_apply]
    simp only [hsup a b]
    split_ifs <;> tauto
  · funext σ; ext a b
    simp only [Function.comp_apply, dephase_apply]
    split_ifs with h1 h2 <;> try rfl
    exact absurd (fun v _ => h1 v Submodule.mem_top) h2
  · funext σ; ext a b
    simp only [Function.comp_apply, dephase_apply]
    split_ifs with h1 h2 <;> try rfl
    exact absurd (fun v _ => h1 v Submodule.mem_top) h2
