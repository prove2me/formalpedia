-- Prove2me | solution 1 for AKNMixed.FQP.embedOn_comm
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T17:22:22.626728+00:00
-- url     : https://prove2.me/submissions/7fd040fd-6354-4b0e-b404-1ee231a331fb

import Mathlib
import Definitions.hex_fb.hex_b4.Def_QAlgorithms_Defs_Basic
import Definitions.hex_7e.hex_36.Def_QAlgorithms_Defs_Channel
import Definitions.hex_20.hex_41.Def_AKNMixed_FQP_embedOn

open QAlgorithms AKNMixed.FQP

namespace EmbedOnCommAux

theorem overwrite_apply_mem {α : Type*} {k N : ℕ} (w : Fin k ↪ Fin N) (y : Fin N → α)
    (a : Fin k → α) (i : Fin k) : overwrite w y a (w i) = a i := by
  have h : ∃ j, w j = w i := ⟨i, rfl⟩
  simp only [overwrite, dif_pos h]
  exact congrArg a (w.injective h.choose_spec)

theorem overwrite_apply_not {α : Type*} {k N : ℕ} (w : Fin k ↪ Fin N) (y : Fin N → α)
    (a : Fin k → α) (x : Fin N) (hx : x ∉ Set.range w) : overwrite w y a x = y x := by
  have h : ¬ ∃ j, w j = x := hx
  simp only [overwrite, dif_neg h]

theorem overwrite_comp_disj {α : Type*} {k₁ k₂ N : ℕ} (w₁ : Fin k₁ ↪ Fin N)
    (w₂ : Fin k₂ ↪ Fin N) (hw : Disjoint (Set.range w₁) (Set.range w₂)) (y : Fin N → α)
    (a : Fin k₁ → α) : overwrite w₁ y a ∘ w₂ = y ∘ w₂ := by
  funext j
  exact overwrite_apply_not w₁ y a (w₂ j)
    (Set.disjoint_right.mp hw ⟨j, rfl⟩)

theorem overwrite_comm {α : Type*} {k₁ k₂ N : ℕ} (w₁ : Fin k₁ ↪ Fin N)
    (w₂ : Fin k₂ ↪ Fin N) (hw : Disjoint (Set.range w₁) (Set.range w₂)) (y : Fin N → α)
    (a : Fin k₁ → α) (c : Fin k₂ → α) :
    overwrite w₂ (overwrite w₁ y a) c = overwrite w₁ (overwrite w₂ y c) a := by
  funext x
  by_cases h₁ : x ∈ Set.range w₁
  · obtain ⟨i, rfl⟩ := h₁
    rw [overwrite_apply_mem, overwrite_apply_not w₂ _ _ _ (Set.disjoint_left.mp hw ⟨i, rfl⟩),
      overwrite_apply_mem]
  · rw [overwrite_apply_not w₁ _ _ _ h₁]
    by_cases h₂ : x ∈ Set.range w₂
    · obtain ⟨j, rfl⟩ := h₂
      rw [overwrite_apply_mem, overwrite_apply_mem]
    · rw [overwrite_apply_not w₂ _ _ _ h₂, overwrite_apply_not w₂ _ _ _ h₂,
        overwrite_apply_not w₁ _ _ _ h₁]

theorem linear_entry {ι : Type*} [Fintype ι] [DecidableEq ι] (T : Superop ι ι)
    (h : IsLinearMap ℂ T) (M : Matrix ι ι ℂ) (r s : ι) :
    T M r s = ∑ a, ∑ b, M a b * T (Matrix.single a b 1) r s := by
  let φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ := IsLinearMap.mk' T h
  have hM : M = ∑ a, ∑ b, M a b • Matrix.single a b (1 : ℂ) := by
    conv_lhs => rw [Matrix.matrix_eq_sum_single M]
    simp [Matrix.smul_single]
  have : T M = φ M := rfl
  conv_lhs => rw [this, hM]
  simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rfl

theorem comm_aux {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (T₁ : Superop ι ι) (T₂ : Superop κ κ) (h₁ : IsLinearMap ℂ T₁) (h₂ : IsLinearMap ℂ T₂)
    (F : ι → ι → κ → κ → ℂ) (r s : ι) (p q : κ) :
    T₁ (Matrix.of fun a b => T₂ (Matrix.of fun c d => F a b c d) p q) r s =
      T₂ (Matrix.of fun c d => T₁ (Matrix.of fun a b => F a b c d) r s) p q := by
  obtain ⟨t₁, e₁⟩ : ∃ t : ι → ι → ℂ, ∀ M : Matrix ι ι ℂ, T₁ M r s = ∑ a, ∑ b, M a b * t a b :=
    ⟨_, fun M => linear_entry T₁ h₁ M r s⟩
  obtain ⟨t₂, e₂⟩ : ∃ t : κ → κ → ℂ, ∀ M : Matrix κ κ ℂ, T₂ M p q = ∑ c, ∑ d, M c d * t c d :=
    ⟨_, fun M => linear_entry T₂ h₂ M p q⟩
  simp only [e₁, e₂, Matrix.of_apply, Finset.sum_mul]
  calc _ = ∑ a, ∑ c, ∑ d, ∑ b, F a b c d * t₂ c d * t₁ a b := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun c _ => Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ d, ∑ b, F a b c d * t₂ c d * t₁ a b := Finset.sum_comm
    _ = _ := by
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun d _ => ?_
          refine Finset.sum_congr rfl fun a _ => ?_
          refine Finset.sum_congr rfl fun b _ => ?_
          ring

end EmbedOnCommAux

open EmbedOnCommAux in
theorem solution {N k₁ k₂ : ℕ} (w₁ : Fin k₁ ↪ Fin N) (w₂ : Fin k₂ ↪ Fin N)
    (hw : Disjoint (Set.range w₁) (Set.range w₂))
    (T₁ : Superop (Qubits k₁) (Qubits k₁)) (T₂ : Superop (Qubits k₂) (Qubits k₂))
    (h₁ : IsLinearMap ℂ T₁) (h₂ : IsLinearMap ℂ T₂) :
    embedOn w₁ T₁ ∘ embedOn w₂ T₂ = embedOn w₂ T₂ ∘ embedOn w₁ T₁ := by
  funext X
  ext y z
  simp only [Function.comp_apply, embedOn, Matrix.of_apply,
    overwrite_comp_disj w₁ w₂ hw, overwrite_comp_disj w₂ w₁ hw.symm,
    overwrite_comm w₁ w₂ hw]
  exact comm_aux T₁ T₂ h₁ h₂ _ _ _ _ _
