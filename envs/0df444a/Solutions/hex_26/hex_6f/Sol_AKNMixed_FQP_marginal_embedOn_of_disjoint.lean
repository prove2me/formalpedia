-- Prove2me | solution 1 for AKNMixed.FQP.marginal_embedOn_of_disjoint
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T17:23:37.651076+00:00
-- url     : https://prove2.me/submissions/2ae3ab83-478c-44d2-be27-f31ad61bb784

import Mathlib
import Definitions.hex_fb.hex_b4.Def_QAlgorithms_Defs_Basic
import Definitions.hex_7e.hex_36.Def_QAlgorithms_Defs_Channel
import Definitions.hex_20.hex_41.Def_AKNMixed_FQP_embedOn
import Definitions.hex_7a.hex_31.Def_AKNMixed_FQP_marginal

open QAlgorithms AKNMixed.FQP

namespace MarginalEmbedOnAux

theorem overwrite_apply_mem {α : Type*} {k N : ℕ} (w : Fin k ↪ Fin N) (y : Fin N → α)
    (a : Fin k → α) (i : Fin k) : overwrite w y a (w i) = a i := by
  have h : ∃ j, w j = w i := ⟨i, rfl⟩
  simp only [overwrite, dif_pos h]
  exact congrArg a (w.injective h.choose_spec)

theorem overwrite_apply_not {α : Type*} {k N : ℕ} (w : Fin k ↪ Fin N) (y : Fin N → α)
    (a : Fin k → α) (x : Fin N) (hx : x ∉ Set.range w) : overwrite w y a x = y x := by
  have h : ¬ ∃ j, w j = x := hx
  simp only [overwrite, dif_neg h]

theorem overwrite_comp_self {α : Type*} {k N : ℕ} (w : Fin k ↪ Fin N) (y : Fin N → α)
    (a : Fin k → α) : overwrite w y a ∘ w = a := by
  funext i
  exact overwrite_apply_mem w y a i

theorem overwrite_overwrite {α : Type*} {k N : ℕ} (w : Fin k ↪ Fin N) (y : Fin N → α)
    (a c : Fin k → α) : overwrite w (overwrite w y a) c = overwrite w y c := by
  funext x
  by_cases h : x ∈ Set.range w
  · obtain ⟨i, rfl⟩ := h
    rw [overwrite_apply_mem, overwrite_apply_mem]
  · rw [overwrite_apply_not w _ _ _ h, overwrite_apply_not w _ _ _ h,
      overwrite_apply_not w _ _ _ h]

theorem overwrite_self {α : Type*} {k N : ℕ} (w : Fin k ↪ Fin N) (y : Fin N → α) :
    overwrite w y (y ∘ w) = y := by
  funext x
  by_cases h : x ∈ Set.range w
  · obtain ⟨i, rfl⟩ := h
    rw [overwrite_apply_mem]; rfl
  · rw [overwrite_apply_not w _ _ _ h]

theorem overwrite_comp_disj {α : Type*} {k₁ k₂ N : ℕ} (w₁ : Fin k₁ ↪ Fin N)
    (w₂ : Fin k₂ ↪ Fin N) (hw : Disjoint (Set.range w₁) (Set.range w₂)) (y : Fin N → α)
    (a : Fin k₁ → α) : overwrite w₁ y a ∘ w₂ = y ∘ w₂ := by
  funext j
  exact overwrite_apply_not w₁ y a (w₂ j) (Set.disjoint_right.mp hw ⟨j, rfl⟩)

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

/-- Split a sum over all configurations into the part on `w` and the part off `w`. -/
theorem sum_split {k N : ℕ} (w : Fin k ↪ Fin N) (F : Qubits N → ℂ) :
    ∑ y : Qubits N, F y =
      ∑ y : Qubits N, if y ∘ w = (fun _ => false) then ∑ c : Qubits k, F (overwrite w y c)
        else 0 := by
  rw [← Finset.sum_filter, ← Finset.sum_product']
  symm
  refine Finset.sum_nbij' (fun p => overwrite w p.1 p.2)
    (fun y => (overwrite w y (fun _ => false), y ∘ w)) ?_ ?_ ?_ ?_ ?_
  · intros; exact Finset.mem_univ _
  · intro y _
    simp [Finset.mem_product, overwrite_comp_self]
  · rintro ⟨y, c⟩ hp
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ,
      true_and] at hp
    simp only [overwrite_overwrite, overwrite_comp_self, Prod.mk.injEq, and_true]
    rw [← hp.1, overwrite_self]
  · intro y _
    simp only [overwrite_overwrite, overwrite_self]
  · intros; rfl

end MarginalEmbedOnAux

open MarginalEmbedOnAux in
theorem solution {N k b : ℕ} (w : Fin k ↪ Fin N) (B : Fin b ↪ Fin N)
    (hwB : Disjoint (Set.range w) (Set.range B)) (T : Superop (Qubits k) (Qubits k))
    (hlin : IsLinearMap ℂ T) (htr : ∀ X : Matrix (Qubits k) (Qubits k) ℂ, (T X).trace = X.trace)
    (ρ : Matrix (Qubits N) (Qubits N) ℂ) :
    marginal B (embedOn w T ρ) = marginal B ρ := by
  ext a e
  simp only [marginal, Matrix.of_apply]
  refine (sum_split w _).trans (Eq.trans ?_ (sum_split w _).symm)
  refine Finset.sum_congr rfl fun y _ => ?_
  split_ifs with hy
  · simp only [embedOn, Matrix.of_apply, overwrite_comp_disj w B hwB,
      overwrite_comp_disj B w hwB.symm, overwrite_comp_self, overwrite_overwrite]
    by_cases ha : y ∘ B = a
    · simp only [ha, if_true]
      have h := htr (Matrix.of fun a' b' => ρ (overwrite w y a') (overwrite B (overwrite w y b') e))
      simp only [Matrix.trace, Matrix.diag, Matrix.of_apply] at h
      rw [← h]
      refine Finset.sum_congr rfl fun c _ => ?_
      congr 2
      ext a' b'
      simp only [overwrite_comm w B hwB, overwrite_overwrite]
    · simp [ha]
  · rfl
