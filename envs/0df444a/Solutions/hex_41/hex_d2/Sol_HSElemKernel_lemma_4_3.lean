-- Prove2me | solution 1 for HSElemKernel.lemma_4_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T07:35:48.739522+00:00
-- url     : https://prove2.me/submissions/7727712d-2c4f-4b23-ab08-2ae1a930604d

import Mathlib
import Definitions.hex_c5.hex_17.Def_HSElemKernel_represented

open HSElemKernel

open Classical in
theorem solution {α : Type} (F : TwoLevelHash α) {ℓ : ℕ} (γ : α → Fin ℓ → Bool)
    (W : Finset α) (hγ : Set.InjOn γ (W : Set α)) (σ : Fin F.B → Fin F.t)
    (a : Fin F.B → Fin F.q2 → Bool) (z : Fin F.B → Fin F.q2 → Fin ℓ → Bool) :
    (∀ (c : Fin F.B) (j : Fin F.q2), ∀ u ∈ W, ∀ v ∈ W,
        (F.h u, F.g (σ (F.h u)) u) = (c, j) → (F.h v, F.g (σ (F.h v)) v) = (c, j) →
        represented F γ σ a z u → represented F γ σ a z v → u = v) ∧
      (W.filter (represented F γ σ a z)).card ≤ ∑ c, ∑ j, (a c j).toNat := by
  have part1 : ∀ (c : Fin F.B) (j : Fin F.q2), ∀ u ∈ W, ∀ v ∈ W,
      (F.h u, F.g (σ (F.h u)) u) = (c, j) → (F.h v, F.g (σ (F.h v)) v) = (c, j) →
      represented F γ σ a z u → represented F γ σ a z v → u = v := by
    intro c j u hu v hv huc hvc hru hrv
    apply hγ (Finset.mem_coe.mpr hu) (Finset.mem_coe.mpr hv)
    funext β
    have hp := huc.trans hvc.symm
    rw [← hru.2 β, ← hrv.2 β]
    exact congrArg (fun p : Fin F.B × Fin F.q2 => z p.1 p.2 β) hp
  refine ⟨part1, ?_⟩
  have hcnt : (Finset.univ.filter fun p : Fin F.B × Fin F.q2 => a p.1 p.2 = true).card =
      ∑ c, ∑ j, (a c j).toNat := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun c _ => Finset.sum_congr rfl (fun j _ => ?_))
    cases a c j <;> rfl
  rw [← hcnt]
  refine Finset.card_le_card_of_injOn (fun v => (F.h v, F.g (σ (F.h v)) v)) ?_ ?_
  · intro v hv
    simp only [Finset.coe_filter, Set.mem_setOf_eq] at hv
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq]
    exact hv.2.1
  · intro u hu v hv huv
    simp only [Finset.coe_filter, Set.mem_setOf_eq] at hu hv
    exact part1 _ _ u hu.1 v hv.1 rfl huv.symm hu.2 hv.2
