-- Prove2me | solution 1 for AutobidInapprox.label_gadgets_glue_seq
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T02:22:41.851897+00:00
-- url     : https://prove2.me/submissions/77e9a01f-26a2-4493-afd3-f207d2e4af02

import Mathlib
import Definitions.hex_36.hex_58.Def_AutobidInapprox_Gadgets
import Definitions.hex_be.hex_2d.Def_AutobidInapprox_Sequence

noncomputable section
open Classical
open AutobidInapprox

namespace LGG

theorem ho_le {N S : Type} [Fintype N] [Fintype S] (I : Instance N S) (m : N → ℝ) (i : N)
    (j : S) {c : ℝ} (hc : 0 ≤ c) (h : ∀ i', i' ≠ i → I.bid m i' j ≤ c) :
    I.highestOther m i j ≤ c :=
  (Finset.fold_max_le _).2 ⟨hc, fun i' hi' => h i' (by simp at hi'; exact hi')⟩

theorem bid_le_ho {N S : Type} [Fintype N] [Fintype S] (I : Instance N S) (m : N → ℝ)
    {i i' : N} (h : i' ≠ i) (j : S) : I.bid m i' j ≤ I.highestOther m i j :=
  (Finset.le_fold_max _).2 (Or.inr ⟨i', by simp [h], le_rfl⟩)

theorem ho_nonneg {N S : Type} [Fintype N] [Fintype S] (I : Instance N S) (m : N → ℝ)
    (i : N) (j : S) : 0 ≤ I.highestOther m i j :=
  (Finset.le_fold_max _).2 (Or.inl le_rfl)

variable (d : ℕ) (L : Type) [Fintype L] (η M K : ℝ)

theorem val_nonneg (hη : 0 ≤ η) (hK : 0 ≤ K) (hM : 1 ≤ M) (σ : L) (j : Option L) :
    0 ≤ (labelGadget L η M K).val σ j := by
  cases j with
  | none => simp [labelGadget]; positivity
  | some σ' =>
    simp only [labelGadget, Option.elim]
    split_ifs <;> nlinarith

theorem gval_same (i : Fin d) (σ : L) (j : Option L) :
    (labelGadgets d L η M K).val (i, σ) (i, j) = (labelGadget L η M K).val σ j := by
  simp [labelGadgets]

theorem gval_ne {i i' : Fin d} (h : i' ≠ i) (σ : L) (j : Option L) :
    (labelGadgets d L η M K).val (i', σ) (i, j) = 0 := by
  simp [labelGadgets, h]

/-- The highest competing bid on item `(i, j)` in the glued instance equals the one in gadget `i`. -/
theorem ho_glue (hη : 0 ≤ η) (hK : 0 ≤ K) (hM : 1 ≤ M) (mm : Fin d → L → ℝ) (i : Fin d)
    (σ : L) (j : Option L) :
    (labelGadgets d L η M K).highestOther (fun p => mm p.1 p.2) (i, σ) (i, j) =
      (labelGadget L η M K).highestOther (mm i) σ j := by
  apply le_antisymm
  · apply ho_le _ _ _ _ (ho_nonneg _ _ _ _)
    rintro ⟨i', σ'⟩ hne
    by_cases hi : i' = i
    · subst hi
      have hσ : σ' ≠ σ := fun h => hne (by rw [h])
      have := bid_le_ho (labelGadget L η M K) (mm i') hσ j
      simpa [Instance.bid, gval_same] using this
    · simp only [Instance.bid, gval_ne d L η M K hi, mul_zero]
      exact ho_nonneg _ _ _ _
  · apply ho_le _ _ _ _ (ho_nonneg _ _ _ _)
    intro σ' hσ
    have hne : ((i, σ') : Fin d × L) ≠ (i, σ) := fun h => hσ (by cases h; rfl)
    have := bid_le_ho (labelGadgets d L η M K) (fun p => mm p.1 p.2) hne (i, j)
    simpa [Instance.bid, gval_same] using this

theorem sum_glue (i : Fin d) (f : Fin d × Option L → ℝ) (g : Option L → ℝ)
    (hf : ∀ j, f (i, j) = g j) (h0 : ∀ i' j, i' ≠ i → f (i', j) = 0) :
    ∑ q, f q = ∑ j, g j := by
  rw [Fintype.sum_prod_type, Finset.sum_eq_single i]
  · exact Finset.sum_congr rfl (fun j _ => hf j)
  · intro i' _ hi'
    exact Finset.sum_eq_zero (fun j _ => h0 i' j hi')
  · simp

end LGG

open LGG in
theorem solution (d : ℕ) (L : Type) [Fintype L] (η M K β : ℝ) (hη : 0 ≤ η)
    (hK : 0 ≤ K) (hM : 1 ≤ M) (T : ℕ) (hT : 1 ≤ T)
    (m : Fin d → ℕ → L → ℝ) (x : Fin d → ℕ → L → Option L → ℝ)
    (hseq : ∀ i, (labelGadget L η M K).IsSecondPriceSeq T β (m i) (x i)) :
    (labelGadgets d L η M K).IsSecondPriceSeq T β (fun t p => m p.1 t p.2)
      (fun t p q => if p.1 = q.1 then x p.1 t p.2 q.2 else 0) := by
  have hho : ∀ t (i : Fin d) σ j,
      (labelGadgets d L η M K).highestOther (fun p => m p.1 t p.2) (i, σ) (i, j) =
        (labelGadget L η M K).highestOther (m i t) σ j :=
    fun t i σ j => ho_glue d L η M K hη hK hM (fun i => m i t) i σ j
  refine ⟨hT, fun t ht => ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · rintro ⟨i, σ⟩
    exact ((hseq i).2.1 t ht).1 σ
  · rintro ⟨i, σ⟩ ⟨i', j⟩
    dsimp only
    split_ifs with h
    · subst h; exact ((hseq i).2.1 t ht).2.1 σ j
    · exact ⟨le_rfl, zero_le_one⟩
  · rintro ⟨i, σ⟩ ⟨i', j⟩ hx ⟨i'', σ''⟩
    dsimp only at hx
    split_ifs at hx with h
    · subst h
      have htop := ((hseq i).2.1 t ht).2.2.1 σ j hx
      have hmi : 0 ≤ m i t σ := le_trans zero_le_one (((hseq i).2.1 t ht).1 σ).1
      by_cases hi : i'' = i
      · subst hi
        have := htop σ''
        simpa [Instance.bid, gval_same] using this
      · simp only [Instance.bid, gval_ne d L η M K hi, mul_zero, gval_same]
        exact mul_nonneg hmi (val_nonneg L η M K hη hK hM σ j)
    · exact absurd hx (lt_irrefl 0)
  · rintro ⟨i, j⟩
    rw [Fintype.sum_prod_type, Finset.sum_eq_single i]
    · simpa using ((hseq i).2.1 t ht).2.2.2 j
    · intro i' _ hi'
      exact Finset.sum_eq_zero (fun σ _ => by simp [hi'])
    · simp
  · rintro ⟨i, σ⟩
    have hv : ∀ t, ∑ q, (if (i, σ).1 = q.1 then x (i, σ).1 t (i, σ).2 q.2 else 0) *
        (labelGadgets d L η M K).val (i, σ) q = ∑ j, x i t σ j * (labelGadget L η M K).val σ j :=
      fun t => sum_glue d L i _ _ (fun j => by simp [gval_same])
        (fun i' j hi' => by simp [Ne.symm hi'])
    have hp : ∀ t, ∑ q, (if (i, σ).1 = q.1 then x (i, σ).1 t (i, σ).2 q.2 else 0) *
        (labelGadgets d L η M K).highestOther (fun p => m p.1 t p.2) (i, σ) q =
          ∑ j, x i t σ j * (labelGadget L η M K).highestOther (m i t) σ j :=
      fun t => sum_glue d L i _ _ (fun j => by simp [hho t i σ j])
        (fun i' j hi' => by simp [Ne.symm hi'])
    simp only [hv, hp]
    exact (hseq i).2.2 σ
