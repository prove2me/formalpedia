-- Prove2me | solution 1 for AutobidInapprox.label_gadget_seq_revenue_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T01:10:26.140922+00:00
-- url     : https://prove2.me/submissions/315d5e25-03c2-49fe-99b0-cdacffbcb099

import Mathlib
import Definitions.hex_36.hex_58.Def_AutobidInapprox_Gadgets
import Definitions.hex_be.hex_2d.Def_AutobidInapprox_Sequence
import Theorems.hex_d5.hex_40.Thm_AutobidInapprox_seq_revenue_le_welfare

noncomputable section
open Classical
open AutobidInapprox

namespace LGR

/-- The largest value of item `j` in the label gadget. -/
def vmax (η M K : ℝ) {L : Type} (j : Option L) : ℝ :=
  match j with
  | none => η * K
  | some _ => η * M

theorem val_le {L : Type} (η M K : ℝ) (hη : 0 ≤ η) (hM : 1 ≤ M) (σ : L) (j : Option L) :
    (labelGadget L η M K).val σ j ≤ vmax η M K j := by
  cases j with
  | none => simp [labelGadget, vmax]
  | some σ' =>
    simp only [labelGadget, vmax, Option.elim]
    split_ifs
    · exact le_rfl
    · nlinarith

theorem val_nonneg {L : Type} (η M K : ℝ) (hη : 0 ≤ η) (hM : 1 ≤ M) (hK : 0 ≤ K) (σ : L)
    (j : Option L) : 0 ≤ (labelGadget L η M K).val σ j := by
  cases j with
  | none => simp only [labelGadget, Option.elim]; positivity
  | some σ' =>
    simp only [labelGadget, Option.elim]
    split_ifs <;> nlinarith

theorem sum_vmax (L : Type) [Fintype L] (η M K : ℝ) :
    ∑ j : Option L, vmax η M K j = η * ((Fintype.card L : ℝ) * M + K) := by
  rw [Fintype.sum_option]
  simp only [vmax, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

end LGR

open LGR in
theorem solution (L : Type) [Fintype L] (η M K : ℝ) (hη : 0 ≤ η)
    (hM : 1 ≤ M) (T : ℕ) (β : ℝ) (m : ℕ → L → ℝ) (x : ℕ → L → Option L → ℝ)
    (h : (labelGadget L η M K).IsSecondPriceSeq T β m x) :
    (labelGadget L η M K).seqRevenue T m x ≤
      η * ((Fintype.card L : ℝ) * M + K) + (Fintype.card L : ℝ) * β := by
  have h1 := seq_revenue_le_welfare (labelGadget L η M K) T β m x h
  obtain ⟨hT, hseq, -⟩ := h
  have hround : ∀ t ∈ Finset.Icc 1 T,
      ∑ i, ∑ j, x t i j * (labelGadget L η M K).val i j ≤ η * ((Fintype.card L : ℝ) * M + K) := by
    intro t ht
    obtain ⟨-, hx, -, hsum⟩ := hseq t ht
    rw [Finset.sum_comm, ← sum_vmax L η M K]
    apply Finset.sum_le_sum
    intro j _
    calc ∑ i, x t i j * (labelGadget L η M K).val i j
        ≤ ∑ i, x t i j * vmax η M K j :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (val_le η M K hη hM i j) (hx i j).1
      _ = vmax η M K j := by rw [← Finset.sum_mul, hsum j, one_mul]
  have hTpos : (0 : ℝ) < T := by exact_mod_cast hT
  have hw : (labelGadget L η M K).seqWelfare T x ≤ η * ((Fintype.card L : ℝ) * M + K) := by
    unfold Instance.seqWelfare
    have := Finset.sum_le_sum hround
    rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul] at this
    have hc : ((T + 1 - 1 : ℕ) : ℝ) = T := by simp
    rw [hc] at this
    rw [one_div, inv_mul_le_iff₀ hTpos]
    linarith
  linarith
