-- Prove2me | solution 1 for AutobidInapprox.seq_opt_welfare_eq_opt
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T05:41:45.425161+00:00
-- url     : https://prove2.me/submissions/6c2d5a6e-6d8a-400e-b9b2-46b0587925cb

import Mathlib
import Definitions.hex_be.hex_2d.Def_AutobidInapprox_Sequence
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Theorems.hex_69.hex_91.Thm_AutobidInapprox_seq_welfare_le_opt

noncomputable section
open Classical
open AutobidInapprox

namespace SOWO

variable {N S : Type} [Fintype N] [Fintype S] [Nonempty N]

/-- a highest-value bidder for each item -/
def win (I : Instance N S) (j : S) : N :=
  Classical.choose (Finset.exists_max_image Finset.univ (fun i => I.val i j) Finset.univ_nonempty)

theorem win_spec (I : Instance N S) (j : S) (i : N) : I.val i j ≤ I.val (win I j) j :=
  (Classical.choose_spec (Finset.exists_max_image Finset.univ (fun i => I.val i j)
    Finset.univ_nonempty)).2 i (Finset.mem_univ _)

def xo (I : Instance N S) : N → S → ℝ := fun i j => if i = win I j then 1 else 0

theorem xo_alloc (I : Instance N S) : IsAllocation (xo I) := by
  refine ⟨fun i j => ?_, fun j => ?_⟩
  · unfold xo; split_ifs <;> norm_num
  · unfold xo; simp [Finset.sum_ite_eq']

theorem welfare_xo (I : Instance N S) : I.welfare (xo I) = ∑ j, I.val (win I j) j := by
  unfold Instance.welfare xo
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [ite_mul, Finset.sum_ite_eq']

theorem welfare_le (I : Instance N S) (y : N → S → ℝ) (hy : IsAllocation y) :
    I.welfare y ≤ ∑ j, I.val (win I j) j := by
  unfold Instance.welfare
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun j _ => ?_
  calc ∑ i, y i j * I.val i j ≤ ∑ i, y i j * I.val (win I j) j :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (win_spec I j i) (hy.1 i j).1
    _ = I.val (win I j) j := by rw [← Finset.sum_mul, hy.2 j, one_mul]

theorem opt_eq (I : Instance N S) : I.optAllocWelfare = I.welfare (xo I) := by
  unfold Instance.optAllocWelfare
  refine IsGreatest.csSup_eq ⟨⟨xo I, xo_alloc I, rfl⟩, ?_⟩
  rintro w ⟨y, hy, rfl⟩
  rw [welfare_xo]; exact welfare_le I y hy

theorem highestOther_one_le (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (j : S) :
    I.highestOther (fun _ => (1 : ℝ)) (win I j) j ≤ I.val (win I j) j := by
  unfold Instance.highestOther
  refine (Finset.fold_max_le _).2 ⟨hv _ _, fun i' _ => ?_⟩
  unfold Instance.bid; rw [one_mul]; exact win_spec I j i'

end SOWO

open SOWO

theorem solution {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (hM : 1 ≤ I.M) (T : ℕ) (hT : 1 ≤ T)
    (β : ℝ) (hβ : 0 ≤ β) :
    (∃ m x, I.IsSecondPriceSeq T β m x ∧ I.seqWelfare T x = I.optAllocWelfare) ∧
      sSup {w | ∃ m x, I.IsSecondPriceSeq T β m x ∧ w = I.seqWelfare T x} = I.optAllocWelfare := by
  have hTp : (0 : ℝ) < T := by exact_mod_cast (show 0 < T by omega)
  have hcard : ((Finset.Icc 1 T).card : ℝ) = T := by simp
  set m : ℕ → N → ℝ := fun _ _ => 1 with hm
  set x : ℕ → N → S → ℝ := fun _ => xo I with hx
  -- per-item RoS
  have hitem : ∀ i j, xo I i j * I.highestOther (fun _ => (1 : ℝ)) i j ≤ xo I i j * I.val i j := by
    intro i j
    unfold xo
    split_ifs with h
    · subst h; simpa using highestOther_one_le I hv j
    · simp
  have hseq : I.IsSecondPriceSeq T β m x := by
    refine ⟨hT, fun t _ => ⟨fun i => ⟨le_refl _, hM⟩, (xo_alloc I).1, fun i j hpos => ?_,
      (xo_alloc I).2⟩, fun i => ?_⟩
    · have : i = win I j := by
        by_contra h; simp [hx, xo, h] at hpos
      subst this
      intro i'
      unfold Instance.bid; simp only [hm, one_mul]; exact win_spec I j i'
    · have hs : ∑ t ∈ Finset.Icc 1 T, ∑ j, x t i j * I.highestOther (m t) i j ≤
          ∑ t ∈ Finset.Icc 1 T, ∑ j, x t i j * I.val i j :=
        Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun j _ => hitem i j
      have h1T : (0 : ℝ) ≤ 1 / (T : ℝ) := by positivity
      have := mul_le_mul_of_nonneg_left hs h1T
      linarith
  have hW : I.seqWelfare T x = I.optAllocWelfare := by
    rw [opt_eq]
    unfold Instance.seqWelfare
    simp only [hx, Finset.sum_const, nsmul_eq_mul, hcard]
    unfold Instance.welfare
    field_simp
  refine ⟨⟨m, x, hseq, hW⟩, ?_⟩
  refine IsGreatest.csSup_eq ⟨⟨m, x, hseq, hW.symm⟩, ?_⟩
  rintro w ⟨m', x', h', rfl⟩
  exact seq_welfare_le_opt I T hT m' x' h'.2.1
