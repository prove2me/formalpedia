-- Prove2me | solution 1 for AutobidInapprox.seq_revenue_le_M_welfare_sharp
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T23:56:06.234487+00:00
-- url     : https://prove2.me/submissions/3446f26f-07a7-4188-ba79-4400d17e8231

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Definitions.hex_be.hex_2d.Def_AutobidInapprox_Sequence

noncomputable section
open Classical
open AutobidInapprox

namespace SPR

def I (β M : ℝ) : Instance (Fin 2) (Fin 1) :=
  Instance.mk (fun i _ => ![β / M, β] i) M (fun _ => 0) (fun _ _ => 0)

def m (M : ℝ) : ℕ → Fin 2 → ℝ := fun _ => ![M, 1]

def x : ℕ → Fin 2 → Fin 1 → ℝ := fun _ i _ => ![1, 0] i

lemma bid0 (β M : ℝ) (hM : 1 ≤ M) (t : ℕ) (j : Fin 1) :
    (I β M).bid (m M t) 0 j = β := by
  simp [Instance.bid, I, m]; field_simp

lemma bid1 (β M : ℝ) (t : ℕ) (j : Fin 1) : (I β M).bid (m M t) 1 j = β := by
  simp [Instance.bid, I, m]

lemma ho0_le (β M : ℝ) (hβ : 0 < β) (hM : 1 ≤ M) (t : ℕ) (j : Fin 1) :
    (I β M).highestOther (m M t) 0 j ≤ β := by
  unfold Instance.highestOther
  refine (Finset.fold_max_le β).2 ⟨hβ.le, fun i' _ => ?_⟩
  exact (Fin.forall_fin_two (p := fun k => (I β M).bid (m M t) k j ≤ β)).2
    ⟨le_of_eq (bid0 β M hM t j), le_of_eq (bid1 β M t j)⟩ i'

lemma card_Icc (T : ℕ) : ((Finset.Icc 1 T).card : ℝ) = T := by simp

lemma ho0 (β M : ℝ) (hβ : 0 < β) (hM : 1 ≤ M) (t : ℕ) (j : Fin 1) :
    (I β M).highestOther (m M t) 0 j = β := by
  refine le_antisymm (ho0_le β M hβ hM t j) ?_
  unfold Instance.highestOther
  refine (Finset.le_fold_max β).2 (Or.inr ⟨1, by simp, le_of_eq (bid1 β M t j).symm⟩)

end SPR

theorem solution (β M : ℝ) (hβ : 0 < β) (hM : 1 ≤ M) (T : ℕ) (hT : 1 ≤ T) :
    ∃ (I : Instance (Fin 2) (Fin 1)) (m : ℕ → Fin 2 → ℝ) (x : ℕ → Fin 2 → Fin 1 → ℝ),
      I.Valid ∧ I.NoReserve ∧ I.M = M ∧ I.IsSecondPriceSeq T β m x ∧
      I.seqWelfare T x = β / M ∧ I.seqRevenue T m x = I.M * I.seqWelfare T x := by
  have hM0 : 0 < M := by linarith
  have hβM : β / M ≤ β := div_le_self hβ.le hM
  have hT0 : (0 : ℝ) < T := by exact_mod_cast hT
  have hW : (SPR.I β M).seqWelfare T SPR.x = β / M := by
    unfold Instance.seqWelfare
    have hv : ∀ t, ∑ i, ∑ j, SPR.x t i j * (SPR.I β M).val i j = β / M := by
      intro t; simp [SPR.x, SPR.I, Fin.sum_univ_two]
    rw [Finset.sum_congr rfl (fun t _ => hv t), Finset.sum_const, nsmul_eq_mul, SPR.card_Icc]
    field_simp
  refine ⟨SPR.I β M, SPR.m M, SPR.x, ?_, ?_, rfl, ⟨hT, ?_, ?_⟩, hW, ?_⟩
  · refine ⟨fun i j => ?_, hM, fun _ => le_rfl, fun _ _ => le_rfl⟩
    fin_cases i <;> simp [SPR.I] <;> positivity
  · exact ⟨fun _ => rfl, fun _ _ => rfl⟩
  · intro t _
    refine ⟨fun i => ?_, fun i j => ?_, fun i j hx => ?_, fun j => ?_⟩
    · fin_cases i <;> simp [SPR.m, SPR.I, hM]
    · fin_cases i <;> simp [SPR.x]
    · have hi : i = 0 := by
        fin_cases i
        · rfl
        · simp [SPR.x] at hx
      subst hi
      show ∀ i', _ ≤ _
      rw [SPR.bid0 β M hM]
      exact (Fin.forall_fin_two (p := fun k => (SPR.I β M).bid (SPR.m M t) k j ≤ β)).2
        ⟨le_of_eq (SPR.bid0 β M hM t j), le_of_eq (SPR.bid1 β M t j)⟩
    · simp [SPR.x, Fin.sum_univ_two]
  · refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · -- bidder 0: value β/M per round, payment ≤ β per round
      have hv : ∀ t, ∑ j, SPR.x t 0 j * (SPR.I β M).val 0 j = β / M := by
        intro t; simp [SPR.x, SPR.I]
      have hp : ∀ t, ∑ j, SPR.x t 0 j * (SPR.I β M).highestOther (SPR.m M t) 0 j ≤ β := by
        intro t
        simp only [Fin.sum_univ_one]
        simpa [SPR.x] using SPR.ho0_le β M hβ hM t 0
      have h1 : ∑ t ∈ Finset.Icc 1 T, ∑ j, SPR.x t 0 j * (SPR.I β M).val 0 j = T * (β / M) := by
        rw [Finset.sum_congr rfl (fun t _ => hv t), Finset.sum_const, nsmul_eq_mul,
          SPR.card_Icc]
      have h2 : ∑ t ∈ Finset.Icc 1 T,
          ∑ j, SPR.x t 0 j * (SPR.I β M).highestOther (SPR.m M t) 0 j ≤ T * β := by
        calc _ ≤ ∑ t ∈ Finset.Icc 1 T, β := Finset.sum_le_sum (fun t _ => hp t)
          _ = T * β := by rw [Finset.sum_const, nsmul_eq_mul, SPR.card_Icc]
      show (1 / (T : ℝ)) * _ ≥ (1 / (T : ℝ)) * _ - β
      rw [h1]
      have h3 := mul_le_mul_of_nonneg_left h2 (le_of_lt (one_div_pos.2 hT0))
      have h4 : (1 / (T : ℝ)) * (T * β) = β := by field_simp
      have h5 : (1 / (T : ℝ)) * (T * (β / M)) = β / M := by field_simp
      rw [h5]; rw [h4] at h3
      have : 0 ≤ β / M := by positivity
      linarith
    · show (1 / (T : ℝ)) * _ ≥ (1 / (T : ℝ)) * _ - β
      simp [SPR.x]; exact hβ.le
  · rw [hW]
    unfold Instance.seqRevenue
    have hr : ∀ t, ∑ i, ∑ j, SPR.x t i j * (SPR.I β M).highestOther (SPR.m M t) i j = β := by
      intro t
      simp only [Fin.sum_univ_two, Fin.sum_univ_one]
      rw [SPR.ho0 β M hβ hM t 0]
      simp [SPR.x]
    rw [Finset.sum_congr rfl (fun t _ => hr t), Finset.sum_const, nsmul_eq_mul, SPR.card_Icc]
    show _ = M * (β / M)
    field_simp
