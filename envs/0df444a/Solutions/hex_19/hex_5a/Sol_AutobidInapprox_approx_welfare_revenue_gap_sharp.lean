-- Prove2me | solution 1 for AutobidInapprox.approx_welfare_revenue_gap_sharp
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T12:03:12.19654+00:00
-- url     : https://prove2.me/submissions/d7b4601a-9262-452b-9698-8d740fe85da3

import Mathlib
import Definitions.hex_93.hex_c4.Def_AutobidInapprox_ApproxEquilibrium
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives

noncomputable section
open Classical
open AutobidInapprox

theorem solution (β c : ℝ) (hβ1 : β ≤ 1) (hc1 : -β ≤ c) (hc2 : c ≤ β) :
    ∃ (I : Instance (Fin 2) (Fin 1)) (m : Fin 2 → ℝ) (x : Fin 2 → Fin 1 → ℝ),
      I.Valid ∧ I.NoReserve ∧ I.IsApproxEquilibrium β m x ∧
      ∑ i, (if m i = I.M then ∑ j, x i j * (I.val i j - I.highestOther m i j) else 0) = 0 ∧
      ∑ i, (if m i = I.M then 0 else ∑ j, x i j * I.highestOther m i j) = 1 ∧
      I.welfare x - I.revenue m x = c := by
  have hc0 : 0 ≤ 1 + c := by linarith
  let I : Instance (Fin 2) (Fin 1) :=
    { val := ![![1 + c], ![1]], M := 2, reserve := fun _ => 0, signal := fun _ _ => 0 }
  let m : Fin 2 → ℝ := ![1, 1]
  let x : Fin 2 → Fin 1 → ℝ := ![![1], ![0]]
  have hho : ∀ i j, I.highestOther m i j = max (I.bid m (1 - i) j) 0 := by
    intro i j
    unfold Instance.highestOther
    fin_cases i
    · have : @Finset.erase (Fin 2) (fun a b => Classical.propDecidable (a = b)) Finset.univ 0 = {1} := by
        ext a; fin_cases a <;> simp
      show Finset.fold max 0 (fun i' => I.bid m i' j)
        (@Finset.erase (Fin 2) (fun a b => Classical.propDecidable (a = b)) Finset.univ 0) = _
      rw [this, Finset.fold_singleton]; rfl
    · have : @Finset.erase (Fin 2) (fun a b => Classical.propDecidable (a = b)) Finset.univ 1 = {0} := by
        ext a; fin_cases a <;> simp
      show Finset.fold max 0 (fun i' => I.bid m i' j)
        (@Finset.erase (Fin 2) (fun a b => Classical.propDecidable (a = b)) Finset.univ 1) = _
      rw [this, Finset.fold_singleton]; rfl
  have h00 : I.highestOther m 0 0 = 1 := by
    rw [hho]; simp [Instance.bid, m, I]
  have heff : ∀ i j, I.effReserve i j = 0 := fun i j => by simp [Instance.effReserve, I]
  have hp00 : I.price m 0 0 = 1 := by
    unfold Instance.price; rw [heff, h00]; norm_num
  have hmM : ∀ i, m i ≠ I.M := by
    intro i; fin_cases i <;> simp [m, I]
  refine ⟨I, m, x, ⟨?_, by norm_num, fun _ => le_rfl, fun _ _ => le_rfl⟩,
    ⟨fun _ => rfl, fun _ _ => rfl⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro i j; fin_cases i <;> fin_cases j <;> simp [I]; linarith
  · intro i; fin_cases i <;> simp [m, I] <;> norm_num
  · intro i j; fin_cases i <;> fin_cases j <;> simp [x]
  · intro i j hx i'
    fin_cases i <;> fin_cases j <;> simp [x] at hx <;> fin_cases i' <;>
      simp [Instance.bid, m, I] <;> nlinarith
  · intro j; fin_cases j; simp [x, Fin.sum_univ_two]
  · intro i
    fin_cases i
    · simp [x, h00, I]; linarith
    · simp [x]
  · intro i hi
    fin_cases i
    · simp [x, h00, I]; linarith
    · simp [x]
  · exact Finset.sum_eq_zero fun i _ => if_neg (hmM i)
  · rw [Fin.sum_univ_two, if_neg (hmM 0), if_neg (hmM 1)]
    simp [x, h00]
  · simp [Instance.welfare, Instance.revenue, Fin.sum_univ_two, x, I, hp00]
