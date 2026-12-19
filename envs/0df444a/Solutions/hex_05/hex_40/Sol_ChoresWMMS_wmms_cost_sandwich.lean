-- Prove2me | solution 1 for ChoresWMMS.wmms_cost_sandwich
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T21:31:47.742392+00:00
-- url     : https://prove2.me/submissions/bcbe9553-304a-4450-aae4-00af287ce6a1

import Definitions.hex_8c.hex_90.Def_ChoresWMMS_Model

open ChoresWMMS Finset

theorem solution {N M : Type} [Fintype N] [DecidableEq N] [Nonempty N] [Fintype M]
    [DecidableEq M] (I I' : ChoresWMMS.Instance N M) (hw : I'.w = I.w) (hpos : ∀ j, 0 < I.w j)
    (i : N) (c : ℝ) (hc : 0 ≤ c) (hle : ∀ e, I'.v i e ≤ I.v i e)
    (hge : ∀ e, I.v i e ≤ c * I'.v i e) :
    WMMS I' i ≤ WMMS I i ∧ WMMS I i ≤ c * WMMS I' i := by
  have hcost1 : ∀ S, I'.cost i S ≤ I.cost i S := fun S => Finset.sum_le_sum (fun e _ => hle e)
  have hcost2 : ∀ S, I.cost i S ≤ c * I'.cost i S := by
    intro S; unfold Instance.cost; rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun e _ => hge e)
  have hU1 : ∀ A : M → N, unfairness I' i A ≤ unfairness I i A := by
    intro A; unfold unfairness
    apply Finset.sup'_le
    intro j _
    rw [hw]
    exact le_trans (div_le_div_of_nonneg_right (hcost1 _) (hpos j).le)
      (Finset.le_sup' (fun j => I.cost i (bundle A j) / I.w j) (mem_univ j))
  have hU2 : ∀ A : M → N, unfairness I i A ≤ c * unfairness I' i A := by
    intro A; unfold unfairness
    apply Finset.sup'_le
    intro j _
    calc I.cost i (bundle A j) / I.w j ≤ c * I'.cost i (bundle A j) / I.w j :=
          div_le_div_of_nonneg_right (hcost2 _) (hpos j).le
      _ = c * (I'.cost i (bundle A j) / I'.w j) := by rw [hw]; ring
      _ ≤ c * univ.sup' univ_nonempty (fun j => I'.cost i (bundle A j) / I'.w j) :=
          mul_le_mul_of_nonneg_left
            (Finset.le_sup' (fun j => I'.cost i (bundle A j) / I'.w j) (mem_univ j)) hc
  have hwi : I'.w i = I.w i := by rw [hw]
  constructor
  · unfold WMMS
    rw [hwi]
    refine mul_le_mul_of_nonneg_left ?_ (hpos i).le
    apply Finset.le_inf'
    intro A _
    exact le_trans (Finset.inf'_le _ (mem_univ A)) (hU1 A)
  · obtain ⟨B, -, hB⟩ := Finset.exists_mem_eq_inf' (univ_nonempty (α := M → N))
      (fun A => unfairness I' i A)
    unfold WMMS
    rw [hB, hwi]
    calc I.w i * univ.inf' univ_nonempty (fun A => unfairness I i A)
        ≤ I.w i * unfairness I i B :=
          mul_le_mul_of_nonneg_left (Finset.inf'_le _ (mem_univ B)) (hpos i).le
      _ ≤ I.w i * (c * unfairness I' i B) := mul_le_mul_of_nonneg_left (hU2 B) (hpos i).le
      _ = c * (I.w i * unfairness I' i B) := by ring
