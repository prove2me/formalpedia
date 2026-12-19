-- Prove2me | solution 1 for ChoresWMMS.wmms_weight_sandwich
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T21:54:03.170978+00:00
-- url     : https://prove2.me/submissions/520f9ff2-5c7e-49bf-92e7-7531f9ae558b

import Definitions.hex_8c.hex_90.Def_ChoresWMMS_Model

open ChoresWMMS Finset

theorem solution {N M : Type} [Fintype N] [DecidableEq N] [Nonempty N] [Fintype M]
    [DecidableEq M] (I I' : ChoresWMMS.Instance N M) (hv : I'.v = I.v) (hpos : ∀ j, 0 < I.w j)
    (c : ℝ) (hle : ∀ j, I.w j ≤ I'.w j) (hge : ∀ j, I'.w j ≤ c * I.w j) (i : N)
    (hnn : ∀ e, 0 ≤ I.v i e) :
    WMMS I i / (c * I.w i) ≤ WMMS I' i / I'.w i ∧ WMMS I' i / I'.w i ≤ WMMS I i / I.w i := by
  have hpos' : ∀ j, 0 < I'.w j := fun j => lt_of_lt_of_le (hpos j) (hle j)
  obtain ⟨j0⟩ := (inferInstance : Nonempty N)
  have hc : 0 < c := by
    have := lt_of_lt_of_le (hpos' j0) (hge j0)
    exact pos_of_mul_pos_left this (hpos j0).le
  have hcost : ∀ S, I'.cost i S = I.cost i S := by intro S; unfold Instance.cost; rw [hv]
  have hcnn : ∀ S, 0 ≤ I.cost i S := fun S => Finset.sum_nonneg (fun e _ => hnn e)
  have hU1 : ∀ A : M → N, unfairness I' i A ≤ unfairness I i A := by
    intro A; unfold unfairness
    apply Finset.sup'_le; intro j _
    rw [hcost]
    exact le_trans (div_le_div_of_nonneg_left (hcnn _) (hpos j) (hle j))
      (Finset.le_sup' (fun j => I.cost i (bundle A j) / I.w j) (mem_univ j))
  have hU2 : ∀ A : M → N, unfairness I i A ≤ c * unfairness I' i A := by
    intro A; unfold unfairness
    apply Finset.sup'_le; intro j _
    have h := Finset.le_sup' (fun j => I'.cost i (bundle A j) / I'.w j) (mem_univ j)
    simp only [hcost] at h ⊢
    calc I.cost i (bundle A j) / I.w j = c * (I.cost i (bundle A j) / (c * I.w j)) := by
          field_simp
      _ ≤ c * (I.cost i (bundle A j) / I'.w j) := by
          apply mul_le_mul_of_nonneg_left _ hc.le
          exact div_le_div_of_nonneg_left (hcnn _) (hpos' j) (hge j)
      _ ≤ c * univ.sup' univ_nonempty (fun j => I.cost i (bundle A j) / I'.w j) :=
          mul_le_mul_of_nonneg_left h hc.le
  have hr : WMMS I i / I.w i = univ.inf' univ_nonempty (fun A => unfairness I i A) := by
    unfold WMMS; have := hpos i; field_simp
  have hr' : WMMS I' i / I'.w i = univ.inf' univ_nonempty (fun A => unfairness I' i A) := by
    unfold WMMS; have := hpos' i; field_simp
  have hrc : WMMS I i / (c * I.w i) = (WMMS I i / I.w i) / c := by
    have := hpos i; field_simp
  rw [hrc, hr, hr']
  constructor
  · rw [div_le_iff₀ hc]
    obtain ⟨B, -, hB⟩ := Finset.exists_mem_eq_inf' (univ_nonempty (α := M → N))
      (fun A => unfairness I' i A)
    rw [hB]
    calc univ.inf' univ_nonempty (fun A => unfairness I i A) ≤ unfairness I i B :=
          Finset.inf'_le _ (mem_univ B)
      _ ≤ c * unfairness I' i B := hU2 B
      _ = unfairness I' i B * c := by ring
  · apply Finset.le_inf'; intro A _
    exact le_trans (Finset.inf'_le _ (mem_univ A)) (hU1 A)
