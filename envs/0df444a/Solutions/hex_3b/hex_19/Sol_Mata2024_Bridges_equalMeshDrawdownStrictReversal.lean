-- Prove2me | solution 1 for Mata2024.Bridges.equalMeshDrawdownStrictReversal
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T18:51:47.055477+00:00
-- url     : https://prove2.me/submissions/05686b98-0120-4c0c-8747-73f4d85128b5

import Theorems.hex_77.hex_e0.Thm_Mata2024_Bridges_equalMeshReversalForLevy
import Theorems.hex_25.hex_7d.Thm_AvramDividend_Classical_avram_ws01e_b_general_strict_prefix_reversal_of_law
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Noba2021
open scoped ENNReal NNReal Topology ProbabilityTheory
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (n : ℕ) (δ : ℝ≥0) (a : ℝ) :
    P {ω | ∃ k : Fin (n+1), M.X ((n:ℝ≥0)*δ) ω-M.X ((k.val:ℝ≥0)*δ) ω < a} =
      P {ω | ∃ k : Fin (n+1), M.X ((k.val:ℝ≥0)*δ) ω < a} := by
  let V (ω : Ω) (k : Fin n) :=
    M.X ((((k.val+1:ℕ):ℝ≥0))*δ) ω-M.X ((k.val:ℝ≥0)*δ) ω
  let μ := P.map V
  have hmV : Measurable V := measurable_pi_lambda _ (fun k =>
    ((M.adapted _).mono (F.le _) le_rfl).sub ((M.adapted _).mono (F.le _) le_rfl))
  let rev (v : Fin n→ℝ) (i : Fin n) := v i.rev
  have hmR : Measurable rev := measurable_pi_lambda _ (fun i => measurable_pi_apply i.rev)
  have he : μ.map rev = μ := by
    change (P.map V).map rev = _
    rw [Measure.map_map hmR hmV]
    exact Mata2024.Bridges.equalMeshReversalForLevy M n δ
  let W (v : Fin n→ℝ) (j : ℕ) := if hj : j<n then v ⟨j,hj⟩ else 0
  have hW (j : ℕ) : Measurable (fun v => W v j) := by
    by_cases h : j<n
    · simpa [W,h] using (measurable_pi_apply (⟨j,h⟩:Fin n) : Measurable (fun v : Fin n→ℝ => v ⟨j,h⟩))
    · simp [W,h]
  have hprefix (v : Fin n→ℝ) (k : ℕ) (hk : k≤n) :
      ∑ j ∈ Finset.range k,W (rev v) j = ∑ j ∈ Finset.range k,W v (n-1-j) := by
    apply Finset.sum_congr rfl
    intro j hj
    have hjn := (Finset.mem_range.mp hj).trans_le hk
    have hrev : n-1-j < n := by omega
    simp only [W,dif_pos hjn,dif_pos hrev,rev]
    congr 1
    apply Fin.ext
    simp [Fin.val_rev]
    omega
  let S (v : Fin n→ℝ) (k : ℕ) := ∑ j ∈ Finset.range k,W v j
  have hmS (k : ℕ) : Measurable (fun v => S v k) := Finset.measurable_sum _ (fun j _ => hW j)
  let A : Set (Fin n→ℝ) := {v | ∃ k : Fin (n+1), S v n-S v k.val<a}
  let B : Set (Fin n→ℝ) := {v | ∃ k : Fin (n+1), S v k.val<a}
  have hmConst : Measurable (fun _ : Fin n→ℝ => a) := measurable_const
  have hmA : MeasurableSet A := (MeasurableSet.iUnion (fun k : Fin (n+1) =>
    measurableSet_lt ((hmS n).sub (hmS k.val)) hmConst)).congr (by ext v; simp [A])
  have hmB : MeasurableSet B := (MeasurableSet.iUnion (fun k : Fin (n+1) =>
    measurableSet_lt (hmS k.val) hmConst)).congr (by ext v; simp [B])
  have H : μ A = μ B :=
    AvramDividend.Classical.avram_ws01e_b_general_strict_prefix_reversal_of_law n μ a W he hprefix
  rw [show μ = P.map V from rfl,Measure.map_apply hmV hmA,Measure.map_apply hmV hmB] at H
  have hsum (ω : Ω) (k : ℕ) (hk : k≤n) : S (V ω) k = M.X ((k:ℝ≥0)*δ) ω := by
    induction k with
    | zero => simp [S,M.levy.start_zero]
    | succ k ih =>
      have h := ih (Nat.le_of_succ_le hk)
      change (∑ j ∈ Finset.range (k+1),W (V ω) j) = _
      rw [Finset.sum_range_succ,show (∑ j ∈ Finset.range k,W (V ω) j) = S (V ω) k from rfl,h]
      simp [W,show k<n from hk,V]
  have eA : V ⁻¹' A = {ω | ∃ k : Fin (n+1), M.X ((n:ℝ≥0)*δ) ω-M.X ((k.val:ℝ≥0)*δ) ω < a} := by
    ext ω
    change (∃ k : Fin (n+1), S (V ω) n-S (V ω) k.val < a) ↔ _
    simp_rw [hsum ω n le_rfl,fun k : Fin (n+1) => hsum ω k.val (Nat.le_of_lt_succ k.isLt)]
    rfl
  have eB : V ⁻¹' B = {ω | ∃ k : Fin (n+1), M.X ((k.val:ℝ≥0)*δ) ω < a} := by
    ext ω
    change (∃ k : Fin (n+1), S (V ω) k.val < a) ↔ _
    simp_rw [fun k : Fin (n+1) => hsum ω k.val (Nat.le_of_lt_succ k.isLt)]
    rfl
  rwa [eA,eB] at H
