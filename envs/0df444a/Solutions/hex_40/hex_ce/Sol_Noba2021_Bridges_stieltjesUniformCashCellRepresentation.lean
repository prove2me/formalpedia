-- Prove2me | solution 1 for Noba2021.Bridges.stieltjesUniformCashCellRepresentation
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T20:08:48.085745+00:00
-- url     : https://prove2.me/submissions/dc706b68-5292-40a4-ae2e-28bd2c35fd03

import Theorems.hex_f2.hex_c5.Thm_Noba2021_Bridges_stieltjesGridCellFunctionIntegral
import Theorems.hex_b9.hex_ba.Thm_Noba2021_Bridges_uniformTimeGridCell
import Mathlib
open MeasureTheory Set Filter Noba2021
open scoped ENNReal NNReal BigOperators
set_option autoImplicit false

theorem solution (A : ℝ≥0 → ℝ) (hm : Monotone A) (h0 : 0 ≤ A 0)
    (hr : ∀ t, ContinuousWithinAt A (Ici t) t)
    (T : ℝ≥0) (hT : 0<T) (n : ℕ) (g : ℕ → ℝ) :
    let δ := T/((n:ℝ≥0)+1)
    let t (i : ℕ) := (i:ℝ≥0)*δ
    let k (s : ℝ) := ⌈s/(δ:ℝ)⌉₊ - 1
    IntegrableOn (fun s => g (k s)) (Ioc (0:ℝ) (T:ℝ)) (pathMeasure A) ∧
    (∫ s in Ioc (0:ℝ) (T:ℝ),g (k s) ∂pathMeasure A) =
      ∑ i ∈ Finset.range (n+1),g i*(A (t (i+1))-A (t i)) := by
  dsimp only
  let δ := T/((n:ℝ≥0)+1)
  let t (i : ℕ) := (i:ℝ≥0)*δ
  let k (s : ℝ) := ⌈s/(δ:ℝ)⌉₊ - 1
  let S := Ioc (0:ℝ) (T:ℝ)
  let Cell (i : ℕ) := Ioc (t i:ℝ) (t (i+1):ℝ)
  let f (s : ℝ) := ∑ i ∈ Finset.range (n+1), (Cell i).indicator (fun _ => g i) s
  have ht : Monotone t := fun i j hij =>
    mul_le_mul_of_nonneg_right (by exact_mod_cast hij) δ.coe_nonneg
  have hδ : (δ:ℝ)=(T:ℝ)/((n:ℝ)+1) := by simp [δ]
  have hEnd : t (n+1)=T := by
    have H : ((n:ℝ≥0)+1)≠0 := by positivity
    unfold t δ
    push_cast
    field_simp [H]
  have hSub (i : ℕ) (hi : i∈Finset.range (n+1)) : Cell i ⊆ S := by
    intro s hs
    have hb : (t (i+1):ℝ)≤(T:ℝ) := by
      exact_mod_cast (hEnd ▸ ht (Nat.succ_le_of_lt (Finset.mem_range.mp hi)))
    exact ⟨lt_of_le_of_lt (t i).coe_nonneg hs.1,hs.2.trans hb⟩
  have hE : f = S.indicator (fun s => g (k s)) := by
    funext s
    by_cases h : s∈S
    · have hC := Noba2021.Bridges.uniformTimeGridCell (T:ℝ) s (NNReal.coe_pos.mpr hT) h n
      simp only [← hδ] at hC
      have HC : k s<n+1 ∧ s∈Cell (k s) ∧
          ∀ j<n+1, s∈Cell j → j=k s := by
        simpa [k,Cell,t,Nat.cast_succ] using hC
      rw [indicator_of_mem h]
      unfold f
      rw [Finset.sum_eq_single (k s)]
      · exact indicator_of_mem HC.2.1 _
      · intro i hi hne
        exact indicator_of_notMem (fun hs => hne (HC.2.2 i (Finset.mem_range.mp hi) hs)) _
      · exact fun hn => (hn (Finset.mem_range.mpr HC.1)).elim
    · rw [indicator_of_notMem h]
      unfold f
      exact Finset.sum_eq_zero (fun i hi => indicator_of_notMem (fun hs => h (hSub i hi hs)) _)
  have H := Noba2021.Bridges.stieltjesGridCellFunctionIntegral A hm h0 hr t ht (n+1) g
  change Integrable f (pathMeasure A) ∧ (∫ s, f s ∂pathMeasure A)=_ at H
  rw [hE,integrable_indicator_iff measurableSet_Ioc,integral_indicator measurableSet_Ioc] at H
  exact H
