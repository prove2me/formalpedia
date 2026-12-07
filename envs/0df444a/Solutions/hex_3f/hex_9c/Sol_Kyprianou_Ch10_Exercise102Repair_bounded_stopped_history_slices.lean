-- Prove2me | solution 1 for Kyprianou.Ch10.Exercise102Repair.bounded_stopped_history_slices
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T05:21:52.820824+00:00
-- url     : https://prove2.me/submissions/f11bc01e-0241-4ce1-ad35-63eec45a1c5b

import Theorems.hex_17.hex_82.Thm_Kyprianou_Ch10_Exercise102Repair_bounded_exhaustion_stopped_density
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

open MeasureTheory Set Filter
open scoped ENNReal Function Topology
set_option autoImplicit false

theorem solution {Ω : Type} [MeasurableSpace Ω] (P Q : Measure Ω)
    [IsFiniteMeasure P] (A : ℕ → Set Ω) (hA : Monotone A)
    (k : ℕ → Ω → ℕ) (D : ℕ → ℕ → Ω → ℝ≥0∞) (H : Ω → ℝ≥0∞)
    (hD : ∀ n j, Measurable (D n j))
    (hE : ∀ n j, MeasurableSet (A n ∩ {w | k n w = j}))
    (hDensity : ∀ n j, Q (A n ∩ {w | k n w = j}) =
      ∫⁻ w in A n ∩ {w | k n w = j}, D n j w ∂P)
    (K : ℝ≥0∞) (hK : K ≠ ⊤)
    (hBound : ∀ n w, w ∈ A n → D n (k n w) w ≤ K)
    (hLim : ∀ᵐ w ∂P, w ∈ (⋃ n, A n) →
       Tendsto (fun n => D n (k n w) w) atTop (nhds (H w))) :
    Q (⋃ n, A n) = ∫⁻ w in ⋃ n, A n, H w ∂P := by
  let E (n j : ℕ) := A n ∩ {w | k n w = j}
  let F (n : ℕ) (w : Ω) := D n (k n w) w
  have hU (n : ℕ) : (⋃ j, E n j) = A n := by
    ext w
    exact ⟨fun h => (mem_iUnion.mp h).choose_spec.1,fun h => mem_iUnion.mpr ⟨k n w,h,rfl⟩⟩
  have hDisjoint (n : ℕ) : Pairwise (Disjoint on E n) := by
    intro i j hij
    exact disjoint_left.2 (fun w (hi : w ∈ E n i) (hj : w ∈ E n j) =>
      hij (hi.2.symm.trans hj.2))
  have hExact (n : ℕ) : Q (A n) = ∫⁻ w in A n, F n w ∂P := by
    rw [← hU n]
    rw [measure_iUnion (hDisjoint n) (hE n), lintegral_iUnion (hE n) (hDisjoint n)]
    congr 1
    funext i
    rw [hDensity n i]
    exact setLIntegral_congr_fun (hE n i) fun w hw => by
      have hk : k n w = i := hw.2
      simp [F,hk]
  have hM (n : ℕ) : Measurable ((A n).indicator (F n)) := by
    have hF : (A n).indicator (F n) = fun w => ⨆ j, (E n j).indicator (D n j) w := by
      funext w
      by_cases hw : w ∈ A n
      · rw [indicator_of_mem hw]
        apply le_antisymm
        · exact le_iSup_of_le (k n w) (by rw [indicator_of_mem (show w ∈ E n (k n w) from ⟨hw,rfl⟩)])
        · refine iSup_le (fun j => ?_)
          by_cases hj : k n w = j
          · rw [indicator_of_mem (show w ∈ E n j from ⟨hw,hj⟩)]
            simp [F,hj]
          · rw [indicator_of_notMem (show w ∉ E n j from fun h => hj h.2)]
            exact zero_le
      · rw [indicator_of_notMem hw]
        have hZero (j : ℕ) : (E n j).indicator (D n j) w = 0 :=
          indicator_of_notMem (show w ∉ E n j from fun h => hw h.1) _
        simp [hZero]
    rw [hF]
    exact Measurable.iSup fun j => (hD n j).indicator (hE n j)
  exact Kyprianou.Ch10.Exercise102Repair.bounded_exhaustion_stopped_density P Q A hA F H hM K hK hBound hExact
    (fun n => hU n ▸ MeasurableSet.iUnion (hE n)) hLim
