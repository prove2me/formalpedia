-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.gouItoApproxPathwiseRepresentationV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T12:20:57.646875+00:00
-- url     : https://prove2.me/submissions/6ba4f51f-7cd9-454b-a3ed-5f8b8da931d4

import Theorems.hex_35.hex_ad.Thm_Kyprianou_Ch08_StageB_gouItoApproxSummationByPartsV1
import Theorems.hex_76.hex_90.Thm_Kyprianou_Ch08_StageB_gouExponentialWeightedRightMeshLimitV1
import Theorems.hex_33.hex_9b.Thm_Kyprianou_Ch08_StageB_gouCadlagRealClampedAtHorizonV1

open MeasureTheory ProbabilityTheory Filter Set Topology Kyprianou.Ch08
open scoped NNReal ENNReal BigOperators
set_option autoImplicit false

theorem solution (f : ℝ≥0 → ℝ) (hf : IsCadlag f) (h0 : f 0 = 0)
    (c : ℝ) (hc : 0 < c) (t : ℝ≥0) :
    Tendsto (fun n => gouItoApprox (fun s (_ : Unit) => f s) c n t ())
      atTop (𝓝 (Real.exp (c * (t : ℝ)) * f t -
        ∫ s in (0 : ℝ)..(t : ℝ), c * Real.exp (c * (s.toNNReal : ℝ)) * f s.toNNReal)) := by
  let F : ℝ → ℝ := fun s => f (min s.toNNReal t)
  obtain ⟨B, hFm, hFr, hFb⟩ := Kyprianou.Ch08.StageB.gouCadlagRealClampedAtHorizonV1 f hf t
  let g : ℕ → ℕ → ℝ≥0 := fun n k => t * ((k : ℝ≥0) / ((n+1 : ℕ) : ℝ≥0))
  let u : ℕ → ℕ → ℝ := fun n k => (t : ℝ) * ((k : ℝ) / ((n : ℝ)+1))
  have hg (n i : ℕ) : (g n i : ℝ) = u n i := by
    simp [g, u]
  have hgle (n i : ℕ) (hi : i ≤ n+1) : g n i ≤ t := by
    have hnp : 0 < ((n+1 : ℕ) : ℝ≥0) := by positivity
    have hq : (i : ℝ≥0) / ((n+1 : ℕ) : ℝ≥0) ≤ 1 := by
      apply (div_le_iff₀ hnp).2
      simpa only [one_mul] using (Nat.cast_le.mpr hi : (i : ℝ≥0) ≤ ((n+1 : ℕ) : ℝ≥0))
    simpa only [g, mul_one] using mul_le_mul_of_nonneg_left hq (zero_le : 0 ≤ t)
  have hFu (n i : ℕ) (hi : i ≤ n+1) : F (u n i) = f (g n i) := by
    rw [← hg]
    simp [F, min_eq_left (hgle n i hi)]
  let R : ℕ → ℝ := fun n => ∑ i ∈ Finset.range (n+1),
    (Real.exp (c*u n (i+1)) - Real.exp (c*u n i)) * F (u n (i+1))
  have hlim : Tendsto R atTop (𝓝 (∫ s in (0 : ℝ)..(t : ℝ),
      c * Real.exp (c * s) * F s)) :=
    Kyprianou.Ch08.StageB.gouExponentialWeightedRightMeshLimitV1 F hFm hFr B
      (fun s => by simpa only [Real.norm_eq_abs] using hFb s) c t hc t.coe_nonneg
  have hInt : (∫ s in (0 : ℝ)..(t : ℝ), c * Real.exp (c*s) * F s) =
      ∫ s in (0 : ℝ)..(t : ℝ), c * Real.exp (c*(s.toNNReal : ℝ)) * f s.toNNReal := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le t.coe_nonneg] at hs
    have hst : s.toNNReal ≤ t := by
      simpa only [Real.toNNReal_coe] using Real.toNNReal_mono hs.2
    simp only [F, min_eq_left hst, Real.coe_toNNReal _ hs.1]
  rw [hInt] at hlim
  have hEq (n : ℕ) : gouItoApprox (fun s (_ : Unit) => f s) c n t () =
      Real.exp (c*(t : ℝ)) * f t - R n := by
    rw [Kyprianou.Ch08.StageB.gouItoApproxSummationByPartsV1]
    simp only [h0, sub_zero]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    rw [hFu n (i+1) (Nat.succ_le_of_lt (Finset.mem_range.mp hi))]
    simp only [u, g, ← mul_assoc]
  simpa only [hEq] using hlim.const_sub (Real.exp (c * (t : ℝ)) * f t)
