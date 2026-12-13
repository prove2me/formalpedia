-- Prove2me | solution 1 for RefractedLevy2010.Bridges.gaussianPoissonLaplaceLimit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T15:31:41.90353+00:00
-- url     : https://prove2.me/submissions/42f5c5f2-4827-41d9-aa73-c2afd764a12b

import Mathlib

open Filter Asymptotics
open scoped Topology BigOperators
noncomputable section

theorem solution (σ θ : ℝ) :
    Tendsto (fun n : ℕ => ((n:ℝ)+1)^2*
      (Real.exp (-σ*θ/((n:ℝ)+1))-1+σ*θ/((n:ℝ)+1))) atTop (𝓝 (σ^2*θ^2/2)) := by
  let ε (n : ℕ) : ℝ := 1/((n:ℝ)+1)
  let k := -σ*θ
  let R (z : ℝ) := Real.exp z-(1+z+z^2/2)
  have hR : R =o[𝓝 0] (fun z : ℝ => z^2) := by
    convert Real.exp_sub_sum_range_succ_isLittleO_pow 2 using 1
    funext z
    simp [R,Finset.sum_range_succ,Nat.factorial]
  have hR' : Tendsto (fun z : ℝ => R z/z^2) (𝓝 0) (𝓝 0) :=
    (isLittleO_iff_tendsto (fun z h => by
      have hz : z=0 := by simpa using h
      simp [R,hz])).mp hR
  have he : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have he0 (n : ℕ) : ε n≠0 := ne_of_gt (by dsimp only [ε]; positivity)
  have hk0 : Tendsto (fun n => k*ε n) atTop (𝓝 0) := by simpa only [mul_zero] using he.const_mul k
  have H := ((hR'.comp hk0).const_add (1/2:ℝ)).const_mul (k^2)
  have hC : k^2*(1/2+0)=σ^2*θ^2/2 := by dsimp [k]; ring
  rw [hC] at H
  by_cases h : k=0
  · have hz : σ*θ=0 := by dsimp [k] at h; linarith
    have hz₂ : σ^2*θ^2=0 := by rw [← mul_pow,hz,zero_pow (by decide : (2:ℕ)≠0)]
    simp [hz,hz₂,show -σ*θ=0 by rw [neg_mul,hz,neg_zero]]
  · refine H.congr fun n => ?_
    have h0 : (n:ℝ)+1≠0 := by positivity
    have hs : k*ε n=k/((n:ℝ)+1) := by dsimp [ε]; ring
    change k^2*(1/2+R (k*ε n)/(k*ε n)^2)=_
    rw [hs]
    dsimp only [R]
    field_simp [h,h0]
    dsimp only [k]
    ring
