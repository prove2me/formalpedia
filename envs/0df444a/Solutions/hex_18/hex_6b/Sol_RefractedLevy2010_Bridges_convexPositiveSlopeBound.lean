-- Prove2me | solution 1 for RefractedLevy2010.Bridges.convexPositiveSlopeBound
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T13:52:28.757062+00:00
-- url     : https://prove2.me/submissions/a205f556-2d49-4db3-b503-7d0352421f91

import Mathlib

open Set Filter
open scoped Topology

theorem solution (ψ : ℝ → ℝ) (m : ℝ) (hZero : ψ 0 = 0)
    (hc : ConvexOn ℝ (Ici 0) ψ) (hm : HasDerivWithinAt ψ m (Ici 0) 0) :
    Tendsto (fun s : ℝ => ψ s/s) (𝓝[>] 0) (𝓝 m) ∧
      ∀ t ≥ 0, m*t ≤ ψ t := by
  have hs := hasDerivWithinAt_iff_tendsto_slope.mp hm
  have he : Ici (0 : ℝ) \ ({0} : Set ℝ) = Ioi 0 := by
    ext z
    simp only [Set.mem_sdiff,mem_Ici,mem_singleton_iff,mem_Ioi]
    exact ⟨fun H => lt_of_le_of_ne H.1 (Ne.symm H.2),fun H => ⟨H.le,H.ne'⟩⟩
  rw [he] at hs
  have hS : Tendsto (fun s : ℝ => ψ s/s) (𝓝[>] 0) (𝓝 m) := by
    refine hs.congr ?_
    intro s
    rw [slope_def_field,hZero,sub_zero,sub_zero]
  refine ⟨hS,fun t ht => ?_⟩
  by_cases H : t = 0
  · simp [H,hZero]
  have ht' : 0 < t := lt_of_le_of_ne ht (Ne.symm H)
  have hSec (s : ℝ) (hs0 : 0 < s) (hst : s < t) : ψ s/s ≤ ψ t/t := by
    have he : s/t+(t-s)/t = 1 := by rw [← add_div,show s+(t-s)=t from by ring,div_self H]
    have hh := hc.2 (show t ∈ Ici 0 from ht) (show (0 : ℝ) ∈ Ici 0 from mem_Ici.mpr le_rfl)
      (div_nonneg hs0.le ht) (div_nonneg (sub_nonneg.mpr hst.le) ht) he
    simp only [smul_eq_mul,hZero,mul_zero,add_zero,div_mul_cancel₀ _ H] at hh
    apply (div_le_iff₀ hs0).2
    linarith [show s/t*ψ t = ψ t/t*s from by ring]
  have hI : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Ioo (0 : ℝ) t := Ioo_mem_nhdsGT ht'
  have hh : ∀ᶠ s in 𝓝[>] (0 : ℝ), ψ s/s ≤ ψ t/t :=
    hI.mono (fun s H => hSec s H.1 H.2)
  exact (le_div_iff₀ ht').mp (le_of_tendsto hS hh)
