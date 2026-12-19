-- Prove2me | solution 1 for ChoresWMMS.threshold_integral_finite
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T06:37:08.038303+00:00
-- url     : https://prove2.me/submissions/183a0bc7-6bd3-4298-90d9-74a95078f38d

import Theorems.hex_cf.hex_4f.Thm_ChoresWMMS_threshold_function_regularity

open Finset MeasureTheory Set

theorem solution {N M : Type} [Fintype N] [Fintype M] (w lam : N → ℝ) (hw : ∀ i, 0 < w i)
    (hlam : ∀ i, 0 ≤ lam i) (p : M → ℝ) (hp : ∀ h, 0 ≤ p h)
    (wstar : ℝ) (hws : ∀ i, w i ≤ wstar) (hws' : ∃ i, w i = wstar)
    (ω : ℝ → ℝ)
    (hω : ∀ t, ω t = if h : (univ.filter fun i => lam i ≤ t).Nonempty then
      (univ.filter fun i => lam i ≤ t).sup' h w else 0)
    (q : ℝ) (hq : 0 < q) :
    ∫⁻ t in Ioi 0, ENNReal.ofReal
      (q * (t * ω t) * ((univ.filter fun h => q * (t * ω t) < p h).card : ℝ) / t) < ⊤ := by
  set Nq : ℝ → ℝ := fun t => q * t * ω t * ((univ.filter (fun h => q * t * ω t < p h)).card : ℝ)
    with hNq
  obtain ⟨hb, ⟨T, hT⟩, -⟩ := ChoresWMMS.threshold_function_regularity w lam hw hlam p hp q hq
    wstar hws hws' ω hω (fun t => ∑ h, max (p h - q * t * ω t) 0) Nq (fun _ => rfl) (fun _ => rfl)
  set T' := max T 1 with hT'
  set C : ℝ := q * (Fintype.card M) * wstar with hC
  have hpt : ∀ t ∈ Ioi (0 : ℝ), ENNReal.ofReal
      (q * (t * ω t) * ((univ.filter fun h => q * (t * ω t) < p h).card : ℝ) / t) ≤
      (Ioc 0 T').indicator (fun _ => ENNReal.ofReal C) t := by
    intro t ht
    have ht0 : (0 : ℝ) < t := ht
    have heq : q * (t * ω t) * ((univ.filter fun h => q * (t * ω t) < p h).card : ℝ) / t =
        Nq t / t := by simp only [hNq, mul_assoc]
    rw [heq]
    by_cases htT : t ≤ T'
    · rw [indicator_of_mem (show t ∈ Ioc 0 T' from ⟨ht0, htT⟩)]
      apply ENNReal.ofReal_le_ofReal
      rw [div_le_iff₀ ht0]
      exact (hb t ht0).2
    · push Not at htT
      have : T ≤ t := le_trans (le_max_left _ _) htT.le
      rw [(hT t this).2.1]
      simp
  calc ∫⁻ t in Ioi 0, ENNReal.ofReal
        (q * (t * ω t) * ((univ.filter fun h => q * (t * ω t) < p h).card : ℝ) / t)
      ≤ ∫⁻ t in Ioi 0, (Ioc 0 T').indicator (fun _ => ENNReal.ofReal C) t :=
        setLIntegral_mono' measurableSet_Ioi hpt
    _ = ENNReal.ofReal C * (volume.restrict (Ioi 0)) (Ioc 0 T') :=
        lintegral_indicator_const measurableSet_Ioc _
    _ ≤ ENNReal.ofReal C * volume (Ioc (0 : ℝ) T') := by
        gcongr
        exact Measure.restrict_le_self
    _ < ⊤ := by
        rw [Real.volume_Ioc]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
