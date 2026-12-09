-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.smoothCompactGeneratorGloballyContinuous
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T03:08:41.150414+00:00
-- url     : https://prove2.me/submissions/079b5837-b3f1-4a2d-85ad-f6b1f6ba4c31

import Theorems.hex_c3.hex_f9.Thm_Noba2018_Periodic_discounted_generator_continuous_on_smooth_local_band
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (f : ℝ → ℝ) (A : ℝ) (hA : 0 < A)
    (hf : ContDiff ℝ 2 f) (hzero : ∀ y ≤ -A, f y = 0) :
    Continuous (L.generator f) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  let R := |x|+1
  have hR : 0 < R := by dsimp [R]; positivity
  let g (y : ℝ) := f (y-R)
  have hg : ContDiff ℝ 2 g := hf.comp (contDiff_id.sub contDiff_const)
  have hZ (y : ℝ) (hy : y ≤ -(A+R)) : g y = 0 := by
    exact hzero _ (by linarith)
  have hc := Noba2018.Periodic.discounted_generator_continuous_on_smooth_local_band L
    0 (A+R) (2*R) (by linarith) (by positivity) g hg hZ
  have ht : ContinuousOn (fun s : ℝ => Noba2018.Periodic.discountedGenerator L 0 g (s+R))
      (Icc (-R) R) := by
    apply hc.comp (continuous_id.add continuous_const).continuousOn
    intro y hy
    change 0 ≤ y+R ∧ y+R ≤ 2*R
    exact ⟨by linarith [hy.1],by linarith [hy.2]⟩
  have he (s : ℝ) : Noba2018.Periodic.discountedGenerator L 0 g (s+R) =
      L.generator f s := by
    rw [show Noba2018.Periodic.discountedGenerator L 0 g (s+R) =
      Noba2018.Periodic.discountedGenerator L 0 f s from
        Noba2018.Periodic.generator_translate_test L f 0 R s]
    simp [Noba2018.Periodic.discountedGenerator]
  simp_rw [he] at ht
  have hx : x ∈ Ioo (-R) R := by
    change -(|x|+1) < x ∧ x < |x|+1
    exact ⟨by linarith [neg_abs_le x],by linarith [le_abs_self x]⟩
  exact (ht x ⟨hx.1.le,hx.2.le⟩).continuousAt (Icc_mem_nhds hx.1 hx.2)
