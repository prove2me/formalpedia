-- Prove2me | solution 1 for AntonelliBFSDE.SingularExample.example_1
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-11-29T00:24:52.218513+00:00
-- url     : https://prove2.me/submissions/fc658429-ddff-4702-9e61-f32064f137d3

import Mathlib
import Definitions.hex_e3.hex_ff.Def_AntonelliBFSDE_SingularExample_Setting
import Theorems.hex_15.hex_83.Thm_AntonelliBFSDE_SingularExample_example_1_positive
import Theorems.hex_a4.hex_ec.Thm_AntonelliBFSDE_SingularExample_example_1_beta

open MeasureTheory
open scoped NNReal ENNReal
open AntonelliBFSDE.SingularExample

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (𝓕 : Filtration ℝ≥0 mΩ) (T : ℝ≥0) (hT : 1 ≤ T)
    (J₀ Y : Ω → ℝ)
    (husual : AntonelliBFSDE.BackwardForward.UsualHypotheses 𝓕 P)
    (hJmeas : Measurable[𝓕 0] J₀) (hJint : Integrable J₀ P)
    (hJpos : ∀ᵐ ω ∂P, 0 < J₀ ω)
    (hYmeas : Measurable[𝓕 T] Y) (hYint : Integrable Y P)
    (hYpos : ∀ᵐ ω ∂P, 0 < Y ω) :
    ¬ ∃ U V : ℝ≥0 → Ω → ℝ,
      IsDtSystemSolution 𝓕 P T J₀ (fun u v => u + |v|)
        (fun u v => u + v) Y U V := by
  rintro ⟨U, V, hsol⟩
  have hT0 : 0 < T := lt_of_lt_of_le one_pos hT
  obtain ⟨hpos, hlin⟩ := example_1_positive P 𝓕 T hT0 J₀ Y U V husual hJmeas hJint hJpos
    hYmeas hYint hYpos hsol
  obtain ⟨hae, hβ, hJY⟩ := example_1_beta P 𝓕 T hT0 J₀ Y U V husual hJmeas hJint hJpos
    hYmeas hYint hYpos hlin
  have hne : (volume : Measure ℝ).restrict (Set.Ioc (0 : ℝ) (T : ℝ)) ≠ 0 := by
    rw [Ne, Measure.restrict_eq_zero, Real.volume_Ioc]
    simpa using hT0.ne'
  have := ae_neBot.2 hne
  obtain ⟨r, hr1, hint, heq, -⟩ := (hpos.and hae).exists
  have hnn : 0 ≤ᵐ[P] fun ω => U r.toNNReal ω + V r.toNNReal ω :=
    hr1.mono fun ω h => by simp only [Pi.zero_apply]; linarith [h.1, h.2]
  have hI : 0 < ∫ ω, U r.toNNReal ω + V r.toNNReal ω ∂P := by
    refine lt_of_le_of_ne (integral_nonneg_of_ae hnn) fun h0 => ?_
    have hz := (integral_eq_zero_iff_of_nonneg_ae hnn hint).1 h0.symm
    obtain ⟨ω, h1, h2⟩ := (hr1.and hz).exists
    simp only [Pi.zero_apply] at h2
    linarith [h1.1, h1.2]
  rw [heq] at hI
  have h1T : (1 : ℝ) - T ≤ 0 := by
    have : (1 : ℝ) ≤ T := by exact_mod_cast hT
    linarith
  nlinarith [mul_nonpos_of_nonneg_of_nonpos hI.le h1T]
