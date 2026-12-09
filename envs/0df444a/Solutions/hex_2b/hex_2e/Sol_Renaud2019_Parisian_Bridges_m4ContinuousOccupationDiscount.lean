-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.m4ContinuousOccupationDiscount
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T03:04:37.49996+00:00
-- url     : https://prove2.me/submissions/3377da41-a268-4b9a-baad-a42b31e01fd2

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

/-- Occupation discount remains continuous in calendar time for merely
measurable reserve paths. In particular left-continuous dividend
strategies do not require any extra continuity of the reserve here. -/
theorem solution {Ω : Type*} (U : ℝ≥0 → Ω → ℝ)
    (hU : ∀ ω, Measurable (fun t => U t ω)) (p q : ℝ) :
    ∀ ω, Continuous (fun t : ℝ≥0 => ENNReal.ofReal
      (Real.exp (-q*(t:ℝ)-p*(negativeOccupation U t ω).toReal))) := by
  let A (t : ℝ≥0) (ω : Ω) := (negativeOccupation U t ω).toReal
  have hVol (t : ℝ≥0) (ω : Ω) : negativeOccupation U t ω ≠ ⊤ := by
    refine ne_of_lt (lt_of_le_of_lt (measure_mono ?_) (isCompact_Icc.measure_lt_top : volume (Icc (0:ℝ) (t:ℝ)) < ⊤))
    exact fun r hr => ⟨hr.1.le,hr.2.1⟩
  have hInc (ω : Ω) {s t : ℝ≥0} (hst : s ≤ t) :
      0 ≤ A t ω - A s ω ∧ A t ω - A s ω ≤ (t:ℝ)-(s:ℝ) := by
    let N (u : ℝ≥0) : Set ℝ := {r | 0 < r ∧ r ≤ (u:ℝ) ∧ U r.toNNReal ω < 0}
    have hSec : Measurable (fun s => U s ω) := hU ω
    have hn (u : ℝ≥0) : MeasurableSet (N u) :=
      (measurableSet_lt measurable_const measurable_id).inter
      ((measurableSet_le measurable_id measurable_const).inter
        (measurableSet_lt (hSec.comp measurable_real_toNNReal) measurable_const))
    have hSub : N s ⊆ N t := fun v hv => ⟨hv.1,hv.2.1.trans (by exact_mod_cast hst),hv.2.2⟩
    have hd : N t \ N s ⊆ Ioc (s:ℝ) (t:ℝ) := by
      intro v hv
      refine ⟨lt_of_not_ge (fun h => hv.2 ⟨hv.1.1,h,hv.1.2.2⟩),hv.1.2.1⟩
    have he : volume (N t \ N s) = volume (N t) - volume (N s) :=
      measure_sdiff hSub (hn s).nullMeasurableSet (hVol s ω)
    have hk : volume (N s) ≤ volume (N t) := measure_mono hSub
    have hD (u : ℝ≥0) : A u ω = (volume (N u)).toReal := rfl
    rw [hD s,hD t,←ENNReal.toReal_sub_of_le hk (hVol t ω),←he]
    refine ⟨ENNReal.toReal_nonneg,?_⟩
    have hF : volume (Ioc (s:ℝ) (t:ℝ)) ≠ ⊤ := ne_of_lt
      ((measure_mono (μ := volume) Ioc_subset_Icc_self).trans_lt isCompact_Icc.measure_lt_top)
    have H := ENNReal.toReal_mono hF (measure_mono hd)
    rwa [Real.volume_Ioc,ENNReal.toReal_ofReal (sub_nonneg.mpr (by exact_mod_cast hst))] at H
  have hC (ω : Ω) : Continuous (fun t => A t ω) := by
    apply LipschitzWith.continuous (K := 1)
    intro s t
    rw [ENNReal.coe_one,one_mul,edist_dist,edist_dist,
      ENNReal.ofReal_le_ofReal_iff (dist_nonneg : 0 ≤ dist s t),Real.dist_eq,NNReal.dist_eq]
    rcases le_total s t with h | h
    · have H := hInc ω h
      rw [abs_of_nonpos (by linarith [H.1]), abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast h))]
      linarith [H.2]
    · have H := hInc ω h
      rw [abs_of_nonneg H.1,abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]
      exact H.2
  intro ω
  exact ENNReal.continuous_ofReal.comp (Real.continuous_exp.comp
    ((continuous_const.mul NNReal.continuous_coe).sub (continuous_const.mul (hC ω))))
