-- Prove2me | solution 1 for Kyprianou.Ch06.monotoneLaplaceZeroAtomCriterion
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T09:11:45.414179+00:00
-- url     : https://prove2.me/submissions/e6d95578-5d6c-42a1-809e-ed0296347574

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Instances.ENNReal.Lemmas
open MeasureTheory Filter Set
open scoped ENNReal Topology
set_option autoImplicit false

/-- The monotone-convergence step in the proof of Exercise 6.8.
The transform is represented by a finite nonnegative exponent at each
integer parameter, with its monotone limiting integrand given explicitly. -/
theorem solution {Omega T : Type} [MeasurableSpace Omega] [MeasurableSpace T]
    (P : Measure Omega) [IsProbabilityMeasure P] (M : Measure T)
    (Y : Omega → Real) (hY : Measurable Y) (hpos : ∀ᵐ w ∂P, 0 ≤ Y w)
    (a : Nat → T → ENNReal) (ha : ∀ n, Measurable (a n))
    (hmono : Monotone a) (hfin : ∀ n, (∫⁻ t, a n t ∂M) ≠ ⊤)
    (hLaplace : ∀ n : Nat, (∫ w, Real.exp (-(n : Real) * Y w) ∂P) =
      Real.exp (- (∫⁻ t, a n t ∂M).toReal)) :
    P {w | Y w = 0} = 0 ↔ (∫⁻ t, (⨆ n, a n t) ∂M) = ⊤ := by
  let f : Nat → Omega → Real := fun n w => Real.exp (-(n : Real) * Y w)
  let g : Omega → Real := ({w | Y w = 0} : Set Omega).indicator (fun _ => 1)
  have hg : MeasurableSet {w | Y w = 0} := measurableSet_eq_fun hY measurable_const
  have hDCT : Tendsto (fun n => ∫ w, f n w ∂P) atTop (𝓝 (∫ w, g w ∂P)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => (1 : Real))
      (fun n => (show Measurable (f n) by dsimp [f]; fun_prop).aestronglyMeasurable)
      (integrable_const _)
    · intro n
      filter_upwards [hpos] with w hw
      dsimp [f]
      rw [abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (by nlinarith [Nat.cast_nonneg (α := Real) n])
    · filter_upwards [hpos] with w hw
      by_cases hz : Y w = 0
      · simp [f,g,hz]
      · have hlim : Tendsto (fun n : Nat => (n : Real) * Y w) atTop atTop :=
          tendsto_natCast_atTop_atTop.atTop_mul_const (lt_of_le_of_ne hw (Ne.symm hz))
        have hl := Real.tendsto_exp_neg_atTop_nhds_zero.comp hlim
        simpa [f,g,hz,Function.comp_def,neg_mul] using hl
  have hgint : (∫ w, g w ∂P) = (P {w | Y w = 0}).toReal := by
    rw [show g = ({w | Y w = 0} : Set Omega).indicator (fun _ => 1) from rfl,
      integral_indicator hg]
    simp [measureReal_def]
  rw [hgint] at hDCT
  let b : Nat → ENNReal := fun n => ∫⁻ t, a n t ∂M
  have hb : Monotone b := fun i j hij => lintegral_mono (hmono hij)
  have hsup : (∫⁻ t, (⨆ n, a n t) ∂M) = ⨆ n, b n := lintegral_iSup ha hmono
  have hlim : Tendsto (fun n => Real.exp (-(b n).toReal)) atTop
      (𝓝 (P {w | Y w = 0}).toReal) := by
    simpa only [f,b,hLaplace] using hDCT
  rw [hsup]
  by_cases htop : (⨆ n, b n) = ⊤
  · have hdiv : Tendsto (fun n => (b n).toReal) atTop atTop := by
      apply tendsto_atTop.2
      intro r
      obtain ⟨n,hn⟩ := lt_iSup_iff.mp (show ENNReal.ofReal (max r 0) < ⨆ n, b n by
        rw [htop]; exact ENNReal.ofReal_lt_top)
      filter_upwards [eventually_ge_atTop n] with k hk
      have hh := (ENNReal.ofReal_lt_iff_lt_toReal (le_max_right r 0) (hfin n)).mp hn
      exact le_trans (le_max_left r 0) (le_trans hh.le (ENNReal.toReal_mono (hfin k) (hb hk)))
    have hzero := tendsto_nhds_unique hlim (Real.tendsto_exp_neg_atTop_nhds_zero.comp hdiv)
    have hm := ((ENNReal.toReal_eq_zero_iff _).mp hzero).resolve_right (measure_ne_top P _)
    simp [htop,hm]
  · have hfinlim := (ENNReal.tendsto_toReal htop).comp (tendsto_atTop_iSup hb)
    have hexp := (Real.continuous_exp.continuousAt.tendsto.comp hfinlim.neg)
    have he := tendsto_nhds_unique hlim hexp
    have hne : P {w | Y w = 0} ≠ 0 := by
      intro hz
      rw [hz,ENNReal.toReal_zero] at he
      exact (Real.exp_ne_zero _).symm he
    simp [htop,hne]
