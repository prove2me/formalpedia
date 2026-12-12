-- Prove2me | solution 1 for ExPostPrivacy.odometer
-- status  : ACCEPTED   (prove)
-- author  : @madhavs
-- created : 2026-12-12T04:28:57.972614+00:00
-- url     : https://prove2.me/submissions/72b8706d-30f4-45ff-9045-cf40dce1c344

import Theorems.hex_ea.hex_a9.Thm_RRV16_theorem_3_4
import Definitions.hex_d3.hex_f0.Def_ExPostPrivacy_Certificate
import Definitions.hex_43.hex_83.Def_RRV16_Interaction

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

open ExPostPrivacy
open RRV16

private def reversed {Y : Type} (G : PureGame Y) : PureGame Y where
  eps := G.eps
  eps_nonneg := G.eps_nonneg
  law b := G.law (!b)
  pure_dp b := G.pure_dp (!b)

private theorem reversed_run {Y : Type} (G : PureGame Y) (b : Bool) (k : ℕ) (h : List Y) :
    run (reversed G) (fun _ => True) b k h = run G (fun _ => True) (!b) k h := by
  induction k generalizing h with
  | zero => rfl
  | succ k ih =>
    rw [run, run, if_pos trivial, if_pos trivial]
    exact congrArg ((G.law (!b) h).bind) (funext fun y => ih _)

private theorem reversed_view {S Y : Type} (seed : PMF S) (G : S → PureGame Y)
    (b : Bool) (k : ℕ) :
    view seed (fun s => reversed (G s)) (fun _ => True) b k =
    view seed G (fun _ => True) (!b) k := by
  unfold view
  simp_rw [reversed_run]

private theorem dominated {V : Type} [MeasurableSpace V] [MeasurableSingletonClass V]
    (p q : PMF V) (v : V) (hv : p v ≠ 0) (E : ℝ)
    (he : absLoss p q v ≤ (E : WithTop ℝ)) :
    ENNReal.ofReal (Real.exp (-E)) ≤ q.toMeasure.rnDeriv p.toMeasure v := by
  unfold absLoss at he
  split at he
  next h =>
    have hq : q v ≠ 0 := fun h' => hv (h.mpr h')
    have hp' := ENNReal.toReal_pos hv (p.apply_ne_top v)
    have hq' := ENNReal.toReal_pos hq (q.apply_ne_top v)
    have hh := le_trans (le_abs_self _) (WithTop.coe_le_coe.mp he)
    have hr : Real.exp (-E) ≤ (q v).toReal / (p v).toReal := by
      have h1 := Real.exp_le_exp.mpr (neg_le_neg hh)
      rw [Real.exp_neg (Real.log _), Real.exp_log (div_pos hp' hq'), inv_div] at h1
      exact h1
    have hv' : p.toMeasure {v} ≠ 0 := by
      rwa [p.toMeasure_apply_singleton v (measurableSet_singleton v)]
    have ha : q.toMeasure.restrict {v} ≪ p.toMeasure := by
      intro S hS
      have hx : v ∉ S := fun hx => hv' (measure_mono_null (Set.singleton_subset_iff.mpr hx) hS)
      rw [Measure.restrict_apply' (measurableSet_singleton v),
        Set.inter_singleton_of_notMem hx, measure_empty]
    have hm : q.toMeasure.rnDeriv p.toMeasure v * p v = q v := by
      rw [← p.toMeasure_apply_singleton v (measurableSet_singleton v),
        ← q.toMeasure_apply_singleton v (measurableSet_singleton v),
        ← lintegral_singleton]
      have hs := measurableSet_singleton v
      have heq : (q.toMeasure.restrict {v}).rnDeriv p.toMeasure =ᵐ[p.toMeasure.restrict {v}]
          q.toMeasure.rnDeriv p.toMeasure := by
        filter_upwards [ae_restrict_of_ae (Measure.rnDeriv_restrict q.toMeasure p.toMeasure hs),
          ae_restrict_mem hs] with w hw hw' using hw.trans (Set.indicator_of_mem hw' _)
      rw [← lintegral_congr_ae heq, Measure.setLIntegral_rnDeriv ha, Measure.restrict_apply hs,
        Set.inter_self]
    rw [← ENNReal.mul_le_mul_iff_left hv (p.apply_ne_top v), hm]
    calc
      _ = ENNReal.ofReal (Real.exp (-E) * (p v).toReal) := by
        rw [ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_toReal (p.apply_ne_top v)]
      _ ≤ q v := (ENNReal.ofReal_le_iff_le_toReal (q.apply_ne_top v)).mpr
        ((le_div_iff₀ hp').mp hr)
  next h => simp at he


theorem solution {S Y : Type} [Countable S] [Countable Y]
    [MeasurableSpace (S × List Y)] [MeasurableSingletonClass (S × List Y)]
    (seed : PMF S) (G : S → RRV16.PureGame Y) (k : ℕ) :
    Certified (fun b b' : Bool => b ≠ b')
      (fun b => (RRV16.view seed G (fun _ => True) b k).toMeasure)
      (fun v => (RRV16.schedule (G v.1) v.2).sum) 0 := by
  refine ⟨fun _ => inferInstance, measurable_of_countable _, ?_, le_rfl, ?_⟩
  · intro v
    apply List.sum_nonneg
    intro r hr
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hr
    exact (G v.1).eps_nonneg _
  intro b b' hbb
  let p := view seed G (fun _ => True) b k
  let q := view seed G (fun _ => True) b' k
  let e := fun v : S × List Y => (schedule (G v.1) v.2).sum
  have h : p.toOuterMeasure {v | (e v : WithTop ℝ) < absLoss p q v} ≤ ENNReal.ofReal 0 := by
    have ho := (theorem_3_4 k 0 0 le_rfl le_rfl).1
    cases b <;> cases b'
    · contradiction
    · exact ho S Y seed G
    · have h := ho S Y seed (fun s => reversed (G s))
      dsimp only at h
      rw [reversed_view, reversed_view] at h
      exact h
    · contradiction
  rw [ENNReal.ofReal_zero, nonpos_iff_eq_zero, PMF.toOuterMeasure_apply_eq_zero_iff,
    Set.disjoint_left] at h
  change p.toMeasure {v | fails p.toMeasure q.toMeasure e v} ≤ _
  rw [ENNReal.ofReal_zero, nonpos_iff_eq_zero, PMF.toMeasure_apply_eq_toOuterMeasure,
    PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_left]
  intro v hv hf
  exact not_lt_of_ge (dominated p q v hv (e v) (le_of_not_gt (h hv))) hf
