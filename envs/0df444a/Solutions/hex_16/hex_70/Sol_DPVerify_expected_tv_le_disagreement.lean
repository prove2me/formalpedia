-- Prove2me | solution 1 for DPVerify.expected_tv_le_disagreement
-- status  : ACCEPTED   (prove)
-- author  : @pets
-- created : 2026-12-09T02:59:03.509997+00:00
-- url     : https://prove2.me/submissions/f49d4020-323d-4c80-81e7-42d1f1be8b65

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Tactic
import Definitions.hex_61.hex_bc.Def_DPVerify_RandAlg
import Definitions.hex_18.hex_6d.Def_DPVerify_IsReplicableAt

open MeasureTheory DPVerify
open scoped ENNReal BigOperators

private noncomputable def msgIndicator {M : Type} (m a : M) : ℝ :=
  ({m} : Set M).indicator (fun _ => (1 : ℝ)) a

private lemma msgPointSum {M : Type} [Fintype M] (a b : M) :
    (1 / 2 : ℝ) * ∑ m, |msgIndicator m a - msgIndicator m b| =
      {q : M × M | q.1 ≠ q.2}.indicator (fun _ => (1 : ℝ)) (a,b) := by
  classical
  by_cases hab : a = b
  · subst b
    simp [msgIndicator]
  · have hh (m : M) : |msgIndicator m a - msgIndicator m b| =
        (if a = m then (1 : ℝ) else 0) + (if b = m then (1 : ℝ) else 0) := by
      by_cases ha : a = m <;> by_cases hb : b = m
      · exact (hab (ha.trans hb.symm)).elim
      all_goals simp [msgIndicator, Set.indicator, ha, hb]
    simp [hh, Finset.sum_add_distrib, Finset.sum_ite_eq, hab]
    <;> norm_num

private lemma boundedI {Z : Type} [MeasurableSpace Z] (μ : Measure Z) [IsFiniteMeasure μ]
    {f : Z → ℝ} (hf : Measurable f) {c : ℝ} (hc : ∀ z, |f z| ≤ c) :
    Integrable f μ :=
  (integrable_const c).mono' hf.aestronglyMeasurable
    (Filter.Eventually.of_forall fun z => by simpa [Real.norm_eq_abs] using hc z)

private lemma indicatorMeas {Z M : Type} [MeasurableSpace Z] [MeasurableSpace M]
    [DiscreteMeasurableSpace M] {f : Z → M} (hf : Measurable f) (m : M) :
    Measurable (fun z => msgIndicator m (f z)) :=
  (measurable_const (a := (1 : ℝ))).indicator (measurableSet_singleton m) |>.comp hf

private lemma indicatorBound {M : Type} (m a : M) :
    0 ≤ msgIndicator m a ∧ msgIndicator m a ≤ 1 := by
  classical
  by_cases h : a = m <;> simp [msgIndicator, h]

private lemma indicatorSubBound {M : Type} (m a b : M) :
    |msgIndicator m a - msgIndicator m b| ≤ 1 := by
  have ha := indicatorBound m a
  have hb := indicatorBound m b
  exact abs_le.mpr ⟨by linarith [ha.1,hb.2], by linarith [ha.2,hb.1]⟩

private lemma lawByIntegral {X M : Type} [MeasurableSpace X] [MeasurableSpace M]
    [DiscreteMeasurableSpace M] {s : ℕ} (A : RandAlg X M s) (S : Fin s → X) (m : M) :
    (A.law S {m}).toReal = ∫ r, msgIndicator m (A.run S r) ∂A.P := by
  have hr : Measurable (A.run S) :=
    A.measurable_run.comp (measurable_const.prodMk measurable_id)
  unfold RandAlg.law
  rw [Measure.map_apply hr (measurableSet_singleton m)]
  change A.P.real (A.run S ⁻¹' {m}) = _
  rw [← integral_indicator_one (hr (measurableSet_singleton m))]
  apply integral_congr_ae
  filter_upwards [] with r
  rfl

#print axioms msgPointSum
#print axioms lawByIntegral
theorem solution (X M : Type) [MeasurableSpace X] [Fintype M]
    [MeasurableSpace M] [DiscreteMeasurableSpace M] (s : ℕ) (A : RandAlg X M s)
    (D : ProbabilityMeasure X) :
    (∫ S, (1 / 2 : ℝ) * ∑ m, |(A.law S {m}).toReal -
        ∫ S', (A.law S' {m}).toReal ∂(Measure.pi fun _ : Fin s => (D : Measure X))|
        ∂(Measure.pi fun _ : Fin s => (D : Measure X))) ≤
      (((Measure.pi fun _ : Fin s => (D : Measure X)).prod
          ((Measure.pi fun _ : Fin s => (D : Measure X)).prod A.P))
        {q | A.run q.1 q.2.2 ≠ A.run q.2.1 q.2.2}).toReal ∧
    ∀ ρ : ℝ, IsReplicableAt A D ρ →
      (∫ S, (1 / 2 : ℝ) * ∑ m, |(A.law S {m}).toReal -
          ∫ S', (A.law S' {m}).toReal ∂(Measure.pi fun _ : Fin s => (D : Measure X))|
          ∂(Measure.pi fun _ : Fin s => (D : Measure X))) ≤ ρ := by
  classical
  let T := Fin s → X
  let μ : Measure T := Measure.pi fun _ : Fin s => (D : Measure X)
  let ν : Measure (T × A.Ω) := μ.prod A.P
  let η : Measure (T × (T × A.Ω)) := μ.prod ν
  letI : IsProbabilityMeasure μ := by unfold μ; infer_instance
  letI : IsProbabilityMeasure ν := by unfold ν; infer_instance
  letI : IsProbabilityMeasure η := by unfold η; infer_instance
  let F (m : M) (z : T × A.Ω) := msgIndicator m (A.run z.1 z.2)
  have hF (m : M) : Measurable (F m) := indicatorMeas A.measurable_run m
  have intF (m : M) : Integrable (F m) ν := by
    refine boundedI ν (c := 1) (hF m) ?_
    intro z
    have h := indicatorBound m (A.run z.1 z.2)
    exact (abs_of_nonneg h.1).trans_le h.2
  have hFrow (m : M) (S : T) : Measurable (fun r => F m (S,r)) :=
    (hF m).comp (measurable_const.prodMk measurable_id)
  have pre (m : M) (S : T) :
      ∫ z, F m (S,z.2) ∂ν = (A.law S {m}).toReal := by
    have hi : Integrable (fun z : T × A.Ω => F m (S,z.2)) ν := by
      refine boundedI ν (c := 1) ((hFrow m S).comp measurable_snd) ?_
      intro z
      have h := indicatorBound m (A.run S z.2)
      exact (abs_of_nonneg h.1).trans_le h.2
    rw [show ν = μ.prod A.P from rfl, integral_prod _ hi]
    simp only [integral_const, probReal_univ, one_smul]
    exact (lawByIntegral A S m).symm
  have post (m : M) :
      ∫ z, F m z ∂ν = ∫ S', (A.law S' {m}).toReal ∂μ := by
    rw [show ν = μ.prod A.P from rfl, integral_prod _ (intF m)]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun S => (lawByIntegral A S m).symm
  let H (m : M) (S : T) (z : T × A.Ω) := F m (S,z.2) - F m z
  have hH (m : M) : Measurable (Function.uncurry (H m)) := by
    exact ((hF m).comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))).sub
      ((hF m).comp measurable_snd)
  have hHrow (m : M) (S : T) : Measurable (H m S) :=
    (hH m).comp (measurable_const.prodMk measurable_id)
  have hAbs (m : M) (S : T) : Integrable (fun z => |H m S z|) ν := by
    refine boundedI ν (c := 1) (continuous_abs.measurable.comp (hHrow m S)) ?_
    intro z
    rw [abs_abs]
    exact indicatorSubBound m _ _
  have hab (m : M) (S : T) :
      |(A.law S {m}).toReal - ∫ S', (A.law S' {m}).toReal ∂μ| ≤
          ∫ z, |H m S z| ∂ν := by
    have hi : Integrable (fun z : T × A.Ω => F m (S,z.2)) ν := by
      refine boundedI ν (c := 1) ((hFrow m S).comp measurable_snd) ?_
      intro z
      have h := indicatorBound m (A.run S z.2)
      exact (abs_of_nonneg h.1).trans_le h.2
    have hh : (∫ z, H m S z ∂ν) =
        (A.law S {m}).toReal - (∫ S', (A.law S' {m}).toReal ∂μ) := by
      unfold H
      rw [integral_sub hi (intF m), pre, post]
    rw [← hh]
    simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ := ν) (H m S)
  let E : Set (T × (T × A.Ω)) := {z | A.run z.1 z.2.2 ≠ A.run z.2.1 z.2.2}
  have me : MeasurableSet E := by
    apply MeasurableSet.compl
    exact measurableSet_eq_fun
      (A.measurable_run.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
      (A.measurable_run.comp measurable_snd)
  let G := E.indicator (fun _ => (1 : ℝ))
  have g_int : Integrable G η := (integrable_const 1).indicator me
  let LHS (S : T) := (1 / 2 : ℝ) * ∑ m, |(A.law S {m}).toReal -
      ∫ S', (A.law S' {m}).toReal ∂μ|
  have point (S : T) : LHS S ≤ ∫ z, G (S,z) ∂ν := by
    unfold LHS
    calc
      _ ≤ (1 / 2 : ℝ) * ∑ m, ∫ z, |H m S z| ∂ν :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ => hab m S) (by norm_num)
      _ = ∫ z, (1 / 2 : ℝ) * ∑ m, |H m S z| ∂ν := by
        rw [integral_const_mul, integral_finsetSum _ (fun m _ => hAbs m S)]
      _ = _ := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun z => msgPointSum (A.run S z.2) (A.run z.1 z.2)
  have lhs_i : Integrable LHS μ := by
    unfold LHS
    apply Integrable.const_mul
    apply integrable_finsetSum
    intro m _
    have hi := (intF m).integral_prod_left
    have hprob : Integrable (fun S => (A.law S {m}).toReal) μ := by
      simpa only [lawByIntegral A] using hi
    exact (hprob.sub (integrable_const _)).abs
  have first : (∫ S, LHS S ∂μ) ≤ (η E).toReal := by
    calc
      _ ≤ (∫ S, ∫ z, G (S,z) ∂ν ∂μ) := integral_mono lhs_i g_int.integral_prod_left point
      _ = ∫ z, G z ∂η := (integral_prod G g_int).symm
      _ = _ := integral_indicator_one me
  change (∫ S, LHS S ∂μ) ≤ (η E).toReal ∧ _
  refine ⟨first, fun ρ hr => first.trans ?_⟩
  let B : Set (T × (T × A.Ω)) := {z | A.run z.1 z.2.2 = A.run z.2.1 z.2.2}
  have hb : MeasurableSet B := by
    simpa only [B, E, Set.compl_setOf, not_not] using me.compl
  have c : E = Bᶜ := rfl
  change ENNReal.ofReal (1 - ρ) ≤ η B at hr
  have hv := (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top (measure_ne_top η B)).mpr hr
  have hr' : 1 - ρ ≤ (η B).toReal := (show 1 - ρ ≤ (ENNReal.ofReal (1 - ρ)).toReal by rw [ENNReal.toReal_ofReal']; exact le_max_left _ _).trans hv
  change η.real E ≤ ρ
  rw [c, measureReal_compl hb, probReal_univ]
  change 1 - (η B).toReal ≤ ρ
  linarith

#print axioms solution
