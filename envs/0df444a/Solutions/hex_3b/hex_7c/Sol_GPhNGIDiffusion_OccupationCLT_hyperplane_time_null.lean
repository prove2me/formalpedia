-- Prove2me | solution 1 for GPhNGIDiffusion.OccupationCLT.hyperplane_time_null
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T07:16:24.083324+00:00
-- url     : https://prove2.me/submissions/c43594ca-3fcf-43a8-9141-792ff4e8707f

import Mathlib
import Theorems.hex_ce.hex_25.Thm_GPhNGIDiffusion_OccupationCLT_proposition_3_7
import Theorems.hex_48.hex_69.Thm_GPhNGIDiffusion_OccupationCLT_solution_adapted
import Theorems.hex_ef.hex_4f.Thm_GPhNGIDiffusion_OccupationCLT_drift_lipschitz

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

namespace GPhNGIDiffusion.OccupationCLT.HypWork

open GPhNGIDiffusion.OccupationCLT

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

lemma eDot_cont : Continuous (eDot : E d → ℝ) := by
  unfold eDot; fun_prop

/-- The integrand of `L^ε`. -/
noncomputable def wt (ε y : ℝ) : ℝ := if |y| ≤ ε then -y ^ 2 / ε ^ 2 + 1 else 0

lemma wt_eq_max (ε : ℝ) (hε : 0 < ε) (y : ℝ) : wt ε y = max (-y ^ 2 / ε ^ 2 + 1) 0 := by
  unfold wt
  have hn : -y ^ 2 / ε ^ 2 = -(y ^ 2 / ε ^ 2) := neg_div _ _
  split_ifs with h
  · symm; apply max_eq_left
    have : y ^ 2 ≤ ε ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
    have : y ^ 2 / ε ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; exact this
    linarith
  · symm; apply max_eq_right
    push Not at h
    have : ε ^ 2 < y ^ 2 := by
      rw [← sq_abs y]; exact pow_lt_pow_left₀ h hε.le (by norm_num)
    have : 1 < y ^ 2 / ε ^ 2 := by rw [one_lt_div (by positivity)]; exact this
    linarith

lemma wt_cont (ε : ℝ) (hε : 0 < ε) : Continuous (wt ε) := by
  have : wt ε = fun y => max (-y ^ 2 / ε ^ 2 + 1) 0 := funext (wt_eq_max ε hε)
  rw [this]; fun_prop

lemma wt_mem (ε : ℝ) (hε : 0 < ε) (y : ℝ) : 0 ≤ wt ε y ∧ wt ε y ≤ 1 := by
  rw [wt_eq_max ε hε]
  refine ⟨le_max_right _ _, max_le ?_ zero_le_one⟩
  have : 0 ≤ y ^ 2 / ε ^ 2 := by positivity
  have hn : -y ^ 2 / ε ^ 2 = -(y ^ 2 / ε ^ 2) := neg_div _ _
  linarith

lemma wt_zero (ε : ℝ) (hε : 0 < ε) : wt ε 0 = 1 := by
  simp [wt, hε.le]

/-- Lebesgue time on the hyperplane during `[0, T]` has zero expectation. -/
lemma lintegral_hyp_zero (M : Model d) (P : Measure Ω) (B : ℝ≥0 → Ω → E d)
    (X : E d → ℝ≥0 → Ω → E d) (hX : IsDiffusion M P B X) (x : E d) (T : ℝ) (hT : 0 ≤ T) :
    ∀ᵐ ω ∂P, volume ({r : ℝ | eDot (X x r.toNNReal ω) = 0} ∩ Set.Icc 0 T) = 0 := by
  have hX' := hX
  obtain ⟨hP, hB, hsol⟩ := hX'
  obtain ⟨C, c, hC, hc, hbd⟩ := proposition_3_7 M P B X hX
  obtain ⟨-, hmeasX, -⟩ := solution_adapted M.g M.Cop.toNNReal (drift_lipschitz M).1 M.σ B hB.1
    X hsol x
  have hXc : ∀ ω, Continuous fun r : ℝ => eDot (X x r.toNNReal ω) := fun ω =>
    eDot_cont.comp (((hsol x ω).1).comp continuous_real_toNNReal)
  have hXm : ∀ r : ℝ, Measurable fun ω => eDot (X x r.toNNReal ω) := fun r =>
    eDot_cont.measurable.comp (hmeasX _)
  -- joint measurability of `(ω, r) ↦ e′X_r(ω)`
  have hjm : Measurable (fun q : Ω × ℝ => eDot (X x q.2.toNNReal q.1)) := by
    have h : Measurable (Function.uncurry fun (r : ℝ) (ω : Ω) => eDot (X x r.toNNReal ω)) :=
      measurable_uncurry_of_continuous_of_measurable hXc hXm
    have h2 := h.comp (measurable_swap (α := Ω) (β := ℝ))
    exact h2
  set Z : Ω → ℝ≥0∞ := fun ω =>
    ∫⁻ r in Set.Icc 0 T, Set.indicator {r : ℝ | eDot (X x r.toNNReal ω) = 0} 1 r with hZ
  have hZeq : ∀ ω, Z ω = volume ({r : ℝ | eDot (X x r.toNNReal ω) = 0} ∩ Set.Icc 0 T) := by
    intro ω
    have hms : MeasurableSet {r : ℝ | eDot (X x r.toNNReal ω) = 0} :=
      (isClosed_eq (hXc ω) continuous_const).measurableSet
    simp only [hZ]
    rw [lintegral_indicator_one hms, Measure.restrict_apply hms]
  have hZm : Measurable Z := by
    have hset : MeasurableSet {q : Ω × ℝ | eDot (X x q.2.toNNReal q.1) = 0} :=
      hjm (measurableSet_singleton 0)
    have hind : Measurable (fun q : Ω × ℝ =>
        Set.indicator {r : ℝ | eDot (X x r.toNNReal q.1) = 0} (1 : ℝ → ℝ≥0∞) q.2) := by
      have : (fun q : Ω × ℝ =>
          Set.indicator {r : ℝ | eDot (X x r.toNNReal q.1) = 0} (1 : ℝ → ℝ≥0∞) q.2) =
          Set.indicator {q : Ω × ℝ | eDot (X x q.2.toNNReal q.1) = 0} 1 := by
        funext q; simp [Set.indicator]
      rw [this]; exact measurable_const.indicator hset
    exact hind.lintegral_prod_right'
  -- `1{y = 0} ≤ w_ε(y)` and the occupation estimate
  have hbound : ∀ ε : ℝ, 0 < ε → ∫⁻ ω, Z ω ∂P ≤
      ENNReal.ofReal (C * ε * Real.exp (c * T.toNNReal) * (1 + ‖x‖) * (1 + T.toNNReal)) := by
    intro ε hε
    set L : Ω → ℝ := fun ω => weightedOcc X ε x T.toNNReal ω with hL
    have hLeq : ∀ ω, L ω = ∫ r in Set.Icc 0 T, wt ε (eDot (X x r.toNNReal ω)) := by
      intro ω
      simp only [hL, weightedOcc, Real.coe_toNNReal _ hT]
      rw [intervalIntegral.integral_of_le hT, integral_Icc_eq_integral_Ioc]
      rfl
    have hwc : ∀ ω, Continuous fun r : ℝ => wt ε (eDot (X x r.toNNReal ω)) :=
      fun ω => (wt_cont ε hε).comp (hXc ω)
    have hLnn : ∀ ω, 0 ≤ L ω := fun ω => by
      rw [hLeq]; exact setIntegral_nonneg measurableSet_Icc fun r _ => (wt_mem ε hε _).1
    have hLm : Measurable L := by
      have hj : Measurable (fun q : Ω × ℝ => wt ε (eDot (X x q.2.toNNReal q.1))) :=
        (wt_cont ε hε).measurable.comp hjm
      have h := hj.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Set.Icc 0 T))
      have : L = fun ω => ∫ r in Set.Icc 0 T, wt ε (eDot (X x r.toNNReal ω)) := funext hLeq
      rw [this]; exact h.measurable
    have hLle : ∀ ω, L ω ≤ T := by
      intro ω
      rw [hLeq]
      calc ∫ r in Set.Icc 0 T, wt ε (eDot (X x r.toNNReal ω))
          ≤ ∫ r in Set.Icc 0 T, (1 : ℝ) :=
            setIntegral_mono_on ((hwc ω).integrableOn_Icc) (integrableOn_const (by simp))
              measurableSet_Icc fun r _ => (wt_mem ε hε _).2
        _ = T := by simp [hT]
    have hLi : Integrable L P :=
      Integrable.of_bound hLm.aestronglyMeasurable T (Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hLnn ω)]; exact hLle ω)
    have hZle : ∀ ω, Z ω ≤ ENNReal.ofReal (L ω) := by
      intro ω
      rw [hLeq, ofReal_integral_eq_lintegral_ofReal ((hwc ω).integrableOn_Icc)
        (Eventually.of_forall fun r => (wt_mem ε hε _).1)]
      refine lintegral_mono fun r => ?_
      by_cases h : eDot (X x r.toNNReal ω) = 0
      · rw [Set.indicator_of_mem (show r ∈ {r : ℝ | eDot (X x r.toNNReal ω) = 0} from h), h,
          wt_zero ε hε]
        simp
      · rw [Set.indicator_of_notMem (show r ∉ {r : ℝ | eDot (X x r.toNNReal ω) = 0} from h)]
        exact zero_le
    calc ∫⁻ ω, Z ω ∂P ≤ ∫⁻ ω, ENNReal.ofReal (L ω) ∂P := lintegral_mono hZle
      _ = ENNReal.ofReal (∫ ω, L ω ∂P) :=
          (ofReal_integral_eq_lintegral_ofReal hLi (Eventually.of_forall hLnn)).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal (hbd ε hε T.toNNReal x)
  have hzero : ∫⁻ ω, Z ω ∂P = 0 := by
    set K : ℝ := C * Real.exp (c * T.toNNReal) * (1 + ‖x‖) * (1 + T.toNNReal) with hK
    have hK0 : 0 < K := by positivity
    refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun δ hδ _ => ?_) zero_le
    have h := hbound (δ / K) (by positivity)
    rw [zero_add]
    calc ∫⁻ ω, Z ω ∂P ≤ _ := h
      _ = ENNReal.ofReal δ := by
          congr 1; rw [hK]; field_simp
      _ = (δ : ℝ≥0∞) := ENNReal.ofReal_coe_nnreal
  have hae := (lintegral_eq_zero_iff hZm).1 hzero
  filter_upwards [hae] with ω hω
  rw [← hZeq]; exact hω

theorem hyperplane_time_null (M : Model d) (P : Measure Ω) (B : ℝ≥0 → Ω → E d)
    (X : E d → ℝ≥0 → Ω → E d) (hX : IsDiffusion M P B X) (x : E d) :
    ∀ᵐ ω ∂P, volume {r : ℝ | 0 ≤ r ∧ eDot (X x r.toNNReal ω) = 0} = 0 := by
  have h := fun n : ℕ => lintegral_hyp_zero M P B X hX x n (Nat.cast_nonneg n)
  rw [← ae_all_iff] at h
  filter_upwards [h] with ω hω
  refine measure_mono_null ?_ (measure_iUnion_null hω)
  intro r hr
  obtain ⟨n, hn⟩ := exists_nat_ge r
  exact Set.mem_iUnion.2 ⟨n, hr.2, hr.1, hn⟩

end GPhNGIDiffusion.OccupationCLT.HypWork

open MeasureTheory
open scoped NNReal
open GPhNGIDiffusion.OccupationCLT

theorem solution {d : ℕ} (M : Model d) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (B : ℝ≥0 → Ω → E d) (X : E d → ℝ≥0 → Ω → E d)
    (hX : IsDiffusion M P B X) (x : E d) :
    ∀ᵐ ω ∂P, volume {r : ℝ | 0 ≤ r ∧ eDot (X x r.toNNReal ω) = 0} = 0 :=
  GPhNGIDiffusion.OccupationCLT.HypWork.hyperplane_time_null M P B X hX x
