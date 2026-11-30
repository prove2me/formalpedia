-- Prove2me | solution 1 for BauerleRiederMDP.PDMDP.PD.usc_relaxed_L
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T09:53:56.559781+00:00
-- url     : https://prove2.me/submissions/a942dbf1-bada-48d0-bd00-042bd786afd6

import Mathlib
import Definitions.hex_0f.hex_5b.Def_BauerleRiederMDP_PDMDP_Model_ConvexLinearConcave
import Definitions.hex_6c.hex_de.Def_BauerleRiederMDP_PDMDP_JumpModel_ContinuityCompactness
import Definitions.hex_c8.hex_dd.Def_BauerleRiederMDP_PDMDP_JumpModel_IsUpperBounding
import Definitions.hex_e2.hex_7f.Def_BauerleRiederMDP_PDMDP_JumpModel_Vinf
import Definitions.hex_0c.hex_b1.Def_BauerleRiederMDP_PDMDP_JumpModel_relaxedStage
import Definitions.hex_bd.hex_66.Def_BauerleRiederMDP_PDMDP_Model
import Definitions.hex_d3.hex_07.Def_BauerleRiederMDP_PDMDP_JumpModel_UncontrolledFlow
open MeasureTheory ProbabilityTheory Filter Topology
open MDPFinance.PDMDP (erealIntegral IBbPlus)
namespace BauerleRiederMDP.PDMDP.PD
structure StageBounds {S Act : Type*} [MeasurableSpace S] (D : StageModel S Act) (b : S → ℝ)
    (cr α : ℝ) : Prop where
  b_meas : Measurable b
  b_nonneg : ∀ x, 0 ≤ b x
  cr_nonneg : 0 ≤ cr
  α_nonneg : 0 ≤ α
  α_lt : α < 1
  rew_le : ∀ x a, D.rew x a ≤ ((cr * b x : ℝ) : EReal)
  kern_b : ∀ x a, ∫⁻ z, ENNReal.ofReal (b z) ∂(D.kern x a) ≤ ENNReal.ofReal (α * b x)
  kern_finite : ∀ x a, IsFiniteMeasure (D.kern x a)
noncomputable def _root_.BauerleRiederMDP.PDMDP.DecisionRule.toRelaxed {S U : Type*} [MeasurableSpace S] [MeasurableSpace U]
    (f : DecisionRule S U) : RelaxedDecisionRule S U :=
  ⟨Kernel.deterministic f.1 f.2, inferInstance⟩
theorem _root_.BauerleRiederMDP.PDMDP.DecisionRule.toRelaxed_control {S U : Type*} [MeasurableSpace S] [MeasurableSpace U]
    (f : DecisionRule S U) (x : S) : f.toRelaxed.control x = (f.control x).toRelaxed := by
  apply Subtype.ext
  ext t s hs
  simp [RelaxedDecisionRule.control, DecisionRule.toRelaxed, ControlFn.toRelaxed,
    DecisionRule.control, Kernel.comap_apply, Kernel.deterministic_apply]
section stage
variable {E U : Type*} [TopologicalSpace E] [MeasurableSpace E] [MeasurableSpace U]
theorem stage_J_eq (M : JumpModel E U) :
    ∀ (n : ℕ) (π : ℕ → E → ControlFn U) (x : E),
      M.stage.J n π x = M.relaxedStage.J n (fun k y => (π k y).toRelaxed) x
  | 0, _, _ => rfl
  | n + 1, π, x => by
    simp only [StageModel.J, StageModel.L]
    have : (M.stage.J n fun k => π (k + 1)) = M.relaxedStage.J n (fun k y => (π (k + 1) y).toRelaxed) :=
      funext fun y => stage_J_eq M n _ y
    rw [this]
    rfl
theorem stage_Jinf_eq (M : JumpModel E U) (π : ℕ → E → ControlFn U) (x : E) :
    M.stage.Jinf π x = M.relaxedStage.Jinf (fun k y => (π k y).toRelaxed) x := by
  simp only [StageModel.Jinf]
  congr 1
  funext n
  exact stage_J_eq M n π x
theorem stage_L_eq (M : JumpModel E U) (v : E → EReal) (x : E) (α : ControlFn U) :
    M.stage.L v x α = M.relaxedStage.L v x α.toRelaxed := rfl
end stage
end BauerleRiederMDP.PDMDP.PD

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal BoundedContinuousFunction
namespace BauerleRiederMDP.PDMDP.PD
variable {U : Type*} [MeasurableSpace U]
theorem measurable_negLog_unitInterval :
    Measurable fun s : unitInterval => -Real.log (s : ℝ) :=
  (Real.measurable_log.comp measurable_subtype_coe).neg
noncomputable def youngKernel (α : RelaxedControl U) : Kernel unitInterval U :=
  α.1.comap (fun s : unitInterval => -Real.log (s : ℝ)) measurable_negLog_unitInterval
instance (α : RelaxedControl U) : IsMarkovKernel (youngKernel α) := by
  have := α.2
  unfold youngKernel
  infer_instance
noncomputable def youngMeas (α : RelaxedControl U) : ProbabilityMeasure (unitInterval × U) :=
  ⟨(volume : Measure unitInterval) ⊗ₘ youngKernel α, by infer_instance⟩
namespace Yg
noncomputable def T (t : ℝ) : unitInterval := Set.projIcc 0 1 zero_le_one (Real.exp (-t))
theorem continuous_T : Continuous T :=
  continuous_projIcc.comp (Real.continuous_exp.comp continuous_neg)
theorem measurable_T : Measurable T := continuous_T.measurable
theorem T_coe {t : ℝ} (ht : 0 ≤ t) : ((T t : unitInterval) : ℝ) = Real.exp (-t) := by
  have hx : Real.exp (-t) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 (by linarith)⟩
  simp only [T, Set.projIcc_of_mem _ hx]
theorem negLog_T {t : ℝ} (ht : 0 ≤ t) : -Real.log (T t : ℝ) = t := by
  rw [T_coe ht, Real.log_exp]; ring
theorem T_negLog (s : unitInterval) (hs : 0 < (s : ℝ)) : T (-Real.log s) = s := by
  apply Subtype.ext
  have : Real.log s ≤ 0 := Real.log_nonpos s.2.1 s.2.2
  rw [T_coe (by linarith), neg_neg, Real.exp_log hs]
noncomputable def timeM : Measure ℝ :=
  (volume.restrict (Set.Ioi (0 : ℝ))).withDensity fun t => ENNReal.ofReal (Real.exp (-t))
theorem image_expNeg : (fun t : ℝ => Real.exp (-t)) '' Set.Ioi 0 = Set.Ioo 0 1 := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨Real.exp_pos _, Real.exp_lt_one_iff.2 (by simp at hx; linarith)⟩
  · rintro ⟨hy0, hy1⟩
    refine ⟨-Real.log y, ?_, ?_⟩
    · simp only [Set.mem_Ioi]; linarith [Real.log_neg hy0 hy1]
    · simp [Real.exp_log hy0]
theorem map_T : timeM.map T = (volume : Measure unitInterval) := by
  ext A hA
  rw [Measure.map_apply measurable_T hA, unitInterval.volume_apply]
  set B : Set ℝ := Subtype.val '' A with hBdef
  have hB : MeasurableSet B := unitInterval.measurableEmbedding_coe.measurableSet_image.2 hA
  have hcv := lintegral_image_eq_lintegral_abs_deriv_mul (s := Set.Ioi (0 : ℝ))
    (f := fun t => Real.exp (-t)) (f' := fun t => Real.exp (-t) * (-1)) measurableSet_Ioi
    (fun x _ => ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)).hasDerivWithinAt)
    ((Real.exp_injective.comp neg_injective).injOn) (B.indicator 1)
  rw [image_expNeg] at hcv
  have hBsub : B ⊆ Set.Icc 0 1 := by
    rintro _ ⟨a, -, rfl⟩; exact a.2
  have hL : ∫⁻ x in Set.Ioo (0 : ℝ) 1, B.indicator 1 x = volume B := by
    rw [setLIntegral_congr Ioo_ae_eq_Icc, lintegral_indicator_one hB,
      Measure.restrict_apply hB, Set.inter_eq_left.2 hBsub]
  rw [hL] at hcv
  rw [hcv, timeM, withDensity_apply _ (measurable_T hA), ← lintegral_indicator (measurable_T hA)]
  refine setLIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
  simp only [Set.mem_Ioi] at hx
  have habs : |Real.exp (-x) * (-1)| = Real.exp (-x) := by
    rw [mul_neg_one, abs_neg, abs_of_pos (Real.exp_pos _)]
  rw [habs]
  have hiff : Real.exp (-x) ∈ B ↔ x ∈ T ⁻¹' A := by
    rw [Set.mem_preimage, hBdef]
    constructor
    · rintro ⟨a, ha, hax⟩
      have : T x = a := Subtype.ext (by rw [T_coe hx.le, hax])
      rw [this]; exact ha
    · intro h; exact ⟨T x, h, T_coe hx.le⟩
  by_cases h : x ∈ T ⁻¹' A
  · rw [Set.indicator_of_mem (hiff.2 h), Set.indicator_of_mem h]; simp
  · rw [Set.indicator_of_notMem (fun h' => h (hiff.1 h')), Set.indicator_of_notMem h]; simp
theorem lintegral_unitInterval (f : unitInterval → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ s, f s = ∫⁻ t in Set.Ioi 0, ENNReal.ofReal (Real.exp (-t)) * f (T t) := by
  rw [← map_T, lintegral_map hf measurable_T, timeM]
  exact lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (hf.comp measurable_T)
theorem integral_unitInterval (F : unitInterval → ℝ) (hF : AEStronglyMeasurable F volume) :
    ∫ s, F s = ∫ t in Set.Ioi 0, Real.exp (-t) * F (T t) := by
  rw [← map_T] at hF ⊢
  rw [integral_map measurable_T.aemeasurable hF, timeM,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul]
theorem lintegral_youngMeas (β : RelaxedControl U) (G : unitInterval × U → ℝ≥0∞)
    (hG : Measurable G) :
    ∫⁻ p, G p ∂(youngMeas β : Measure (unitInterval × U)) =
      ∫⁻ t in Set.Ioi 0, ENNReal.ofReal (Real.exp (-t)) * ∫⁻ u, G (T t, u) ∂(β.1 t) := by
  show ∫⁻ p, G p ∂((volume : Measure unitInterval) ⊗ₘ youngKernel β) = _
  rw [Measure.lintegral_compProd hG, lintegral_unitInterval _ hG.lintegral_kernel_prod_right']
  refine setLIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
  simp only [youngKernel, Kernel.comap_apply, negLog_T (le_of_lt ht)]
theorem integral_youngMeas (β : RelaxedControl U) (H : unitInterval × U → ℝ)
    (hH : Measurable H) (hint : Integrable H (youngMeas β : Measure (unitInterval × U))) :
    ∫ p, H p ∂(youngMeas β : Measure (unitInterval × U)) =
      ∫ t in Set.Ioi 0, Real.exp (-t) * ∫ u, H (T t, u) ∂(β.1 t) := by
  show ∫ p, H p ∂((volume : Measure unitInterval) ⊗ₘ youngKernel β) = _
  rw [Measure.integral_compProd hint,
    integral_unitInterval _ hH.stronglyMeasurable.integral_kernel_prod_right'.aestronglyMeasurable]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
  simp only [youngKernel, Kernel.comap_apply, negLog_T (le_of_lt ht)]
noncomputable def wt (w : ℝ × U → ℝ) (p : unitInterval × U) : ℝ :=
  w (-Real.log (p.1 : ℝ), p.2) / (p.1 : ℝ)
theorem wt_T (w : ℝ × U → ℝ) {t : ℝ} (ht : 0 < t) (u : U) :
    wt w (T t, u) = w (t, u) / Real.exp (-t) := by
  simp [wt, T_coe ht.le]
theorem enorm_wt_sub (w : ℝ × U → ℝ) (g : unitInterval × U → ℝ) {t : ℝ} (ht : 0 < t) (u : U) :
    ENNReal.ofReal (Real.exp (-t)) * ‖wt w (T t, u) - g (T t, u)‖ₑ =
      ‖w (t, u) - Real.exp (-t) * g (T t, u)‖ₑ := by
  rw [wt_T w ht, ← Real.enorm_of_nonneg (Real.exp_pos _).le, ← enorm_mul]
  congr 1
  have := (Real.exp_pos (-t)).ne'
  field_simp
theorem enorm_wt (w : ℝ × U → ℝ) {t : ℝ} (ht : 0 < t) (u : U) :
    ENNReal.ofReal (Real.exp (-t)) * ‖wt w (T t, u)‖ₑ = ‖w (t, u)‖ₑ := by
  simpa using enorm_wt_sub w 0 ht u
variable [TopologicalSpace U]
theorem measurable_of_car [TopologicalSpace.MetrizableSpace U] [SecondCountableTopology U]
    [OpensMeasurableSpace U] {w : ℝ × U → ℝ} (hw : IsStrongCaratheodory w) : Measurable w := by
  have h := measurable_uncurry_of_continuous_of_measurable (u := fun (u : U) (t : ℝ) => w (t, u))
    (fun t => hw.1 t) (fun u => hw.2.1 u)
  have e : w = Function.uncurry (fun (u : U) (t : ℝ) => w (t, u)) ∘ Prod.swap := by
    funext p; rfl
  rw [e]; exact h.comp measurable_swap
theorem measurable_wt [TopologicalSpace.MetrizableSpace U] [SecondCountableTopology U]
    [OpensMeasurableSpace U] {w : ℝ × U → ℝ} (hw : IsStrongCaratheodory w) : Measurable (wt w) :=
  ((measurable_of_car hw).comp
    ((measurable_negLog_unitInterval.comp measurable_fst).prodMk measurable_snd)).div
    (measurable_subtype_coe.comp measurable_fst)
theorem lintegral_enorm_le (β : RelaxedControl U) (H : unitInterval × U → ℝ) (hH : Measurable H) :
    ∫⁻ p, ‖H p‖ₑ ∂(youngMeas β : Measure (unitInterval × U)) ≤
      ∫⁻ t in Set.Ioi 0, ⨆ u, ENNReal.ofReal (Real.exp (-t)) * ‖H (T t, u)‖ₑ := by
  rw [lintegral_youngMeas β _ hH.enorm]
  refine lintegral_mono fun t => ?_
  rw [← ENNReal.mul_iSup]
  gcongr
  haveI := β.2
  calc ∫⁻ u, ‖H (T t, u)‖ₑ ∂(β.1 t) ≤ ∫⁻ _u, (⨆ u', ‖H (T t, u')‖ₑ) ∂(β.1 t) :=
        lintegral_mono fun u => le_iSup (fun u' => ‖H (T t, u')‖ₑ) u
    _ = ⨆ u', ‖H (T t, u')‖ₑ := by simp [lintegral_const]
theorem integrable_wt [TopologicalSpace.MetrizableSpace U] [SecondCountableTopology U]
    [OpensMeasurableSpace U] {w : ℝ × U → ℝ} (hw : IsStrongCaratheodory w) (β : RelaxedControl U) :
    Integrable (wt w) (youngMeas β : Measure (unitInterval × U)) := by
  refine ⟨(measurable_wt hw).aestronglyMeasurable, ?_⟩
  refine lt_of_le_of_lt (lintegral_enorm_le β _ (measurable_wt hw)) ?_
  calc _ = ∫⁻ t in Set.Ioi 0, ⨆ u, ENNReal.ofReal |w (t, u)| := by
        refine setLIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
        exact iSup_congr fun u => by rw [enorm_wt w ht, Real.enorm_eq_ofReal_abs]
    _ < ⊤ := hw.2.2
theorem Phi_eq [TopologicalSpace.MetrizableSpace U] [SecondCountableTopology U]
    [OpensMeasurableSpace U] {w : ℝ × U → ℝ} (hw : IsStrongCaratheodory w) (β : RelaxedControl U) :
    ∫ t in Set.Ioi (0 : ℝ), ∫ u, w (t, u) ∂(β.1 t) =
      ∫ p, wt w p ∂(youngMeas β : Measure (unitInterval × U)) := by
  rw [integral_youngMeas β _ (measurable_wt hw) (integrable_wt hw β)]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
  simp only [wt_T w ht, integral_div]
  have := (Real.exp_pos (-t)).ne'
  field_simp
theorem continuous_Phi {w : ℝ × U → ℝ} (hw : IsStrongCaratheodory w) :
    Continuous fun α : RelaxedControl U => ∫ t in Set.Ioi (0 : ℝ), ∫ u, w (t, u) ∂(α.1 t) :=
  continuous_iInf_dom (i := ⟨w, hw⟩) continuous_induced_dom
noncomputable def wf (f : unitInterval × U →ᵇ ℝ) (p : ℝ × U) : ℝ :=
  Real.exp (-p.1) * f (T p.1, p.2)
theorem lintegral_expNeg : ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-t)) = 1 := by
  have := lintegral_unitInterval (fun _ => (1 : ℝ≥0∞)) measurable_const
  simp only [mul_one, lintegral_const, measure_univ] at this
  exact this.symm
theorem isCar_wf [OpensMeasurableSpace U] (f : unitInterval × U →ᵇ ℝ) : IsStrongCaratheodory (wf f) := by
  refine ⟨fun t => ?_, fun u => ?_, ?_⟩
  · show Continuous fun u => Real.exp (-t) * f (T t, u)
    exact continuous_const.mul (f.continuous.comp (continuous_const.prodMk continuous_id))
  · show Measurable fun t => Real.exp (-t) * f (T t, u)
    exact (Real.continuous_exp.comp continuous_neg).measurable.mul
      ((f.continuous.comp (continuous_T.prodMk continuous_const)).measurable)
  · calc ∫⁻ t in Set.Ioi 0, ⨆ u, ENNReal.ofReal |wf f (t, u)|
        ≤ ∫⁻ t in Set.Ioi 0, ENNReal.ofReal ‖f‖ * ENNReal.ofReal (Real.exp (-t)) := by
          refine lintegral_mono fun t => iSup_le fun u => ?_
          rw [← ENNReal.ofReal_mul (norm_nonneg _)]
          apply ENNReal.ofReal_le_ofReal
          rw [wf, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
          exact mul_le_mul_of_nonneg_right ((Real.norm_eq_abs _).symm ▸ f.norm_coe_le_norm _)
            (Real.exp_pos _).le
      _ = ENNReal.ofReal ‖f‖ := by
          rw [lintegral_const_mul _ (by fun_prop), lintegral_expNeg, mul_one]
      _ < ⊤ := ENNReal.ofReal_lt_top
theorem Phi_wf [OpensMeasurableSpace U] [BorelSpace U] (f : unitInterval × U →ᵇ ℝ) (β : RelaxedControl U) :
    ∫ t in Set.Ioi (0 : ℝ), ∫ u, wf f (t, u) ∂(β.1 t) =
      ∫ p, f p ∂(youngMeas β : Measure (unitInterval × U)) := by
  rw [integral_youngMeas β f f.continuous.measurable (f.integrable _)]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi (fun t _ => ?_)
  simp only [wf, integral_const_mul]
theorem continuous_youngMeas [OpensMeasurableSpace U] [BorelSpace U] :
    Continuous (youngMeas (U := U)) := by
  refine ProbabilityMeasure.continuous_iff_forall_continuous_integral.2 fun f => ?_
  have := continuous_Phi (isCar_wf f)
  convert this using 1
  funext β
  exact (Phi_wf f β).symm
theorem pou {X : Type*} [MetricSpace X] [CompactSpace X] (δ : ℝ) (hδ : 0 < δ) :
    ∃ (N : Finset X) (ψ : X → X → ℝ), (∀ v, Continuous (ψ v)) ∧ (∀ v u, 0 ≤ ψ v u) ∧
      (∀ u, ∑ v ∈ N, ψ v u = 1) ∧ ∀ v u, ψ v u ≠ 0 → dist u v < δ := by
  obtain ⟨t, -, htf, hcov⟩ := finite_cover_balls_of_compact (isCompact_univ (X := X)) hδ
  set N := htf.toFinset
  let φ : X → X → ℝ := fun v u => max 0 (δ - dist u v)
  have hφc : ∀ v, Continuous (φ v) := fun v =>
    continuous_const.max (continuous_const.sub (continuous_id.dist continuous_const))
  have hS : ∀ u, 0 < ∑ v ∈ N, φ v u := by
    intro u
    obtain ⟨v, hv, hd⟩ := Set.mem_iUnion₂.1 (hcov (Set.mem_univ u))
    have hvN : v ∈ N := htf.mem_toFinset.2 hv
    have hpos : 0 < φ v u := lt_max_of_lt_right (by rw [Metric.mem_ball] at hd; linarith)
    exact lt_of_lt_of_le hpos (Finset.single_le_sum (f := fun w => φ w u) (fun w _ => le_max_left _ _) hvN)
  refine ⟨N, fun v u => φ v u / ∑ w ∈ N, φ w u, fun v => ?_, fun v u => ?_, fun u => ?_,
    fun v u h => ?_⟩
  · exact (hφc v).div (continuous_finsetSum _ fun w _ => hφc w) fun u => (hS u).ne'
  · exact div_nonneg (le_max_left _ _) (hS u).le
  · rw [← Finset.sum_div, div_self (hS u).ne']
  · have : φ v u ≠ 0 := fun h0 => h (by show φ v u / _ = 0; rw [h0, zero_div])
    have h2 : 0 < φ v u := lt_of_le_of_ne (le_max_left _ _) (Ne.symm this)
    by_contra hc
    push Not at hc
    have : φ v u = 0 := max_eq_left (by linarith)
    linarith
theorem measurable_iSup_of_continuous [SecondCountableTopology U] {X : Type*} [MeasurableSpace X]
    (h : X → U → ℝ≥0∞) (hc : ∀ x, Continuous (h x)) (hm : ∀ u, Measurable fun x => h x u) :
    Measurable fun x => ⨆ u, h x u := by
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense U
  haveI := hDc.to_subtype
  have e : (fun x => ⨆ u, h x u) = fun x => ⨆ d : D, h x d := by
    funext x
    apply le_antisymm
    · refine iSup_le fun u => ?_
      have hcl : IsClosed {u | h x u ≤ ⨆ d : D, h x d} := isClosed_le (hc x) continuous_const
      have hsub : D ⊆ {u | h x u ≤ ⨆ d : D, h x d} := fun d hd =>
        le_iSup (fun d : D => h x d) ⟨d, hd⟩
      exact (hcl.closure_subset_iff.2 hsub) (hDd.closure_eq ▸ Set.mem_univ u)
    · exact iSup_le fun d => le_iSup (fun u => h x u) d
  rw [e]
  exact Measurable.iSup fun d => hm d
theorem exists_approx [TopologicalSpace.MetrizableSpace U] [CompactSpace U] [BorelSpace U]
    {w : ℝ × U → ℝ} (hw : IsStrongCaratheodory w) (ε : ℝ) (hε : 0 < ε) :
    ∃ g : unitInterval × U →ᵇ ℝ,
      ∫⁻ t in Set.Ioi 0, ⨆ u, ‖w (t, u) - Real.exp (-t) * g (T t, u)‖ₑ ≤ ENNReal.ofReal ε := by
  letI := TopologicalSpace.metrizableSpaceMetric U
  set Wt : ℝ → ℝ≥0∞ := fun t => ⨆ u, ‖w (t, u)‖ₑ with hWt
  have hWt_fin : ∫⁻ t in Set.Ioi 0, Wt t < ⊤ := by
    simpa [Wt, Real.enorm_eq_ofReal_abs] using hw.2.2
  have hwm : Measurable w := measurable_of_car hw
  choose N ψ hψc hψ0 hψ1 hψd using fun n : ℕ => pou (X := U) (1 / ((n : ℝ) + 1)) (by positivity)
  have hψle : ∀ n v u, v ∈ N n → ψ n v u ≤ 1 := fun n v u hv =>
    (hψ1 n u) ▸ Finset.single_le_sum (fun w _ => hψ0 n w u) hv
  set wn : ℕ → ℝ × U → ℝ := fun n p => ∑ v ∈ N n, ψ n v p.2 * w (p.1, v) with hwn
  set Fn : ℕ → ℝ → ℝ≥0∞ := fun n t => ⨆ u, ‖w (t, u) - wn n (t, u)‖ₑ with hFn
  have hwn_cont : ∀ n t, Continuous fun u => wn n (t, u) := fun n t => by
    show Continuous fun u => ∑ v ∈ N n, ψ n v u * w (t, v)
    exact continuous_finsetSum _ fun v _ => (hψc n v).mul continuous_const
  have hwn_meas : ∀ n u, Measurable fun t => wn n (t, u) := fun n u => by
    show Measurable fun t => ∑ v ∈ N n, ψ n v u * w (t, v)
    exact Finset.measurable_sum _ fun v _ => measurable_const.mul (hw.2.1 v)
  have hFn_meas : ∀ n, Measurable (Fn n) := fun n =>
    measurable_iSup_of_continuous _ (fun t => ((hw.1 t).sub (hwn_cont n t)).enorm)
      (fun u => ((hw.2.1 u).sub (hwn_meas n u)).enorm)
  have hwn_le : ∀ n t u, ‖wn n (t, u)‖ₑ ≤ Wt t := by
    intro n t u
    calc ‖wn n (t, u)‖ₑ ≤ ∑ v ∈ N n, ‖ψ n v u * w (t, v)‖ₑ := enorm_sum_le _ _
      _ = ∑ v ∈ N n, ENNReal.ofReal (ψ n v u) * ‖w (t, v)‖ₑ := by
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [enorm_mul, Real.enorm_of_nonneg (hψ0 n v u)]
      _ ≤ ∑ v ∈ N n, ENNReal.ofReal (ψ n v u) * Wt t := by
          gcongr with v
          exact le_iSup (fun u' => ‖w (t, u')‖ₑ) v
      _ = ENNReal.ofReal (∑ v ∈ N n, ψ n v u) * Wt t := by
          rw [← Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg fun v _ => hψ0 n v u]
      _ = Wt t := by rw [hψ1 n u, ENNReal.ofReal_one, one_mul]
  have hFn_bd : ∀ n t, Fn n t ≤ 2 * Wt t := by
    intro n t
    refine iSup_le fun u => ?_
    calc ‖w (t, u) - wn n (t, u)‖ₑ ≤ ‖w (t, u)‖ₑ + ‖wn n (t, u)‖ₑ := enorm_sub_le
      _ ≤ Wt t + Wt t := add_le_add (le_iSup (fun u' => ‖w (t, u')‖ₑ) u) (hwn_le n t u)
      _ = 2 * Wt t := by rw [two_mul]
  have hFn_lim : ∀ t, Tendsto (fun n => Fn n t) atTop (𝓝 0) := by
    intro t
    rw [ENNReal.tendsto_nhds_zero]
    intro e he
    by_cases het : e = ⊤
    · exact Eventually.of_forall fun n => het ▸ le_top
    set δ := e.toReal with hδ
    have hδpos : 0 < δ := ENNReal.toReal_pos he.ne' het
    obtain ⟨η, hη, hηw⟩ := Metric.uniformContinuous_iff.1
      (CompactSpace.uniformContinuous_of_continuous (hw.1 t)) δ hδpos
    obtain ⟨N0, hN0⟩ := exists_nat_one_div_lt hη
    filter_upwards [eventually_ge_atTop N0] with n hn
    refine iSup_le fun u => ?_
    have hdiff : w (t, u) - wn n (t, u) = ∑ v ∈ N n, ψ n v u * (w (t, u) - w (t, v)) := by
      simp only [hwn, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hψ1 n u, one_mul]
    have habs : |w (t, u) - wn n (t, u)| ≤ δ := by
      rw [hdiff]
      calc |∑ v ∈ N n, ψ n v u * (w (t, u) - w (t, v))|
          ≤ ∑ v ∈ N n, |ψ n v u * (w (t, u) - w (t, v))| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ v ∈ N n, ψ n v u * δ := by
            refine Finset.sum_le_sum fun v _ => ?_
            rw [abs_mul, abs_of_nonneg (hψ0 n v u)]
            by_cases h0 : ψ n v u = 0
            · rw [h0]; simp
            · refine mul_le_mul_of_nonneg_left ?_ (hψ0 n v u)
              have hd : dist u v < η := by
                have h1 := hψd n v u h0
                have h2 : 1 / ((n : ℝ) + 1) ≤ 1 / ((N0 : ℝ) + 1) := by
                  gcongr
                linarith
              exact (hηw hd).le
        _ = δ := by rw [← Finset.sum_mul, hψ1 n u, one_mul]
    rw [Real.enorm_eq_ofReal_abs]
    calc ENNReal.ofReal |w (t, u) - wn n (t, u)| ≤ ENNReal.ofReal δ := ENNReal.ofReal_le_ofReal habs
      _ = e := ENNReal.ofReal_toReal het
  have hlim := tendsto_lintegral_of_dominated_convergence (μ := volume.restrict (Set.Ioi (0 : ℝ)))
    (fun t => 2 * Wt t) hFn_meas (fun n => ae_of_all _ (hFn_bd n))
    (by rw [lintegral_const_mul' _ _ (by simp)]; exact ENNReal.mul_ne_top (by simp) hWt_fin.ne)
    (ae_of_all _ hFn_lim)
  simp only [lintegral_zero] at hlim
  have hε2 : (0 : ℝ≥0∞) < ENNReal.ofReal (ε / 2) := ENNReal.ofReal_pos.2 (by linarith)
  obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds hε2)).exists
  set η : ℝ := ε / (2 * ((N n).card + 1)) with hηdef
  have hηpos : 0 < η := by positivity
  have hcoef : ∀ v : U, ∃ c : unitInterval →ᵇ ℝ,
      ∫⁻ s, ‖wt w (s, v) - c s‖ₑ ≤ ENNReal.ofReal η := by
    intro v
    have hmv : Measurable fun s : unitInterval => wt w (s, v) :=
      (measurable_wt hw).comp (measurable_id.prodMk measurable_const)
    have hint : Integrable (fun s : unitInterval => wt w (s, v)) volume := by
      refine ⟨hmv.aestronglyMeasurable, ?_⟩
      show ∫⁻ s, ‖wt w (s, v)‖ₑ < ⊤
      rw [lintegral_unitInterval _ hmv.enorm]
      calc ∫⁻ t in Set.Ioi 0, ENNReal.ofReal (Real.exp (-t)) * ‖wt w (T t, v)‖ₑ
          = ∫⁻ t in Set.Ioi 0, ‖w (t, v)‖ₑ :=
            setLIntegral_congr_fun measurableSet_Ioi fun t ht => enorm_wt w ht v
        _ ≤ ∫⁻ t in Set.Ioi 0, Wt t := lintegral_mono fun t => le_iSup (fun u => ‖w (t, u)‖ₑ) v
        _ < ⊤ := hWt_fin
    obtain ⟨c, hc, -⟩ := hint.exists_boundedContinuous_lintegral_sub_le
      (ENNReal.ofReal_pos.2 hηpos).ne'
    exact ⟨c, hc⟩
  choose c hc using hcoef
  let g0 : C(unitInterval × U, ℝ) :=
    ⟨fun p => ∑ v ∈ N n, c v p.1 * ψ n v p.2,
      continuous_finsetSum _ fun v _ =>
        ((c v).continuous.comp continuous_fst).mul ((hψc n v).comp continuous_snd)⟩
  refine ⟨BoundedContinuousFunction.mkOfCompact g0, ?_⟩
  set e : U → ℝ → ℝ≥0∞ := fun v t => ‖w (t, v) - Real.exp (-t) * c v (T t)‖ₑ with he
  have he_meas : ∀ v, Measurable (e v) := fun v =>
    ((hw.2.1 v).sub ((Real.continuous_exp.comp continuous_neg).measurable.mul
      ((c v).continuous.comp continuous_T).measurable)).enorm
  have hpt : ∀ t, ⨆ u, ‖w (t, u) - Real.exp (-t) * BoundedContinuousFunction.mkOfCompact g0 (T t, u)‖ₑ
      ≤ Fn n t + ∑ v ∈ N n, e v t := by
    intro t
    refine iSup_le fun u => ?_
    have hsplit : w (t, u) - Real.exp (-t) * BoundedContinuousFunction.mkOfCompact g0 (T t, u) =
        (w (t, u) - wn n (t, u)) +
          ∑ v ∈ N n, ψ n v u * (w (t, v) - Real.exp (-t) * c v (T t)) := by
      simp only [BoundedContinuousFunction.mkOfCompact_apply, g0, ContinuousMap.coe_mk, hwn,
        Finset.mul_sum, mul_sub, Finset.sum_sub_distrib]
      have : ∀ v ∈ N n, Real.exp (-t) * (c v (T t) * ψ n v u) =
          ψ n v u * (Real.exp (-t) * c v (T t)) := fun v _ => by ring
      rw [Finset.sum_congr rfl this]
      ring
    rw [hsplit]
    refine (enorm_add_le _ _).trans (add_le_add (le_iSup (fun u' => ‖w (t, u') - wn n (t, u')‖ₑ) u) ?_)
    refine (enorm_sum_le _ _).trans (Finset.sum_le_sum fun v hv => ?_)
    rw [enorm_mul, Real.enorm_of_nonneg (hψ0 n v u)]
    calc ENNReal.ofReal (ψ n v u) * e v t ≤ 1 * e v t := by
          gcongr; exact ENNReal.ofReal_le_one.2 (hψle n v u hv)
      _ = e v t := one_mul _
  have he_int : ∀ v, ∫⁻ t in Set.Ioi 0, e v t ≤ ENNReal.ofReal η := by
    intro v
    have hmc : Measurable fun s : unitInterval => ‖wt w (s, v) - c v s‖ₑ :=
      (((measurable_wt hw).comp (measurable_id.prodMk measurable_const)).sub
        (c v).continuous.measurable).enorm
    calc ∫⁻ t in Set.Ioi 0, e v t
        = ∫⁻ t in Set.Ioi 0, ENNReal.ofReal (Real.exp (-t)) * ‖wt w (T t, v) - c v (T t)‖ₑ := by
          refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
          exact (enorm_wt_sub w (fun p => c v p.1) ht v).symm
      _ = ∫⁻ s, ‖wt w (s, v) - c v s‖ₑ := (lintegral_unitInterval _ hmc).symm
      _ ≤ ENNReal.ofReal η := hc v
  calc ∫⁻ t in Set.Ioi 0, ⨆ u, ‖w (t, u) - Real.exp (-t) * BoundedContinuousFunction.mkOfCompact g0 (T t, u)‖ₑ
      ≤ ∫⁻ t in Set.Ioi 0, (Fn n t + ∑ v ∈ N n, e v t) := lintegral_mono hpt
    _ = (∫⁻ t in Set.Ioi 0, Fn n t) + ∑ v ∈ N n, ∫⁻ t in Set.Ioi 0, e v t := by
        rw [lintegral_add_left (hFn_meas n), lintegral_finsetSum _ fun v _ => he_meas v]
    _ ≤ ENNReal.ofReal (ε / 2) + ∑ v ∈ N n, ENNReal.ofReal η :=
        add_le_add hn.le (Finset.sum_le_sum fun v _ => he_int v)
    _ ≤ ENNReal.ofReal ε := by
        rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by linarith) (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        have hk : ((N n).card : ℝ) * η ≤ ε / 2 := by
          rw [hηdef]
          have hpos : (0 : ℝ) < 2 * ((N n).card + 1) := by positivity
          rw [mul_div_assoc', div_le_div_iff₀ hpos (by norm_num)]
          nlinarith
        linarith
theorem continuousOn_F [TopologicalSpace.MetrizableSpace U] [CompactSpace U] [BorelSpace U]
    {w : ℝ × U → ℝ} (hw : IsStrongCaratheodory w) :
    ContinuousOn (fun P : ProbabilityMeasure (unitInterval × U) =>
      ∫ p, wt w p ∂(P : Measure (unitInterval × U))) (Set.range youngMeas) := by
  choose g hg using fun n : ℕ => exists_approx hw (1 / ((n : ℝ) + 1)) (by positivity)
  refine TendstoUniformlyOn.continuousOn
    (F := fun n (P : ProbabilityMeasure (unitInterval × U)) => ∫ p, g n p ∂(P : Measure _))
    (p := atTop) ?_ (Eventually.of_forall fun n =>
      (ProbabilityMeasure.continuous_integral_boundedContinuousFunction (g n)).continuousOn).frequently
  rw [Metric.tendstoUniformlyOn_iff]
  intro δ hδ
  obtain ⟨N0, hN0⟩ := exists_nat_one_div_lt hδ
  filter_upwards [eventually_ge_atTop N0] with n hn
  rintro _ ⟨β, rfl⟩
  have hmeas : Measurable fun p => wt w p - g n p :=
    (measurable_wt hw).sub (g n).continuous.measurable
  have h1 : ‖∫ p, wt w p ∂(youngMeas β : Measure (unitInterval × U)) -
      ∫ p, g n p ∂(youngMeas β : Measure (unitInterval × U))‖ₑ ≤
        ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
    rw [← integral_sub (integrable_wt hw β) ((g n).integrable _)]
    refine (enorm_integral_le_lintegral_enorm _).trans ((lintegral_enorm_le β _ hmeas).trans ?_)
    refine le_trans (le_of_eq ?_) (hg n)
    refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => iSup_congr fun u => ?_
    exact enorm_wt_sub w (fun p => g n p) ht u
  rw [dist_eq_norm, ← toReal_enorm]
  calc _ ≤ 1 / ((n : ℝ) + 1) := ENNReal.toReal_le_of_le_ofReal (by positivity) h1
    _ ≤ 1 / ((N0 : ℝ) + 1) := by gcongr
    _ < δ := hN0
theorem standardBorel_U [CompactSpace U] [TopologicalSpace.MetrizableSpace U] [BorelSpace U] :
    StandardBorelSpace U := by
  letI := TopologicalSpace.metrizableSpaceMetric U
  haveI : CompleteSpace U := complete_of_compact
  haveI : PolishSpace U := inferInstance
  infer_instance
end Yg
variable [TopologicalSpace U] [CompactSpace U] [TopologicalSpace.MetrizableSpace U]
  [BorelSpace U]
theorem youngMeas_isInducing : Topology.IsInducing (youngMeas (U := U)) := by
  rw [Topology.isInducing_iff]
  apply le_antisymm
  · exact continuous_iff_le_induced.1 Yg.continuous_youngMeas
  · show TopologicalSpace.induced youngMeas _ ≤
      ⨅ w : {w : ℝ × U → ℝ // IsStrongCaratheodory w}, _
    refine le_iInf fun w => ?_
    rw [← continuous_iff_le_induced]
    have key : Continuous[TopologicalSpace.induced (youngMeas (U := U)) inferInstance, inferInstance]
        (fun α : RelaxedControl U => ∫ t in Set.Ioi (0 : ℝ), ∫ u, w.1 (t, u) ∂(α.1 t)) := by
      letI : TopologicalSpace (RelaxedControl U) :=
        TopologicalSpace.induced (youngMeas (U := U)) inferInstance
      have hc : Continuous (youngMeas (U := U)) := continuous_induced_dom
      have := (Yg.continuousOn_F w.2).comp_continuous hc (fun x => ⟨x, rfl⟩)
      convert this using 1
      funext α
      exact Yg.Phi_eq w.2 α
    exact key
theorem range_youngMeas :
    Set.range (youngMeas (U := U)) =
      {P | P.toMeasure.map Prod.fst = (volume : Measure unitInterval)} := by
  ext P
  constructor
  · rintro ⟨β, rfl⟩
    exact Measure.fst_compProd _ _
  · intro hP
    rcases isEmpty_or_nonempty U with hU | hU
    · exfalso
      have h1 := measure_univ (μ := (P : Measure (unitInterval × U)))
      rw [Set.univ_eq_empty_iff.2 inferInstance, measure_empty] at h1
      exact zero_ne_one h1
    · haveI := Yg.standardBorel_U (U := U)
      set ρ : Measure (unitInterval × U) := (P : Measure (unitInterval × U)) with hρ
      have hfst : ρ.fst = volume := hP
      set β : RelaxedControl U := ⟨ρ.condKernel.comap Yg.T Yg.measurable_T, inferInstance⟩ with hβ
      haveI : IsMarkovKernel (youngKernel β) := inferInstance
      refine ⟨β, ?_⟩
      apply Subtype.ext
      show (volume : Measure unitInterval) ⊗ₘ youngKernel β = ρ
      have hpos : ∀ᵐ s : unitInterval ∂(volume : Measure unitInterval), 0 < (s : ℝ) := by
        have h0 : (volume : Measure unitInterval) ({0} : Set unitInterval) = 0 := measure_singleton _
        rw [ae_iff]
        refine measure_mono_null (fun s hs => ?_) h0
        simp only [Set.mem_ofPred_eq, not_lt] at hs
        exact Subtype.ext (le_antisymm hs s.2.1)
      have hae : youngKernel β =ᵐ[volume] ρ.condKernel := by
        filter_upwards [hpos] with s hs
        simp only [youngKernel, hβ, Kernel.comap_apply, Yg.T_negLog s hs]
      rw [Measure.compProd_congr hae, ← hfst]
      exact Measure.disintegrate ρ ρ.condKernel
theorem Yg.isClosed_range_youngMeas : IsClosed (Set.range (youngMeas (U := U))) := by
  let P0 : ProbabilityMeasure unitInterval := ⟨volume, inferInstance⟩
  have e : Set.range (youngMeas (U := U)) =
      (fun P : ProbabilityMeasure (unitInterval × U) =>
        P.map continuous_fst.measurable.aemeasurable) ⁻¹' {P0} := by
    rw [range_youngMeas]
    ext P
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff]
    rw [← ProbabilityMeasure.toMeasure_injective.eq_iff, ProbabilityMeasure.toMeasure_map]
    rfl
  rw [e]
  exact isClosed_singleton.preimage (ProbabilityMeasure.continuous_map continuous_fst)
instance instCompactSpaceRelaxedControl : CompactSpace (RelaxedControl U) := by
  refine ⟨?_⟩
  rw [youngMeas_isInducing.isCompact_iff, Set.image_univ]
  exact Yg.isClosed_range_youngMeas.isCompact
instance instPseudoMetrizableRelaxedControl :
    TopologicalSpace.PseudoMetrizableSpace (RelaxedControl U) :=
  youngMeas_isInducing.pseudoMetrizableSpace
instance instSecondCountableRelaxedControl :
    SecondCountableTopology (RelaxedControl U) :=
  youngMeas_isInducing.secondCountableTopology
end BauerleRiederMDP.PDMDP.PD

open MeasureTheory ProbabilityTheory Filter Topology
open MDPFinance.PDMDP (erealIntegral IBbPlus)
open scoped ENNReal
namespace BauerleRiederMDP.PDMDP.PD.Oc
theorem erealIntegral_def {X : Type*} [MeasurableSpace X] (μ : Measure X) (v : X → EReal) :
    erealIntegral μ v = (↑(∫⁻ x, (v x ⊔ 0).toENNReal ∂μ) : EReal) -
      (↑(∫⁻ x, ((-v x) ⊔ 0).toENNReal ∂μ) : EReal) := rfl
theorem pos_coe_real (a : ℝ) : ((a : EReal) ⊔ 0).toENNReal = ENNReal.ofReal a := by
  rcases le_total a 0 with h | h
  · rw [max_eq_right (by exact_mod_cast h)]; simp [ENNReal.ofReal_of_nonpos h]
  · rw [max_eq_left (by exact_mod_cast h)]; rfl
theorem neg_coe_real (a : ℝ) : ((-(a : EReal)) ⊔ 0).toENNReal = ENNReal.ofReal (-a) := by
  rw [← EReal.coe_neg]; exact pos_coe_real _
theorem ereal_sub_eq_of_add_eq {a b c d : ℝ≥0∞} (h : a + b = c + d) (hc : c ≠ ⊤) (hac : a ≤ c) :
    (a : EReal) - d = c - b := by
  have ha : a ≠ ⊤ := ne_top_of_le_ne_top hc hac
  by_cases hb : b = ⊤
  · have hd : d = ⊤ := by
      subst hb
      rw [add_top] at h
      exact (ENNReal.add_eq_top.1 h.symm).resolve_left hc
    subst hb hd
    simp [EReal.coe_ennreal_top, EReal.sub_top]
  · have hd : d ≠ ⊤ := by
      intro hd; subst hd; rw [add_top] at h
      exact (ENNReal.add_eq_top.1 h).elim ha hb
    lift a to NNReal using ha
    lift b to NNReal using hb
    lift c to NNReal using hc
    lift d to NNReal using hd
    have h' : (a : ℝ) + b = c + d := by exact_mod_cast h
    simp only [EReal.coe_nnreal_eq_coe_real, ← EReal.coe_sub]
    rw [EReal.coe_eq_coe_iff]
    linarith
theorem erealIntegral_sub {X : Type*} [MeasurableSpace X] (μ : Measure X) (P N : X → ℝ≥0∞)
    (hP : Measurable P) (hN : Measurable N) (hPfin : ∫⁻ x, P x ∂μ ≠ ⊤) :
    erealIntegral μ (fun x => (P x : EReal) - (N x : EReal)) =
      (↑(∫⁻ x, P x ∂μ) : EReal) - (↑(∫⁻ x, N x ∂μ) : EReal) := by
  rw [erealIntegral_def]
  have hfin : ∀ᵐ x ∂μ, P x < ⊤ := ae_lt_top hP hPfin
  have hpt : ∀ x, P x < ⊤ →
      (((P x : EReal) - N x) ⊔ 0).toENNReal + N x =
        P x + ((-((P x : EReal) - N x)) ⊔ 0).toENNReal := by
    intro x hx
    by_cases hN : N x = ⊤
    · rw [hN]; simp [EReal.coe_ennreal_top, EReal.sub_top]
    · lift P x to NNReal using hx.ne with p
      lift N x to NNReal using hN with n
      simp only [EReal.coe_nnreal_eq_coe_real, ← EReal.coe_sub, ← EReal.coe_neg, pos_coe_real]
      rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal]
      have hp : (0 : ℝ) ≤ p := p.2
      have hn : (0 : ℝ) ≤ n := n.2
      rcases le_total (p : ℝ) n with h | h
      · rw [ENNReal.ofReal_of_nonpos (by linarith : (p : ℝ) - n ≤ 0), zero_add,
          ← ENNReal.ofReal_add hp (by linarith : 0 ≤ -((p : ℝ) - n))]
        congr 1; ring
      · rw [ENNReal.ofReal_of_nonpos (by linarith : -((p : ℝ) - n) ≤ 0), add_zero,
          ← ENNReal.ofReal_add (by linarith : (0 : ℝ) ≤ p - n) hn]
        congr 1; ring
  have hint : ∫⁻ x, (((P x : EReal) - N x) ⊔ 0).toENNReal ∂μ + ∫⁻ x, N x ∂μ =
      ∫⁻ x, P x ∂μ + ∫⁻ x, ((-((P x : EReal) - N x)) ⊔ 0).toENNReal ∂μ := by
    rw [← lintegral_add_right _ hN, ← lintegral_add_left hP]
    exact lintegral_congr_ae (hfin.mono fun x hx => hpt x hx)
  refine ereal_sub_eq_of_add_eq hint hPfin (lintegral_mono fun x => ?_)
  calc (((P x : EReal) - N x) ⊔ 0).toENNReal ≤ ((P x : EReal)).toENNReal := by
        apply EReal.toENNReal_le_toENNReal
        refine max_le ?_ (by positivity)
        have : (0 : EReal) ≤ N x := by positivity
        calc (P x : EReal) - N x ≤ (P x : EReal) - 0 := EReal.sub_le_sub le_rfl this
          _ = P x := by simp
    _ = P x := EReal.toENNReal_coe
theorem ereal_sub_add_sub {a b c d : ℝ≥0∞} (ha : a ≠ ⊤) (hc : c ≠ ⊤) :
    ((a : EReal) - b) + ((c : EReal) - d) = ((a + c : ℝ≥0∞) : EReal) - ((b + d : ℝ≥0∞) : EReal) := by
  by_cases hb : b = ⊤
  · subst hb
    lift a to NNReal using ha
    simp [EReal.coe_ennreal_top, EReal.sub_top, EReal.coe_nnreal_eq_coe_real]
  by_cases hd : d = ⊤
  · subst hd
    lift a to NNReal using ha
    lift c to NNReal using hc
    lift b to NNReal using hb
    simp [EReal.coe_ennreal_top, EReal.sub_top, EReal.coe_nnreal_eq_coe_real, ← EReal.coe_sub]
  lift a to NNReal using ha
  lift b to NNReal using hb
  lift c to NNReal using hc
  lift d to NNReal using hd
  simp only [← ENNReal.coe_add, EReal.coe_nnreal_eq_coe_real, ← EReal.coe_sub, ← EReal.coe_add,
    NNReal.coe_add, EReal.coe_eq_coe_iff]
  ring
theorem ereal_mul_sub {l : ℝ} (hl : 0 < l) {a b : ℝ≥0∞} (ha : a ≠ ⊤) :
    (l : EReal) * ((a : EReal) - b) =
      ((ENNReal.ofReal l * a : ℝ≥0∞) : EReal) - ((ENNReal.ofReal l * b : ℝ≥0∞) : EReal) := by
  lift a to NNReal using ha
  by_cases hb : b = ⊤
  · subst hb
    rw [ENNReal.mul_top (by simpa using hl)]
    simp [EReal.coe_ennreal_top, EReal.sub_top, EReal.coe_nnreal_eq_coe_real, ← EReal.coe_sub,
      EReal.coe_mul_bot_of_pos hl]
  lift b to NNReal using hb
  rw [← ENNReal.ofReal_coe_nnreal (p := a), ← ENNReal.ofReal_coe_nnreal (p := b),
    ← ENNReal.ofReal_mul hl.le, ← ENNReal.ofReal_mul hl.le]
  rw [EReal.coe_ennreal_ofReal, EReal.coe_ennreal_ofReal, EReal.coe_ennreal_ofReal,
    EReal.coe_ennreal_ofReal]
  have h1 : (0 : ℝ) ≤ a := a.2
  have h2 : (0 : ℝ) ≤ b := b.2
  rw [max_eq_left h1, max_eq_left h2, max_eq_left (by positivity), max_eq_left (by positivity),
    ← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_mul, EReal.coe_eq_coe_iff]
  ring
theorem erealIntegral_le_pos {X : Type*} [MeasurableSpace X] (μ : Measure X) (v : X → EReal) :
    erealIntegral μ v ≤ (↑(∫⁻ x, (v x ⊔ 0).toENNReal ∂μ) : EReal) := by
  rw [erealIntegral_def]
  have : (0 : EReal) ≤ (↑(∫⁻ x, ((-v x) ⊔ 0).toENNReal ∂μ) : EReal) := by positivity
  calc _ ≤ (↑(∫⁻ x, (v x ⊔ 0).toENNReal ∂μ) : EReal) - 0 := EReal.sub_le_sub le_rfl this
    _ = _ := by simp
theorem coe_real_eq_sub (a : ℝ) :
    (a : EReal) = ((ENNReal.ofReal a : ℝ≥0∞) : EReal) - ((ENNReal.ofReal (-a) : ℝ≥0∞) : EReal) := by
  rw [EReal.coe_ennreal_ofReal, EReal.coe_ennreal_ofReal, ← EReal.coe_sub, EReal.coe_eq_coe_iff]
  rcases le_total a 0 with h | h
  · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  · rw [max_eq_left h, max_eq_right (by linarith)]; ring
theorem pos_le_ofReal {a : EReal} {r : ℝ} (h : a ≤ (r : EReal)) :
    (a ⊔ 0).toENNReal ≤ ENNReal.ofReal r := by
  rw [← pos_coe_real]
  exact EReal.toENNReal_le_toENNReal (max_le_max h le_rfl)
theorem measurable_pos {X : Type*} [MeasurableSpace X] {v : X → EReal} (hv : Measurable v) :
    Measurable fun x => (v x ⊔ 0).toENNReal :=
  (hv.max measurable_const).ereal_toENNReal
theorem measurable_neg' {X : Type*} [MeasurableSpace X] {v : X → EReal} (hv : Measurable v) :
    Measurable fun x => ((-v x) ⊔ 0).toENNReal :=
  (hv.neg.max measurable_const).ereal_toENNReal
end BauerleRiederMDP.PDMDP.PD.Oc
namespace BauerleRiederMDP.PDMDP.PD
variable {E U : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace U]
noncomputable def Gv (M : JumpModel E U) (v : E → EReal) (p : E × U) : EReal :=
  ((M.r p : ℝ) : EReal) + (M.lam : EReal) * erealIntegral (M.Q p) v
theorem jumpObjective_eq_Gv (M : JumpModel E U) (x : E) (u : U) :
    M.jumpObjective x u = Gv M M.JinfRelaxed (x, u) := rfl
noncomputable def timeMeas (M : JumpModel E U) : Measure ℝ :=
  (volume.restrict (Set.Ioi (0 : ℝ))).withDensity fun t =>
    ENNReal.ofReal (Real.exp (-(M.β + M.lam) * t))
namespace Oc
instance isFiniteMeasure_timeMeas (M : JumpModel E U) : IsFiniteMeasure (timeMeas M) := by
  unfold timeMeas
  exact isFiniteMeasure_withDensity_ofReal
    (exp_neg_integrableOn_Ioi 0 (add_pos_of_nonneg_of_pos M.β_nonneg M.lam_pos)).hasFiniteIntegral
theorem occupation_eq (M : JumpModel E U) (x : E) (α : RelaxedControl U) :
    M.occupation x α = (timeMeas M ⊗ₘ α.1).map fun p => (M.flow α x p.1, p.2) := rfl
theorem measurable_flowPair (M : JumpModel E U) (x : E) (α : RelaxedControl U) :
    Measurable fun p : ℝ × U => (M.flow α x p.1, p.2) :=
  ((M.flow_continuous α x).measurable.comp measurable_fst).prodMk measurable_snd
theorem lintegral_occupation (M : JumpModel E U) (x : E) (α : RelaxedControl U)
    {f : E × U → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p, f p ∂(M.occupation x α) =
      ∫⁻ t, ∫⁻ u, f (M.flow α x t, u) ∂(α.1 t) ∂(timeMeas M) := by
  haveI := α.2
  rw [occupation_eq, lintegral_map hf (measurable_flowPair M x α),
    Measure.lintegral_compProd (f := fun p : ℝ × U => f (M.flow α x p.1, p.2))
      (hf.comp (measurable_flowPair M x α))]
theorem lintegral_timeMeas (M : JumpModel E U) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ t, f t ∂(timeMeas M) =
      ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(M.β + M.lam) * t)) * f t := by
  unfold timeMeas
  rw [lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hf]
  rfl
theorem lintegral_b_flow_le (M : JumpModel E U) (b : E → ℝ) (hb : M.IsUpperBounding b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x (α : RelaxedControl U),
      ∫⁻ t, ENNReal.ofReal (b (M.flow α x t)) ∂(timeMeas M) ≤ ENNReal.ofReal (C * b x) := by
  obtain ⟨hbm, hb0, cr, cQ, cφ, hcr, hcQ, hcφ, hr, hQ, hφ⟩ := hb
  refine ⟨cφ / M.lam, div_nonneg hcφ M.lam_pos.le, fun x α => ?_⟩
  have hm : Measurable fun t => ENNReal.ofReal (b (M.flow α x t)) :=
    (hbm.comp (M.flow_continuous α x).measurable).ennreal_ofReal
  rw [lintegral_timeMeas M hm]
  have h := hφ x α
  have e : (fun t => ENNReal.ofReal (Real.exp (-(M.lam + M.β) * t) * b (M.flow α x t))) =
      fun t => ENNReal.ofReal (Real.exp (-(M.β + M.lam) * t)) * ENNReal.ofReal (b (M.flow α x t)) := by
    funext t
    rw [ENNReal.ofReal_mul (Real.exp_pos _).le, add_comm M.lam M.β]
  rw [e] at h
  have hl : ENNReal.ofReal M.lam ≠ 0 := by simpa using M.lam_pos
  rw [div_mul_eq_mul_div, ENNReal.ofReal_div_of_pos M.lam_pos, ENNReal.le_div_iff_mul_le
    (Or.inl hl) (Or.inl ENNReal.ofReal_ne_top), mul_comm]
  exact h
theorem lintegral_b_occ_le (M : JumpModel E U) (b : E → ℝ) (hb : M.IsUpperBounding b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x (α : RelaxedControl U),
      ∫⁻ p, ENNReal.ofReal (b p.1) ∂(M.occupation x α) ≤ ENNReal.ofReal (C * b x) := by
  obtain ⟨C, hC, h⟩ := lintegral_b_flow_le M b hb
  refine ⟨C, hC, fun x α => ?_⟩
  haveI := α.2
  rw [lintegral_occupation M x α (f := fun p => ENNReal.ofReal (b p.1))
    (hb.1.comp measurable_fst).ennreal_ofReal]
  simpa using h x α
theorem lintegral_b_bind_le (M : JumpModel E U) (b : E → ℝ) (hb : M.IsUpperBounding b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x (α : RelaxedControl U),
      ∫⁻ z, ENNReal.ofReal (b z) ∂((M.occupation x α).bind M.Q) ≤ ENNReal.ofReal (C * b x) := by
  obtain ⟨C, hC, h⟩ := lintegral_b_occ_le M b hb
  obtain ⟨hbm, hb0, cr, cQ, cφ, hcr, hcQ, hcφ, hr, hQ, hφ⟩ := hb
  refine ⟨cQ * C, mul_nonneg hcQ hC, fun x α => ?_⟩
  rw [Measure.lintegral_bind M.Q.measurable.aemeasurable hbm.ennreal_ofReal.aemeasurable]
  calc ∫⁻ p, ∫⁻ z, ENNReal.ofReal (b z) ∂(M.Q p) ∂(M.occupation x α)
      ≤ ∫⁻ p, ENNReal.ofReal cQ * ENNReal.ofReal (b p.1) ∂(M.occupation x α) := by
        refine lintegral_mono fun p => ?_
        rw [← ENNReal.ofReal_mul hcQ]
        exact hQ p.1 p.2
    _ = ENNReal.ofReal cQ * ∫⁻ p, ENNReal.ofReal (b p.1) ∂(M.occupation x α) :=
        lintegral_const_mul _ (hbm.comp measurable_fst).ennreal_ofReal
    _ ≤ ENNReal.ofReal cQ * ENNReal.ofReal (C * b x) := by gcongr; exact h x α
    _ = ENNReal.ofReal (cQ * C * b x) := by rw [← ENNReal.ofReal_mul hcQ, mul_assoc]
end Oc
theorem stageBounds_relaxed (M : JumpModel E U) (b : E → ℝ) (hb : M.IsUpperBounding b)
    (hα : M.relaxedStage.alphaB b < 1) : ∃ cr α : ℝ, StageBounds M.relaxedStage b cr α := by
  obtain ⟨C, hC, hocc⟩ := Oc.lintegral_b_occ_le M b hb
  obtain ⟨hbm, hb0, cr, cQ, cφ, hcr, hcQ, hcφ, hr, hQ, hφ⟩ := hb
  set A := M.relaxedStage.alphaB b with hAdef
  have hAtop : A ≠ ⊤ := ne_top_of_lt (hα.trans ENNReal.one_lt_top)
  refine ⟨cr * C, A.toReal, ⟨hbm, hb0, mul_nonneg hcr hC, ENNReal.toReal_nonneg, ?_, ?_, ?_, ?_⟩⟩
  · have := ENNReal.toReal_strict_mono ENNReal.one_ne_top hα
    simpa using this
  · intro x a
    refine (Oc.erealIntegral_le_pos _ _).trans ?_
    have h1 : ∫⁻ p, (((M.r p : ℝ) : EReal) ⊔ 0).toENNReal ∂(M.occupation x a) ≤
        ENNReal.ofReal (cr * C * b x) := by
      simp only [Oc.pos_coe_real]
      calc ∫⁻ p, ENNReal.ofReal (M.r p) ∂(M.occupation x a)
          ≤ ∫⁻ p, ENNReal.ofReal cr * ENNReal.ofReal (b p.1) ∂(M.occupation x a) :=
            lintegral_mono fun p => by
              rw [← ENNReal.ofReal_mul hcr]
              exact ENNReal.ofReal_le_ofReal ((le_max_left _ _).trans (hr p.1 p.2))
        _ = ENNReal.ofReal cr * ∫⁻ p, ENNReal.ofReal (b p.1) ∂(M.occupation x a) :=
            lintegral_const_mul _ (hbm.comp measurable_fst).ennreal_ofReal
        _ ≤ ENNReal.ofReal cr * ENNReal.ofReal (C * b x) := by gcongr; exact hocc x a
        _ = _ := by rw [← ENNReal.ofReal_mul hcr, mul_assoc]
    calc _ ≤ ((ENNReal.ofReal (cr * C * b x) : ℝ≥0∞) : EReal) :=
          EReal.coe_ennreal_le_coe_ennreal_iff.2 h1
      _ = _ := by
          rw [EReal.coe_ennreal_ofReal, max_eq_left (by have := hb0 x; positivity)]
  · intro x a
    have hq : (∫⁻ z, ENNReal.ofReal (b z) ∂(M.relaxedStage.kern x a)) / ENNReal.ofReal (b x) ≤ A :=
      le_iSup₂ (f := fun x a => (∫⁻ z, ENNReal.ofReal (b z) ∂(M.relaxedStage.kern x a)) /
        ENNReal.ofReal (b x)) x a
    rw [ENNReal.div_le_iff_le_mul (Or.inr hAtop) (Or.inl ENNReal.ofReal_ne_top)] at hq
    refine hq.trans (le_of_eq ?_)
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hAtop]
  · intro x a
    haveI := a.2
    have hfin : IsFiniteMeasure (M.occupation x a) := by
      rw [Oc.occupation_eq]; infer_instance
    refine ⟨?_⟩
    show (ENNReal.ofReal M.lam • (M.occupation x a).bind M.Q) Set.univ < ⊤
    rw [Measure.smul_apply, Measure.bind_apply MeasurableSet.univ M.Q.measurable.aemeasurable]
    simp only [measure_univ, lintegral_const, one_mul, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
theorem Gv_le (M : JumpModel E U) (b : E → ℝ) (hb : M.IsUpperBounding b) (v : E → EReal)
    (cv : ℝ) (hcv : 0 ≤ cv) (hvle : ∀ x, v x ≤ ((cv * b x : ℝ) : EReal)) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ p, Gv M v p ≤ ((c * b p.1 : ℝ) : EReal) := by
  obtain ⟨hbm, hb0, cr, cQ, cφ, hcr, hcQ, hcφ, hr, hQ, hφ⟩ := hb
  refine ⟨cr + M.lam * (cv * cQ), by have := M.lam_pos; positivity, fun p => ?_⟩
  have h1 : ((M.r p : ℝ) : EReal) ≤ ((cr * b p.1 : ℝ) : EReal) :=
    EReal.coe_le_coe_iff.2 ((le_max_left _ _).trans (hr p.1 p.2))
  have h2 : erealIntegral (M.Q p) v ≤ ((cv * cQ * b p.1 : ℝ) : EReal) := by
    refine (Oc.erealIntegral_le_pos _ _).trans ?_
    have : ∫⁻ z, (v z ⊔ 0).toENNReal ∂(M.Q p) ≤ ENNReal.ofReal (cv * cQ * b p.1) := by
      calc _ ≤ ∫⁻ z, ENNReal.ofReal cv * ENNReal.ofReal (b z) ∂(M.Q p) :=
            lintegral_mono fun z => by
              rw [← ENNReal.ofReal_mul hcv]; exact Oc.pos_le_ofReal (hvle z)
        _ = ENNReal.ofReal cv * ∫⁻ z, ENNReal.ofReal (b z) ∂(M.Q p) :=
            lintegral_const_mul _ hbm.ennreal_ofReal
        _ ≤ ENNReal.ofReal cv * ENNReal.ofReal (cQ * b p.1) := by gcongr; exact hQ p.1 p.2
        _ = _ := by rw [← ENNReal.ofReal_mul hcv, mul_assoc]
    calc _ ≤ ((ENNReal.ofReal (cv * cQ * b p.1) : ℝ≥0∞) : EReal) :=
          EReal.coe_ennreal_le_coe_ennreal_iff.2 this
      _ = _ := by rw [EReal.coe_ennreal_ofReal, max_eq_left (by have := hb0 p.1; positivity)]
  have h3 : (M.lam : EReal) * erealIntegral (M.Q p) v ≤
      ((M.lam * (cv * cQ * b p.1) : ℝ) : EReal) := by
    rw [EReal.coe_mul]
    exact mul_le_mul_of_nonneg_left h2 (by exact_mod_cast M.lam_pos.le)
  calc Gv M v p ≤ ((cr * b p.1 : ℝ) : EReal) + ((M.lam * (cv * cQ * b p.1) : ℝ) : EReal) :=
        add_le_add h1 h3
    _ = _ := by rw [← EReal.coe_add]; congr 1; ring
theorem measurable_Gv (M : JumpModel E U) (v : E → EReal) (hv : Measurable v) :
    Measurable (Gv M v) := by
  have hI : Measurable fun p => erealIntegral (M.Q p) v := by
    simp only [MDPFinance.PDMDP.erealIntegral]
    exact (measurable_coe_ennreal_ereal.comp ((Oc.measurable_pos hv).lintegral_kernel)).add
      (measurable_coe_ennreal_ereal.comp ((Oc.measurable_neg' hv).lintegral_kernel)).neg
  exact (measurable_coe_real_ereal.comp M.r_measurable).add (hI.const_mul _)
theorem usc_Gv [TopologicalSpace U] (M : JumpModel E U) (b : E → ℝ)
    (hcc : M.ContinuityCompactness b) (v : E → EReal) (hv : v ∈ IBbPlus b)
    (hvu : UpperSemicontinuous v) : UpperSemicontinuous (Gv M v) := by
  have h1 : UpperSemicontinuous fun p => ((M.r p : ℝ) : EReal) :=
    continuous_coe_real_ereal.comp_upperSemicontinuous hcc.r_usc
      (fun a b h => EReal.coe_le_coe_iff.2 h)
  have hne0 : (M.lam : EReal) ≠ 0 := by exact_mod_cast M.lam_pos.ne'
  have hmulc : Continuous fun y : EReal => (M.lam : EReal) * y :=
    continuous_iff_continuousAt.2 fun y =>
      (EReal.continuousAt_mul (p := ((M.lam : EReal), y)) (Or.inl hne0) (Or.inl hne0)
        (Or.inl (EReal.coe_ne_bot _)) (Or.inl (EReal.coe_ne_top _))).comp
        (continuous_const.prodMk continuous_id).continuousAt
  have h2 : UpperSemicontinuous fun p => (M.lam : EReal) * erealIntegral (M.Q p) v :=
    hmulc.comp_upperSemicontinuous (hcc.Q_usc v hv hvu)
      (fun a b h => mul_le_mul_of_nonneg_left h (by exact_mod_cast M.lam_pos.le))
  exact h1.add' h2 fun p => EReal.continuousAt_add (Or.inl (EReal.coe_ne_top _))
    (Or.inl (EReal.coe_ne_bot _))
theorem L_eq_occ (M : JumpModel E U) (b : E → ℝ) (hb : M.IsUpperBounding b) (v : E → EReal)
    (hv : Measurable v) (cv : ℝ) (hvle : ∀ x, v x ≤ ((cv * b x : ℝ) : EReal)) (x : E)
    (α : RelaxedControl U) :
    M.relaxedStage.L v x α = erealIntegral (M.occupation x α) (Gv M v) := by
  haveI := α.2
  obtain ⟨Cb, hCb, hbind⟩ := Oc.lintegral_b_bind_le M b hb
  obtain ⟨Co, hCo, hocc⟩ := Oc.lintegral_b_occ_le M b hb
  obtain ⟨hbm, hb0, cr, cQ, cφ, hcr, hcQ, hcφ, hr, hQ, hφ⟩ := hb
  set occ := M.occupation x α with hoccdef
  set cv' := max cv 0
  have hcv' : 0 ≤ cv' := le_max_right _ _
  have hposv : ∀ z, (v z ⊔ 0).toENNReal ≤ ENNReal.ofReal cv' * ENNReal.ofReal (b z) := fun z => by
    rw [← ENNReal.ofReal_mul hcv']
    exact (Oc.pos_le_ofReal (hvle z)).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) (hb0 z)))
  have hQfin : ∀ p, ∫⁻ z, (v z ⊔ 0).toENNReal ∂(M.Q p) ≠ ⊤ := fun p => by
    refine ne_top_of_le_ne_top ?_ (lintegral_mono hposv)
    rw [lintegral_const_mul _ hbm.ennreal_ofReal]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hQ p.1 p.2))
  set PQ := fun p => ∫⁻ z, (v z ⊔ 0).toENNReal ∂(M.Q p) with hPQ
  set NQ := fun p => ∫⁻ z, ((-v z) ⊔ 0).toENNReal ∂(M.Q p) with hNQ
  have hG : Gv M v = fun p => ((ENNReal.ofReal (M.r p) + ENNReal.ofReal M.lam * PQ p : ℝ≥0∞) : EReal)
      - ((ENNReal.ofReal (-M.r p) + ENNReal.ofReal M.lam * NQ p : ℝ≥0∞) : EReal) := by
    funext p
    unfold Gv
    rw [Oc.erealIntegral_def, Oc.coe_real_eq_sub (M.r p), Oc.ereal_mul_sub M.lam_pos (hQfin p),
      Oc.ereal_sub_add_sub ENNReal.ofReal_ne_top
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hQfin p))]
  have hPQm : Measurable PQ := (Oc.measurable_pos hv).lintegral_kernel
  have hNQm : Measurable NQ := (Oc.measurable_neg' hv).lintegral_kernel
  have hrm := M.r_measurable
  have hR : ∫⁻ p, ENNReal.ofReal (M.r p) ∂occ ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (lintegral_mono fun p =>
      (?_ : ENNReal.ofReal (M.r p) ≤ ENNReal.ofReal cr * ENNReal.ofReal (b p.1)))
    · rw [lintegral_const_mul (f := fun p : E × U => ENNReal.ofReal (b p.1)) _
        (hbm.comp measurable_fst).ennreal_ofReal]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hocc x α))
    · rw [← ENNReal.ofReal_mul hcr]
      exact ENNReal.ofReal_le_ofReal ((le_max_left _ _).trans (hr p.1 p.2))
  have hV : ∫⁻ p, PQ p ∂occ = ∫⁻ z, (v z ⊔ 0).toENNReal ∂(occ.bind M.Q) :=
    (Measure.lintegral_bind M.Q.measurable.aemeasurable (Oc.measurable_pos hv).aemeasurable).symm
  have hVn : ∫⁻ p, NQ p ∂occ = ∫⁻ z, ((-v z) ⊔ 0).toENNReal ∂(occ.bind M.Q) :=
    (Measure.lintegral_bind M.Q.measurable.aemeasurable (Oc.measurable_neg' hv).aemeasurable).symm
  have hVfin : ∫⁻ z, (v z ⊔ 0).toENNReal ∂(occ.bind M.Q) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (lintegral_mono hposv)
    rw [lintegral_const_mul _ hbm.ennreal_ofReal]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hbind x α))
  have hfin : ∫⁻ p, (ENNReal.ofReal (M.r p) + ENNReal.ofReal M.lam * PQ p) ∂occ ≠ ⊤ := by
    rw [lintegral_add_left hrm.ennreal_ofReal, lintegral_const_mul _ hPQm, hV]
    exact ENNReal.add_ne_top.2 ⟨hR, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hVfin⟩
  have hPm : Measurable fun p => ENNReal.ofReal (M.r p) + ENNReal.ofReal M.lam * PQ p :=
    hrm.ennreal_ofReal.add (hPQm.const_mul _)
  have hNm : Measurable fun p => ENNReal.ofReal (-M.r p) + ENNReal.ofReal M.lam * NQ p :=
    (hrm.neg.ennreal_ofReal).add (hNQm.const_mul _)
  rw [hG, Oc.erealIntegral_sub occ _ _ hPm hNm hfin]
  have hrnm : Measurable fun p => ENNReal.ofReal (-M.r p) := hrm.neg.ennreal_ofReal
  rw [lintegral_add_left hrm.ennreal_ofReal, lintegral_add_left hrnm,
    lintegral_const_mul _ hPQm, lintegral_const_mul _ hNQm, hV, hVn]
  have hrew : M.relaxedStage.rew x α =
      ((∫⁻ p, ENNReal.ofReal (M.r p) ∂occ : ℝ≥0∞) : EReal) -
        ((∫⁻ p, ENNReal.ofReal (-M.r p) ∂occ : ℝ≥0∞) : EReal) := by
    show erealIntegral occ _ = _
    rw [Oc.erealIntegral_def]
    simp only [Oc.pos_coe_real, Oc.neg_coe_real]
  have hkern : erealIntegral (M.relaxedStage.kern x α) v =
      ((ENNReal.ofReal M.lam * ∫⁻ z, (v z ⊔ 0).toENNReal ∂(occ.bind M.Q) : ℝ≥0∞) : EReal) -
        ((ENNReal.ofReal M.lam * ∫⁻ z, ((-v z) ⊔ 0).toENNReal ∂(occ.bind M.Q) : ℝ≥0∞) : EReal) := by
    show erealIntegral (ENNReal.ofReal M.lam • occ.bind M.Q) v = _
    rw [Oc.erealIntegral_def, lintegral_smul_measure, lintegral_smul_measure]
    rfl
  show M.relaxedStage.rew x α + erealIntegral (M.relaxedStage.kern x α) v = _
  rw [hrew, hkern, Oc.ereal_sub_add_sub hR (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hVfin)]
theorem erealIntegral_occupation (M : JumpModel E U) (b : E → ℝ) (hb : M.IsUpperBounding b)
    (G : E × U → EReal) (hG : Measurable G) (c : ℝ)
    (hGle : ∀ p, G p ≤ ((c * b p.1 : ℝ) : EReal)) (x : E) (α : RelaxedControl U) :
    erealIntegral (M.occupation x α) G =
      erealIntegral (timeMeas M) fun t => erealIntegral (α.1 t) fun u => G (M.flow α x t, u) := by
  haveI := α.2
  obtain ⟨C, hC, hfl⟩ := Oc.lintegral_b_flow_le M b hb
  have hbm := hb.1
  have hb0 := hb.2.1
  set c' := max c 0
  have hc' : 0 ≤ c' := le_max_right _ _
  have hpos : ∀ p, (G p ⊔ 0).toENNReal ≤ ENNReal.ofReal c' * ENNReal.ofReal (b p.1) := fun p => by
    rw [← ENNReal.ofReal_mul hc']
    exact (Oc.pos_le_ofReal (hGle p)).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) (hb0 p.1)))
  have hpm := Oc.measurable_pos hG
  have hnm := Oc.measurable_neg' hG
  have hfp := Oc.measurable_flowPair M x α
  rw [Oc.erealIntegral_def, Oc.lintegral_occupation M x α hpm, Oc.lintegral_occupation M x α hnm]
  have e : (fun t => erealIntegral (α.1 t) fun u => G (M.flow α x t, u)) = fun t =>
      ((∫⁻ u, (G (M.flow α x t, u) ⊔ 0).toENNReal ∂(α.1 t) : ℝ≥0∞) : EReal) -
        ((∫⁻ u, ((-G (M.flow α x t, u)) ⊔ 0).toENNReal ∂(α.1 t) : ℝ≥0∞) : EReal) := rfl
  have hPm : Measurable fun t => ∫⁻ u, (G (M.flow α x t, u) ⊔ 0).toENNReal ∂(α.1 t) :=
    Measurable.lintegral_kernel_prod_right' (κ := α.1)
      (f := fun q : ℝ × U => (G (M.flow α x q.1, q.2) ⊔ 0).toENNReal) (hpm.comp hfp)
  have hNm : Measurable fun t => ∫⁻ u, ((-G (M.flow α x t, u)) ⊔ 0).toENNReal ∂(α.1 t) :=
    Measurable.lintegral_kernel_prod_right' (κ := α.1)
      (f := fun q : ℝ × U => ((-G (M.flow α x q.1, q.2)) ⊔ 0).toENNReal) (hnm.comp hfp)
  have hfin : ∫⁻ t, ∫⁻ u, (G (M.flow α x t, u) ⊔ 0).toENNReal ∂(α.1 t) ∂(timeMeas M) ≠ ⊤ := by
    have hm : Measurable fun t => ENNReal.ofReal (b (M.flow α x t)) :=
      (hbm.comp (M.flow_continuous α x).measurable).ennreal_ofReal
    refine ne_top_of_le_ne_top ?_ (lintegral_mono fun t =>
      (?_ : ∫⁻ u, (G (M.flow α x t, u) ⊔ 0).toENNReal ∂(α.1 t) ≤
        ENNReal.ofReal c' * ENNReal.ofReal (b (M.flow α x t))))
    · rw [lintegral_const_mul _ hm]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hfl x α))
    · calc _ ≤ ∫⁻ u, ENNReal.ofReal c' * ENNReal.ofReal (b (M.flow α x t)) ∂(α.1 t) :=
            lintegral_mono fun u => hpos _
        _ = _ := by simp [lintegral_const, measure_univ]
  rw [e, Oc.erealIntegral_sub _ _ _ hPm hNm hfin]
theorem measurable_L_rule (M : JumpModel E U) (b : E → ℝ) (hb : M.IsUpperBounding b)
    (f : RelaxedDecisionRule E U)
    (hflow : Measurable fun p : E × ℝ => M.flow (f.control p.1) p.1 p.2)
    (w : E → EReal) (hw : Measurable w) :
    Measurable fun x => M.relaxedStage.L w x (f.control x) := by
  have hocc : ∀ h : E × U → ℝ≥0∞, Measurable h →
      Measurable fun x => ∫⁻ p, h p ∂(M.occupation x (f.control x)) := by
    intro h hh
    have e : ∀ x, ∫⁻ p, h p ∂(M.occupation x (f.control x)) =
        ∫⁻ t, ∫⁻ u, h (M.flow (f.control x) x t, u) ∂(f.1 (t, x)) ∂(timeMeas M) := fun x => by
      rw [Oc.lintegral_occupation M x (f.control x) hh]
      rfl
    simp_rw [e]
    have hF : Measurable fun q : E × ℝ =>
        ∫⁻ u, h (M.flow (f.control q.1) q.1 q.2, u) ∂(f.1 (q.2, q.1)) := by
      haveI := f.2
      have := Measurable.lintegral_kernel_prod_right'
        (κ := f.1.comap (fun q : E × ℝ => (q.2, q.1)) (measurable_snd.prodMk measurable_fst))
        (f := fun r : (E × ℝ) × U => h (M.flow (f.control r.1.1) r.1.1 r.1.2, r.2))
        (hh.comp ((hflow.comp measurable_fst).prodMk measurable_snd))
      simpa [Kernel.comap_apply] using this
    exact hF.lintegral_prod_right'
  have hbnd : ∀ g : E → ℝ≥0∞, Measurable g →
      Measurable fun x => ∫⁻ z, g z ∂((M.occupation x (f.control x)).bind M.Q) := fun g hg => by
    simp_rw [Measure.lintegral_bind M.Q.measurable.aemeasurable hg.aemeasurable]
    exact hocc _ hg.lintegral_kernel
  have hr : Measurable fun p : E × U => ((M.r p : ℝ) : EReal) :=
    measurable_coe_real_ereal.comp M.r_measurable
  show Measurable fun x => erealIntegral (M.occupation x (f.control x))
      (fun p => ((M.r p : ℝ) : EReal)) +
    erealIntegral (ENNReal.ofReal M.lam • (M.occupation x (f.control x)).bind M.Q) w
  simp only [MDPFinance.PDMDP.erealIntegral, lintegral_smul_measure]
  refine Measurable.add (Measurable.add ?_ ?_) (Measurable.add ?_ ?_)
  · exact measurable_coe_ennreal_ereal.comp (hocc _ (Oc.measurable_pos hr))
  · exact (measurable_coe_ennreal_ereal.comp (hocc _ (Oc.measurable_neg' hr))).neg
  · exact measurable_coe_ennreal_ereal.comp ((hbnd _ (Oc.measurable_pos hw)).const_mul _)
  · exact (measurable_coe_ennreal_ereal.comp ((hbnd _ (Oc.measurable_neg' hw)).const_mul _)).neg
end BauerleRiederMDP.PDMDP.PD

open MeasureTheory ProbabilityTheory Filter Topology
open MDPFinance.PDMDP (erealIntegral IBbPlus)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace BauerleRiederMDP.PDMDP.PD.Us
theorem erealIntegral_mono {X : Type*} [MeasurableSpace X] (μ : Measure X) {f g : X → EReal}
    (h : ∀ x, f x ≤ g x) : erealIntegral μ f ≤ erealIntegral μ g := by
  unfold erealIntegral
  refine add_le_add ?_ (EReal.neg_le_neg_iff.2 ?_)
  · exact EReal.coe_ennreal_le_coe_ennreal_iff.2 (lintegral_mono fun x =>
      EReal.toENNReal_le_toENNReal (sup_le_sup_right (h x) _))
  · exact EReal.coe_ennreal_le_coe_ennreal_iff.2 (lintegral_mono fun x =>
      EReal.toENNReal_le_toENNReal (sup_le_sup_right (EReal.neg_le_neg_iff.2 (h x)) _))
theorem sup_zero_toENNReal (x : EReal) : (x ⊔ 0).toENNReal = x.toENNReal := by
  rcases le_total x 0 with h | h
  · rw [sup_eq_right.2 h, EReal.toENNReal_zero, EReal.toENNReal_of_nonpos h]
  · rw [sup_eq_left.2 h]
theorem lintegral_ofReal_ne_top {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → ℝ}
    (hf : Integrable f μ) : ∫⁻ a, ENNReal.ofReal (f a) ∂μ ≠ ⊤ :=
  ((lintegral_mono fun x => Real.ofReal_le_enorm (f x)).trans_lt hf.hasFiniteIntegral).ne
theorem erealIntegral_coe {X : Type*} [MeasurableSpace X] (μ : Measure X) {f : X → ℝ}
    (hf : Integrable f μ) :
    erealIntegral μ (fun x => ((f x : ℝ) : EReal)) = ((∫ x, f x ∂μ : ℝ) : EReal) := by
  unfold erealIntegral
  simp_rw [sup_zero_toENNReal, ← EReal.coe_neg, EReal.real_coe_toENNReal]
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hf, EReal.coe_sub,
    EReal.coe_ennreal_toReal (lintegral_ofReal_ne_top hf),
    EReal.coe_ennreal_toReal (lintegral_ofReal_ne_top (f := fun x => -f x) hf.neg)]
  rfl
noncomputable def clipR {X : Type*} (H : X → EReal) (m : ℕ) (q : X) : ℝ := (max (H q) (-(m : EReal))).toReal
theorem negNat_eq (m : ℕ) : (-(m : EReal)) = ((-(m : ℝ) : ℝ) : EReal) := by
  simp
theorem clipR_bounds {X : Type*} (H : X → EReal) (h0 : ∀ p, H p ≤ 0) (m : ℕ) (q : X) :
    -(m : ℝ) ≤ clipR H m q ∧ clipR H m q ≤ 0 ∧ ((clipR H m q : ℝ) : EReal) = max (H q) (-(m : EReal)) := by
  have hle : max (H q) (-(m : EReal)) ≤ 0 := max_le (h0 q) (by simp)
  have hge : -(m : EReal) ≤ max (H q) (-(m : EReal)) := le_max_right _ _
  have hne_top : max (H q) (-(m : EReal)) ≠ ⊤ := ne_top_of_le_ne_top EReal.zero_ne_top hle
  have hne_bot : max (H q) (-(m : EReal)) ≠ ⊥ := ne_bot_of_le_ne_bot (by rw [ne_eq, EReal.neg_eq_bot_iff]; exact EReal.natCast_ne_top m) hge
  have hc : ((clipR H m q : ℝ) : EReal) = max (H q) (-(m : EReal)) :=
    EReal.coe_toReal hne_top hne_bot
  refine ⟨?_, ?_, hc⟩
  · have := hge; rw [← hc, negNat_eq] at this; exact EReal.coe_le_coe_iff.1 this
  · have := hle; rw [← hc] at this; exact_mod_cast this
theorem clipR_anti {X : Type*} (H : X → EReal) (h0 : ∀ p, H p ≤ 0) (q : X) :
    Antitone fun m => clipR H m q := by
  intro m m' hmm'
  have h1 := (clipR_bounds H h0 m q).2.2
  have h2 := (clipR_bounds H h0 m' q).2.2
  have : max (H q) (-(m' : EReal)) ≤ max (H q) (-(m : EReal)) :=
    max_le_max le_rfl (EReal.neg_le_neg_iff.2 (by exact_mod_cast hmm'))
  rw [← h1, ← h2] at this
  exact_mod_cast this
noncomputable def infConv {X : Type*} [PseudoMetricSpace X] (H : X → EReal) (m : ℕ) (p : X) : ℝ :=
  ⨆ q, (clipR H m q - m * dist p q)
theorem infConv_bdd {X : Type*} [PseudoMetricSpace X] (H : X → EReal) (h0 : ∀ p, H p ≤ 0)
    (m : ℕ) (p : X) : BddAbove (Set.range fun q => clipR H m q - m * dist p q) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨q, rfl⟩
  have := (clipR_bounds H h0 m q).2.1
  have : 0 ≤ (m : ℝ) * dist p q := by positivity
  linarith
theorem le_infConv {X : Type*} [PseudoMetricSpace X] (H : X → EReal) (h0 : ∀ p, H p ≤ 0)
    (m : ℕ) (p q : X) : clipR H m q - m * dist p q ≤ infConv H m p :=
  le_ciSup (infConv_bdd H h0 m p) q
theorem infConv_bounds {X : Type*} [PseudoMetricSpace X] (H : X → EReal) (h0 : ∀ p, H p ≤ 0)
    (m : ℕ) (p : X) : -(m : ℝ) ≤ infConv H m p ∧ infConv H m p ≤ 0 ∧ H p ≤ infConv H m p := by
  have h1 := le_infConv H h0 m p p
  simp only [dist_self, mul_zero, sub_zero] at h1
  have hb := clipR_bounds H h0 m p
  refine ⟨hb.1.trans h1, ?_, ?_⟩
  · haveI : Nonempty X := ⟨p⟩
    refine ciSup_le fun q => ?_
    have := (clipR_bounds H h0 m q).2.1
    have : 0 ≤ (m : ℝ) * dist p q := by positivity
    linarith
  · calc H p ≤ max (H p) (-(m : EReal)) := le_max_left _ _
      _ = (clipR H m p : EReal) := hb.2.2.symm
      _ ≤ infConv H m p := by exact_mod_cast h1
theorem infConv_lip {X : Type*} [PseudoMetricSpace X] (H : X → EReal) (h0 : ∀ p, H p ≤ 0)
    (m : ℕ) : LipschitzWith (m : NNReal) (infConv H m) := by
  apply LipschitzWith.of_le_add_mul
  intro p p'
  haveI : Nonempty X := ⟨p⟩
  refine ciSup_le fun q => ?_
  have := le_infConv H h0 m p' q
  have htri := dist_triangle p' p q
  have : (m : ℝ) * dist p' q ≤ m * dist p q + m * dist p p' := by
    rw [← mul_add]; exact mul_le_mul_of_nonneg_left (by linarith [dist_comm p p']) (by positivity)
  push_cast
  linarith
theorem infConv_anti {X : Type*} [PseudoMetricSpace X] (H : X → EReal) (h0 : ∀ p, H p ≤ 0)
    (p : X) : Antitone fun m => infConv H m p := by
  intro m m' hmm'
  haveI : Nonempty X := ⟨p⟩
  refine ciSup_le fun q => ?_
  have h1 := le_infConv H h0 m p q
  have h2 := clipR_anti H h0 q hmm'
  have : (m : ℝ) * dist p q ≤ m' * dist p q :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hmm') dist_nonneg
  simp only at h2
  linarith
theorem infConv_tendsto {X : Type*} [PseudoMetricSpace X] (H : X → EReal) (h0 : ∀ p, H p ≤ 0)
    (hH : UpperSemicontinuous H) (p : X) :
    Tendsto (fun m => ((infConv H m p : ℝ) : EReal)) atTop (𝓝 (H p)) := by
  rw [tendsto_order]
  refine ⟨fun a ha => Eventually.of_forall fun m => ha.trans_le (infConv_bounds H h0 m p).2.2,
    fun c hc => ?_⟩
  obtain ⟨c', hc'1, hc'2⟩ := EReal.lt_iff_exists_real_btwn.1 hc
  have hev := hH p c' hc'1
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
  obtain ⟨N, hN⟩ := exists_nat_ge (max (-c') (-c' / δ))
  refine eventually_atTop.2 ⟨N, fun m hm => ?_⟩
  have hmR : max (-c') (-c' / δ) ≤ m := hN.trans (by exact_mod_cast hm)
  refine lt_of_le_of_lt ?_ hc'2
  have : infConv H m p ≤ c' := by
    haveI : Nonempty X := ⟨p⟩
    refine ciSup_le fun q => ?_
    have hb := clipR_bounds H h0 m q
    by_cases hq : dist q p < δ
    · have hHq := hball hq
      have : clipR H m q ≤ c' := by
        have h3 : max (H q) (-(m : EReal)) ≤ (c' : EReal) := by
          refine max_le hHq.le ?_
          have : -(m : ℝ) ≤ c' := by linarith [le_max_left (-c') (-c' / δ)]
          rw [negNat_eq]; exact EReal.coe_le_coe_iff.2 this
        rw [← hb.2.2] at h3; exact_mod_cast h3
      have : 0 ≤ (m : ℝ) * dist p q := by positivity
      linarith
    · push Not at hq
      have h4 : -c' / δ ≤ m := le_trans (le_max_right _ _) hmR
      have h5 : -c' ≤ m * δ := by rwa [div_le_iff₀ hδ] at h4
      have : (m : ℝ) * δ ≤ m * dist p q :=
        mul_le_mul_of_nonneg_left (by rw [dist_comm]; exact hq) (by positivity)
      linarith [hb.2.1]
  exact_mod_cast this
theorem exists_approx {X : Type*} [TopologicalSpace X] [TopologicalSpace.PseudoMetrizableSpace X]
    (H : X → EReal) (hH : UpperSemicontinuous H) (h0 : ∀ p, H p ≤ 0) :
    ∃ h : ℕ → X → ℝ, (∀ m, Continuous (h m)) ∧ (∀ (m : ℕ) p, -(m : ℝ) ≤ h m p ∧ h m p ≤ 0) ∧
      (∀ (m : ℕ) p, H p ≤ h m p) ∧ (∀ p, Antitone fun m => h m p) ∧
      (∀ p, Tendsto (fun m => ((h m p : ℝ) : EReal)) atTop (𝓝 (H p))) := by
  letI := TopologicalSpace.pseudoMetrizableSpacePseudoMetric X
  exact ⟨infConv H, fun m => (infConv_lip H h0 m).continuous,
    fun m p => ⟨(infConv_bounds H h0 m p).1, (infConv_bounds H h0 m p).2.1⟩,
    fun m p => (infConv_bounds H h0 m p).2.2, infConv_anti H h0,
    infConv_tendsto H h0 hH⟩
theorem posPartE_cont : Continuous fun x : EReal => (x ⊔ 0).toENNReal :=
  EReal.continuous_toENNReal.comp (continuous_id.max continuous_const)
theorem negPartE_cont : Continuous fun x : EReal => (-x ⊔ 0).toENNReal :=
  EReal.continuous_toENNReal.comp (continuous_neg.max continuous_const)
theorem tendsto_erealIntegral_anti {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (f : ℕ → X → EReal) (g : X → EReal) (hf : ∀ m, Measurable (f m))
    (hanti : ∀ x, Antitone fun m => f m x)
    (hlim : ∀ x, Tendsto (fun m => f m x) atTop (𝓝 (g x)))
    (hfin : ∫⁻ x, (f 0 x ⊔ 0).toENNReal ∂μ ≠ ⊤) :
    Tendsto (fun m => erealIntegral μ (f m)) atTop (𝓝 (erealIntegral μ g)) := by
  set φ : EReal → ENNReal := fun x => (x ⊔ 0).toENNReal with hφ
  set ψ : EReal → ENNReal := fun x => (-x ⊔ 0).toENNReal with hψ
  have hφmono : Monotone φ := fun a b h => EReal.toENNReal_le_toENNReal (sup_le_sup_right h _)
  have hψanti : Antitone ψ := fun a b h =>
    EReal.toENNReal_le_toENNReal (sup_le_sup_right (EReal.neg_le_neg_iff.2 h) _)
  have hP1 : ∀ x, φ (g x) = ⨅ m, φ (f m x) := by
    intro x
    have h1 : Tendsto (fun m => φ (f m x)) atTop (𝓝 (φ (g x))) :=
      (posPartE_cont.tendsto _).comp (hlim x)
    have h2 : Tendsto (fun m => φ (f m x)) atTop (𝓝 (⨅ m, φ (f m x))) :=
      tendsto_atTop_iInf fun m n h => hφmono (hanti x h)
    exact tendsto_nhds_unique h1 h2
  have hPanti : Antitone fun m => fun x => φ (f m x) := fun m n h x => hφmono (hanti x h)
  have hP : Tendsto (fun m => ∫⁻ x, φ (f m x) ∂μ) atTop (𝓝 (∫⁻ x, φ (g x) ∂μ)) := by
    have e : ∫⁻ x, φ (g x) ∂μ = ⨅ m, ∫⁻ x, φ (f m x) ∂μ := by
      simp_rw [hP1]
      exact lintegral_iInf (fun m => posPartE_cont.measurable.comp (hf m)) hPanti hfin
    rw [e]
    exact tendsto_atTop_iInf fun m n h => lintegral_mono fun x => hPanti h x
  have hN1 : ∀ x, ψ (g x) = ⨆ m, ψ (f m x) := by
    intro x
    have h1 : Tendsto (fun m => ψ (f m x)) atTop (𝓝 (ψ (g x))) :=
      (negPartE_cont.tendsto _).comp (hlim x)
    have h2 : Tendsto (fun m => ψ (f m x)) atTop (𝓝 (⨆ m, ψ (f m x))) :=
      tendsto_atTop_iSup fun m n h => hψanti (hanti x h)
    exact tendsto_nhds_unique h1 h2
  have hNmono : Monotone fun m => fun x => ψ (f m x) := fun m n h x => hψanti (hanti x h)
  have hN : Tendsto (fun m => ∫⁻ x, ψ (f m x) ∂μ) atTop (𝓝 (∫⁻ x, ψ (g x) ∂μ)) := by
    have e : ∫⁻ x, ψ (g x) ∂μ = ⨆ m, ∫⁻ x, ψ (f m x) ∂μ := by
      simp_rw [hN1]
      exact lintegral_iSup (fun m => negPartE_cont.measurable.comp (hf m)) hNmono
    rw [e]
    exact tendsto_atTop_iSup fun m n h => lintegral_mono fun x => hNmono h x
  have hPfin : ∫⁻ x, φ (g x) ∂μ ≠ ⊤ := by
    refine ne_top_of_le_ne_top hfin (lintegral_mono fun x => ?_)
    rw [hP1]; exact iInf_le _ 0
  unfold erealIntegral
  have hc := EReal.continuousAt_add (p := (((∫⁻ x, φ (g x) ∂μ : ENNReal) : EReal),
      -(((∫⁻ x, ψ (g x) ∂μ : ENNReal) : EReal))))
    (Or.inl (by simpa using hPfin)) (Or.inl (by simp))
  exact hc.tendsto.comp ((continuous_coe_ennreal_ereal.tendsto _).comp hP |>.prodMk_nhds
    ((continuous_neg.tendsto _).comp ((continuous_coe_ennreal_ereal.tendsto _).comp hN)))
variable {E U : Type*} [TopologicalSpace E] [TopologicalSpace.MetrizableSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] [TopologicalSpace U]
    [CompactSpace U] [TopologicalSpace.MetrizableSpace U] [MeasurableSpace U] [BorelSpace U]
theorem rate_pos (M : JumpModel E U) : 0 < M.β + M.lam := by
  linarith [M.β_nonneg, M.lam_pos]
theorem integrableOn_exp (M : JumpModel E U) :
    Integrable (fun t => Real.exp (-(M.β + M.lam) * t)) (volume.restrict (Set.Ioi (0 : ℝ))) :=
  exp_neg_integrableOn_Ioi 0 (rate_pos M)
theorem integrable_b_flow (M : JumpModel E U) (b : E → ℝ) (hb_cont : Continuous b)
    (hb : M.IsUpperBounding b) (x : E) (α : RelaxedControl U) :
    Integrable (fun t => Real.exp (-(M.β + M.lam) * t) * b (M.flow α x t))
      (volume.restrict (Set.Ioi (0 : ℝ))) := by
  obtain ⟨-, hb0, cr, cQ, cφ, -, -, -, -, -, hφ⟩ := hb
  have hmeas : Continuous fun t => Real.exp (-(M.β + M.lam) * t) * b (M.flow α x t) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (hb_cont.comp (M.flow_continuous α x))
  refine (lintegral_ofReal_ne_top_iff_integrable hmeas.aestronglyMeasurable
    (Eventually.of_forall fun t => mul_nonneg (Real.exp_pos _).le (hb0 _))).1 ?_
  have h := hφ x α
  have hlam : ENNReal.ofReal M.lam ≠ 0 := by simpa using M.lam_pos
  have e : (fun t => ENNReal.ofReal (Real.exp (-(M.β + M.lam) * t) * b (M.flow α x t))) =
      fun t => ENNReal.ofReal (Real.exp (-(M.lam + M.β) * t) * b (M.flow α x t)) := by
    simp only [add_comm M.β M.lam]
  rw [e]
  intro htop
  rw [htop, ENNReal.mul_top hlam] at h
  exact ENNReal.ofReal_ne_top (top_le_iff.1 h)
noncomputable def PsiB (M : JumpModel E U) (b : E → ℝ) (x : E) (α : RelaxedControl U) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(M.β + M.lam) * t) * b (M.flow α x t)
noncomputable def PsiH (M : JumpModel E U) (h : E × U → ℝ) (x : E) (α : RelaxedControl U) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(M.β + M.lam) * t) * ∫ u, h (M.flow α x t, u) ∂(α.1 t)
theorem continuous_PsiB (M : JumpModel E U) (b : E → ℝ) (hcc : M.ContinuityCompactness b) :
    Continuous fun p : E × RelaxedControl U => PsiB M b p.1 p.2 := by
  have := hcc.bound_continuous
  simpa only [PsiB, add_comm M.β M.lam] using this
theorem stronglyMeasurable_inner (M : JumpModel E U) (h : E × U → ℝ) (hh : Continuous h) (x : E)
    (α : RelaxedControl U) :
    StronglyMeasurable fun t => ∫ u, h (M.flow α x t, u) ∂(α.1 t) := by
  haveI := α.2
  have hc : Continuous fun p : ℝ × U => h (M.flow α x p.1, p.2) :=
    hh.comp (((M.flow_continuous α x).comp continuous_fst).prodMk continuous_snd)
  exact hc.stronglyMeasurable.integral_kernel_prod_right'
theorem abs_inner_le (M : JumpModel E U) (h : E × U → ℝ) (hh : Continuous h) (K : ℝ)
    (hK : ∀ p, |h p| ≤ K) (x : E) (α : RelaxedControl U) (t : ℝ) :
    |∫ u, h (M.flow α x t, u) ∂(α.1 t)| ≤ K := by
  haveI := α.2
  have := norm_integral_le_of_norm_le_const (μ := α.1 t)
    (f := fun u => h (M.flow α x t, u)) (C := K) (Eventually.of_forall fun u => hK _)
  simpa using this
theorem integrable_inner (M : JumpModel E U) (h : E × U → ℝ) (hh : Continuous h) (K : ℝ)
    (hK : ∀ p, |h p| ≤ K) (x : E) (α : RelaxedControl U) :
    Integrable (fun t => Real.exp (-(M.β + M.lam) * t) * ∫ u, h (M.flow α x t, u) ∂(α.1 t))
      (volume.restrict (Set.Ioi (0 : ℝ))) := by
  refine ((integrableOn_exp M).const_mul K).mono'
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable.mul
      (stronglyMeasurable_inner M h hh x α).aestronglyMeasurable)
    (Eventually.of_forall fun t => ?_)
  rw [norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), mul_comm K]
  exact mul_le_mul_of_nonneg_left (abs_inner_le M h hh K hK x α t) (Real.exp_pos _).le
theorem exp_density_meas (M : JumpModel E U) :
    Measurable fun t : ℝ => ENNReal.ofReal (Real.exp (-(M.β + M.lam) * t)) :=
  ENNReal.measurable_ofReal.comp (Real.continuous_exp.comp
    (continuous_const.mul continuous_id)).measurable
theorem occ_formula (M : JumpModel E U) (b : E → ℝ) (hb_cont : Continuous b)
    (hb : M.IsUpperBounding b) (h : E × U → ℝ) (hh : Continuous h) (K : ℝ)
    (hK : ∀ p, |h p| ≤ K) (hh0 : ∀ p, h p ≤ 0) (c : ℝ) (x : E) (α : RelaxedControl U) :
    erealIntegral (M.occupation x α) (fun p => ((h p + c * b p.1 : ℝ) : EReal)) =
      ((PsiH M h x α + c * PsiB M b x α : ℝ) : EReal) := by
  have hGc : Continuous fun p : E × U => h p + c * b p.1 :=
    hh.add (continuous_const.mul (hb_cont.comp continuous_fst))
  have hG : Measurable fun p : E × U => ((h p + c * b p.1 : ℝ) : EReal) :=
    (continuous_coe_real_ereal.comp hGc).measurable
  have hGle : ∀ p : E × U, ((h p + c * b p.1 : ℝ) : EReal) ≤ ((c * b p.1 : ℝ) : EReal) :=
    fun p => EReal.coe_le_coe_iff.2 (by linarith [hh0 p])
  rw [erealIntegral_occupation M b hb _ hG c hGle x α]
  haveI := α.2
  have hinner : ∀ t, erealIntegral (α.1 t)
      (fun u => ((h (M.flow α x t, u) + c * b (M.flow α x t) : ℝ) : EReal)) =
      ((∫ u, h (M.flow α x t, u) ∂(α.1 t) + c * b (M.flow α x t) : ℝ) : EReal) := by
    intro t
    have hi : Integrable (fun u => h (M.flow α x t, u)) (α.1 t) :=
      Integrable.of_bound (hh.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable K
        (Eventually.of_forall fun u => by rw [Real.norm_eq_abs]; exact hK _)
    rw [erealIntegral_coe (f := fun u => h (M.flow α x t, u) + c * b (M.flow α x t)) _
      (hi.add (integrable_const _)), integral_add hi (integrable_const _),
      integral_const]
    simp
  simp only []
  simp_rw [hinner]
  set g : ℝ → ℝ := fun t => ∫ u, h (M.flow α x t, u) ∂(α.1 t) + c * b (M.flow α x t) with hg
  have hlt : ∀ᵐ t ∂(volume.restrict (Set.Ioi (0 : ℝ))),
      ENNReal.ofReal (Real.exp (-(M.β + M.lam) * t)) < ⊤ :=
    Eventually.of_forall fun t => ENNReal.ofReal_lt_top
  have he : ∀ t, (ENNReal.ofReal (Real.exp (-(M.β + M.lam) * t))).toReal • g t =
      Real.exp (-(M.β + M.lam) * t) * ∫ u, h (M.flow α x t, u) ∂(α.1 t) +
        c * (Real.exp (-(M.β + M.lam) * t) * b (M.flow α x t)) := by
    intro t
    rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul, hg]
    ring
  have hint1 := integrable_inner M h hh K hK x α
  have hint2 := (integrable_b_flow M b hb_cont hb x α).const_mul c
  have hgi : Integrable g (timeMeas M) := by
    unfold timeMeas
    rw [integrable_withDensity_iff_integrable_smul' (exp_density_meas M) hlt]
    simp_rw [he]
    exact hint1.add hint2
  rw [erealIntegral_coe _ hgi]
  congr 1
  unfold timeMeas
  rw [integral_withDensity_eq_integral_toReal_smul (exp_density_meas M) hlt]
  simp_rw [he]
  rw [integral_add hint1 hint2, integral_const_mul]
  rfl
theorem integrable_inner' (M : JumpModel E U) (h : E × U → ℝ) (hh : Continuous h) (K : ℝ)
    (hK : ∀ p, |h p| ≤ K) (γ : ℝ → E) (hγ : Continuous γ) (β' : RelaxedControl U) :
    Integrable (fun t => Real.exp (-(M.β + M.lam) * t) * ∫ u, h (γ t, u) ∂(β'.1 t))
      (volume.restrict (Set.Ioi (0 : ℝ))) := by
  haveI := β'.2
  have hc : Continuous fun p : ℝ × U => h (γ p.1, p.2) :=
    hh.comp ((hγ.comp continuous_fst).prodMk continuous_snd)
  have hsm : StronglyMeasurable fun t => ∫ u, h (γ t, u) ∂(β'.1 t) :=
    hc.stronglyMeasurable.integral_kernel_prod_right'
  refine ((integrableOn_exp M).const_mul K).mono'
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable.mul
      hsm.aestronglyMeasurable)
    (Eventually.of_forall fun t => ?_)
  rw [norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), mul_comm K]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  have := norm_integral_le_of_norm_le_const (μ := β'.1 t)
    (f := fun u => h (γ t, u)) (C := K) (Eventually.of_forall fun u => hK _)
  simpa using this
theorem continuous_PsiH (M : JumpModel E U) (b : E → ℝ) (hcc : M.ContinuityCompactness b)
    (h : E × U → ℝ) (hh : Continuous h) (K : ℝ) (hK0 : 0 ≤ K) (hK : ∀ p, |h p| ≤ K) :
    Continuous fun p : E × RelaxedControl U => PsiH M h p.1 p.2 := by
  rw [continuous_iff_seqContinuous]
  intro q p hq
  set e : ℝ → ℝ := fun t => Real.exp (-(M.β + M.lam) * t) with he
  have he_cont : Continuous e := Real.continuous_exp.comp (continuous_const.mul continuous_id)
  let hc : C(E × U, ℝ) := ⟨h, hh⟩
  let H : C(E, C(U, ℝ)) := hc.curry
  have hHle : ∀ y, ‖H y‖ ≤ K := fun y =>
    (ContinuousMap.norm_le _ hK0).2 fun u => by
      simpa [H, hc, Real.norm_eq_abs] using hK (y, u)
  set w : ℝ × U → ℝ := fun z => e z.1 * h (M.flow p.2 p.1 z.1, z.2) with hw
  have hwC : IsStrongCaratheodory w := by
    refine ⟨fun t => show Continuous fun u => e t * h (M.flow p.2 p.1 t, u) from
      continuous_const.mul (hh.comp (continuous_const.prodMk continuous_id)),
      fun u => (he_cont.mul (hh.comp (((M.flow_continuous _ _)).prodMk
        continuous_const))).measurable, ?_⟩
    refine lt_of_le_of_lt (lintegral_mono fun t => iSup_le fun u => ?_)
      (lt_top_iff_ne_top.2 (lintegral_ofReal_ne_top ((integrableOn_exp M).const_mul K)))
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [hw]
    rw [abs_mul, abs_of_pos (Real.exp_pos _), mul_comm K]
    exact mul_le_mul_of_nonneg_left (hK _) (Real.exp_pos _).le
  set Y : RelaxedControl U → ℝ := fun β' => ∫ t in Set.Ioi (0 : ℝ), ∫ u, w (t, u) ∂(β'.1 t)
    with hY
  have hYc : Continuous Y :=
    continuous_iInf_dom (i := (⟨w, hwC⟩ : {w : ℝ × U → ℝ // IsStrongCaratheodory w}))
      continuous_induced_dom
  have hYeq : ∀ β' : RelaxedControl U, Y β' =
      ∫ t in Set.Ioi (0 : ℝ), e t * ∫ u, h (M.flow p.2 p.1 t, u) ∂(β'.1 t) := by
    intro β'
    simp only [hY, hw]
    congr 1
    funext t
    exact integral_const_mul _ _
  have hYp : PsiH M h p.1 p.2 = Y p.2 := (hYeq p.2).symm
  set B : ℕ → ℝ := fun k => ∫ t in Set.Ioi (0 : ℝ),
    e t * ‖H (M.flow (q k).2 (q k).1 t) - H (M.flow p.2 p.1 t)‖ with hB
  have hBint : ∀ k, Integrable (fun t => e t * ‖H (M.flow (q k).2 (q k).1 t) - H (M.flow p.2 p.1 t)‖)
      (volume.restrict (Set.Ioi (0 : ℝ))) := by
    intro k
    refine ((integrableOn_exp M).const_mul (2 * K)).mono'
      ((he_cont.mul ((H.continuous.comp (M.flow_continuous _ _)).sub
        (H.continuous.comp (M.flow_continuous _ _))).norm).aestronglyMeasurable)
      (Eventually.of_forall fun t => ?_)
    have h1 := hHle (M.flow (q k).2 (q k).1 t)
    have h2 := hHle (M.flow p.2 p.1 t)
    rw [norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), norm_norm, mul_comm (2 * K)]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    exact (norm_sub_le _ _).trans (by linarith)
  have hBlim : Tendsto B atTop (𝓝 0) := by
    have := tendsto_integral_of_dominated_convergence (μ := volume.restrict (Set.Ioi (0 : ℝ)))
      (F := fun k t => e t * ‖H (M.flow (q k).2 (q k).1 t) - H (M.flow p.2 p.1 t)‖)
      (f := fun _ => 0) (fun t => 2 * K * e t)
      (fun k => (hBint k).aestronglyMeasurable) ((integrableOn_exp M).const_mul (2 * K))
      (fun k => Eventually.of_forall fun t => by
        have h1 := hHle (M.flow (q k).2 (q k).1 t)
        have h2 := hHle (M.flow p.2 p.1 t)
        rw [norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), norm_norm, mul_comm (2 * K)]
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        exact (norm_sub_le _ _).trans (by linarith))
      (by
        refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_)
        have hcw := hcc.flow_continuous (t, p.1, p.2) (show (0 : ℝ) ≤ t from le_of_lt ht)
        have hseq : Tendsto (fun k => (t, (q k).1, (q k).2)) atTop
            (𝓝[{z : ℝ × E × RelaxedControl U | 0 ≤ z.1}] (t, p.1, p.2)) :=
          tendsto_nhdsWithin_iff.2 ⟨tendsto_const_nhds.prodMk_nhds hq,
            Eventually.of_forall fun k => show (0 : ℝ) ≤ t from le_of_lt ht⟩
        have hfl : Tendsto (fun k => M.flow (q k).2 (q k).1 t) atTop (𝓝 (M.flow p.2 p.1 t)) :=
          hcw.tendsto.comp hseq
        have h2 := tendsto_iff_norm_sub_tendsto_zero.1 ((H.continuous.tendsto _).comp hfl)
        simpa using h2.const_mul (e t))
    simpa [hB] using this
  have hD : Tendsto (fun k => PsiH M h (q k).1 (q k).2 - Y (q k).2) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun k => ?_) hBlim
    rw [hYeq, PsiH, ← integral_sub (integrable_inner' M h hh K hK _ (M.flow_continuous _ _) _)
      (integrable_inner' M h hh K hK _ (M.flow_continuous _ _) _)]
    refine norm_integral_le_of_norm_le (hBint k) (Eventually.of_forall fun t => ?_)
    haveI := (q k).2.2
    rw [← mul_sub, norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    rw [← integral_sub]
    · have := norm_integral_le_of_norm_le_const (μ := (q k).2.1 t)
        (f := fun u => h (M.flow (q k).2 (q k).1 t, u) - h (M.flow p.2 p.1 t, u))
        (C := ‖H (M.flow (q k).2 (q k).1 t) - H (M.flow p.2 p.1 t)‖)
        (Eventually.of_forall fun u => by
          have := ContinuousMap.norm_coe_le_norm
            (H (M.flow (q k).2 (q k).1 t) - H (M.flow p.2 p.1 t)) u
          simpa [H, hc] using this)
      simpa using this
    · exact Integrable.of_bound (hh.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable K
        (Eventually.of_forall fun u => by rw [Real.norm_eq_abs]; exact hK _)
    · exact Integrable.of_bound (hh.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable K
        (Eventually.of_forall fun u => by rw [Real.norm_eq_abs]; exact hK _)
  have hYlim : Tendsto (fun k => Y (q k).2) atTop (𝓝 (Y p.2)) :=
    (hYc.tendsto _).comp ((continuous_snd.tendsto _).comp hq)
  have := hD.add hYlim
  simp only [sub_add_cancel, zero_add] at this
  show Tendsto (fun k => PsiH M h (q k).1 (q k).2) atTop (𝓝 (PsiH M h p.1 p.2))
  rw [hYp]
  exact this
theorem usc_occ (M : JumpModel E U) (b : E → ℝ) (hb_cont : Continuous b)
    (hb : M.IsUpperBounding b) (hcc : M.ContinuityCompactness b) (G : E × U → EReal)
    (hGu : UpperSemicontinuous G) (hGm : Measurable G) (c : ℝ) (hc : 0 ≤ c)
    (hGle : ∀ p, G p ≤ ((c * b p.1 : ℝ) : EReal)) :
    UpperSemicontinuous fun q : E × RelaxedControl U => erealIntegral (M.occupation q.1 q.2) G := by
  set H : E × U → EReal := fun p => G p + ((-(c * b p.1) : ℝ) : EReal) with hHdef
  have hcb : Continuous fun p : E × U => c * b p.1 := continuous_const.mul (hb_cont.comp continuous_fst)
  have hHu : UpperSemicontinuous H := by
    refine UpperSemicontinuous.add' hGu
      (continuous_coe_real_ereal.comp hcb.neg).upperSemicontinuous fun p => ?_
    exact EReal.continuousAt_add (Or.inr (EReal.coe_ne_bot _)) (Or.inr (EReal.coe_ne_top _))
  have hH0 : ∀ p, H p ≤ 0 := by
    intro p
    have := add_le_add_left (hGle p) ((-(c * b p.1) : ℝ) : EReal)
    rw [← EReal.coe_add, add_neg_cancel, EReal.coe_zero] at this
    exact this
  obtain ⟨h, hhc, hhb, hHh, hanti, hlim⟩ := exists_approx H hHu hH0
  have hK : ∀ (m : ℕ) p, |h m p| ≤ m := fun m p => by
    rw [abs_le]; exact ⟨(hhb m p).1, (hhb m p).2.trans (Nat.cast_nonneg m)⟩
  set Φ : ℕ → E × RelaxedControl U → EReal := fun m q =>
    erealIntegral (M.occupation q.1 q.2) (fun p => ((h m p + c * b p.1 : ℝ) : EReal)) with hΦ
  have hΦc : ∀ m, Continuous (Φ m) := by
    intro m
    have e : Φ m = fun q => ((PsiH M (h m) q.1 q.2 + c * PsiB M b q.1 q.2 : ℝ) : EReal) := by
      funext q
      exact occ_formula M b hb_cont hb (h m) (hhc m) m (hK m) (fun p => (hhb m p).2) c q.1 q.2
    rw [e]
    exact continuous_coe_real_ereal.comp ((continuous_PsiH M b hcc (h m) (hhc m) m
      (Nat.cast_nonneg m) (hK m)).add (continuous_const.mul (continuous_PsiB M b hcc)))
  have hpt : ∀ p, Tendsto (fun m => (((h m p + c * b p.1 : ℝ)) : EReal)) atTop (𝓝 (G p)) := by
    intro p
    have hc' := EReal.continuousAt_add (p := (H p, ((c * b p.1 : ℝ) : EReal)))
      (Or.inr (EReal.coe_ne_bot _)) (Or.inr (EReal.coe_ne_top _))
    have := hc'.tendsto.comp ((hlim p).prodMk_nhds tendsto_const_nhds)
    have eG : H p + ((c * b p.1 : ℝ) : EReal) = G p := by
      simp only [hHdef]
      rw [add_assoc, ← EReal.coe_add, neg_add_cancel, EReal.coe_zero, add_zero]
    rw [eG] at this
    refine this.congr fun m => ?_
    simp [EReal.coe_add]
  have hpanti : ∀ p, Antitone fun m => (((h m p + c * b p.1 : ℝ)) : EReal) := by
    intro p m m' hmm'
    exact EReal.coe_le_coe_iff.2 (by linarith [hanti p hmm'])
  have hlimΦ : ∀ q : E × RelaxedControl U, Tendsto (fun m => Φ m q) atTop
      (𝓝 (erealIntegral (M.occupation q.1 q.2) G)) := by
    intro q
    refine tendsto_erealIntegral_anti _ _ _ (fun m => (continuous_coe_real_ereal.comp
      ((hhc m).add hcb)).measurable) hpanti hpt ?_
    have h0nn : ∀ p, (0 : EReal) ≤ ((h 0 p + c * b p.1 : ℝ) : EReal) := by
      intro p
      have := (hhb 0 p).1
      have hbp : 0 ≤ c * b p.1 := mul_nonneg hc (hb.2.1 _)
      exact EReal.coe_nonneg.2 (by simp at this; linarith)
    have hform := occ_formula M b hb_cont hb (h 0) (hhc 0) ((0 : ℕ) : ℝ) (hK 0) (fun p => (hhb 0 p).2) c q.1 q.2
    unfold erealIntegral at hform
    have hneg' : ∀ p, ((-(((h 0 p + c * b p.1 : ℝ)) : EReal)) ⊔ 0).toENNReal = 0 := fun p => by
      rw [sup_eq_right.2 (EReal.neg_le_neg_iff.2 (h0nn p) |>.trans_eq neg_zero),
        EReal.toENNReal_zero]
    simp only [hneg', lintegral_zero, EReal.coe_ennreal_zero, neg_zero, add_zero] at hform
    intro htop
    rw [htop] at hform
    exact EReal.top_ne_coe _ hform
  have hΦanti : ∀ q, Antitone fun m => Φ m q := fun q m m' hmm' =>
    erealIntegral_mono _ fun p => hpanti p hmm'
  have heq : (fun q : E × RelaxedControl U => erealIntegral (M.occupation q.1 q.2) G) =
      fun q => ⨅ m, Φ m q := by
    funext q
    exact tendsto_nhds_unique (hlimΦ q) (tendsto_atTop_iInf (hΦanti q))
  rw [heq]
  exact upperSemicontinuous_iInf fun m => (hΦc m).upperSemicontinuous
end BauerleRiederMDP.PDMDP.PD.Us
namespace BauerleRiederMDP.PDMDP.PD
theorem usc_relaxed_L_core {E U : Type*} [TopologicalSpace E] [TopologicalSpace.MetrizableSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] [TopologicalSpace U]
    [CompactSpace U] [TopologicalSpace.MetrizableSpace U] [MeasurableSpace U] [BorelSpace U]
    (M : JumpModel E U) (b : E → ℝ) (hb_cont : Continuous b) (hb : M.IsUpperBounding b)
    (hcc : M.ContinuityCompactness b) (v : E → EReal) (hv : v ∈ IBbPlus b)
    (hvu : UpperSemicontinuous v) :
    UpperSemicontinuous fun p : E × RelaxedControl U => M.relaxedStage.L v p.1 p.2 := by
  obtain ⟨cv, hcv0, hcv⟩ := hv.2.2
  have hvle : ∀ x, v x ≤ ((cv * b x : ℝ) : EReal) := fun x => le_trans le_sup_left (hcv x)
  obtain ⟨c0, hc0, hG⟩ := Gv_le M b hb v cv hcv0 hvle
  have e : (fun p : E × RelaxedControl U => M.relaxedStage.L v p.1 p.2) =
      fun p => erealIntegral (M.occupation p.1 p.2) (Gv M v) := by
    funext p
    exact L_eq_occ M b hb v hv.1 cv hvle p.1 p.2
  rw [e]
  exact Us.usc_occ M b hb_cont hb hcc (Gv M v) (usc_Gv M b hcc v hv hvu) (measurable_Gv M v hv.1)
    c0 hc0 hG
end BauerleRiederMDP.PDMDP.PD


open MeasureTheory ProbabilityTheory Filter Topology
open BauerleRiederMDP.PDMDP
open MDPFinance.PDMDP (erealIntegral IBbPlus)

theorem solution {E U : Type*} [TopologicalSpace E] [TopologicalSpace.MetrizableSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] [TopologicalSpace U]
    [CompactSpace U] [TopologicalSpace.MetrizableSpace U] [MeasurableSpace U] [BorelSpace U]
    (M : JumpModel E U) (b : E → ℝ) (hb_cont : Continuous b) (hb : M.IsUpperBounding b)
    (hcc : M.ContinuityCompactness b) (v : E → EReal) (hv : v ∈ IBbPlus b)
    (hvu : UpperSemicontinuous v) :
    UpperSemicontinuous fun p : E × RelaxedControl U => M.relaxedStage.L v p.1 p.2 := by
  apply BauerleRiederMDP.PDMDP.PD.usc_relaxed_L_core <;> assumption
