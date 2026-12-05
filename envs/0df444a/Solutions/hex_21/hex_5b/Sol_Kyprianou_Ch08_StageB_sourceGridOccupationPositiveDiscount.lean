-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.sourceGridOccupationPositiveDiscount
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T14:07:34.596025+00:00
-- url     : https://prove2.me/submissions/c47beb59-9897-4ba1-b9bf-c5472e623c42

import Definitions.hex_a8.hex_dd.Def_Kyprianou_Ch08_SupImpulseRenewalCore
import Theorems.hex_b6.hex_5d.Thm_Kyprianou_Ch08_StageB_sourceGridOccupationResetRecurrence
import Theorems.hex_f5.hex_fb.Thm_Kyprianou_Ch08_StageB_sourceGridAndIntervalOccupationBothOrders
import Theorems.hex_1b.hex_ef.Thm_Kyprianou_Ch08_StageB_positiveGridOccupationFinite
import Theorems.hex_df.hex_81.Thm_Kyprianou_Ch08_StageB_finiteImpulseCDFRecurrenceWithSign
import Theorems.hex_f1.hex_b6.Thm_Kyprianou_Ch08_StageB_killedIntervalUpperOccupationWithSign
import Theorems.hex_5c.hex_34.Thm_Kyprianou_Ch08_StageB_source_result8_7_v2
import Theorems.hex_16.hex_df.Thm_Kyprianou_Ch08_StageB_source_result81_upper_exit_ratio
import Theorems.hex_29.hex_7b.Thm_Kyprianou_Ch08_StageB_source_result81_filtered_avram_model
import Theorems.hex_f2.hex_f0.Thm_Kyprianou_Ch08_StageB_strict_cycle_exit_payoffs_measurable
import Theorems.hex_c1.hex_e8.Thm_Kyprianou_Ch08_StageB_source_killed_interval_density_nonnegative_all_q
import Mathlib.Tactic.Linarith

set_option autoImplicit false
open Set Filter MeasureTheory ProbabilityTheory Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal Topology Classical

/-- The exact killed occupation CDF of the fixed impulse reserve grid, for
strictly positive discount; the ordinary killed intervals recur at reserve a. -/
theorem solution (Ω : Type) [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (D : SpectrallyNegativeModel Ω P)
    (ψ : ℝ → ℝ) (hψ : IsLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ)
    (W : ℝ → ℝ → ℝ) (hW : HasSourceScaleFamily ψ W)
    (q x a d y : ℝ) (hq : 0 < q) (ha : 0 < a) (hx : 0 ≤ x) (hxa : x ≤ a)
    (hd : 0 < d) (hy : 0 ≤ y) (hya : y ≤ a) (hstep : W q a < W q (a+d)) :
    let J := fun z : ℝ => ∫ t in (0 : ℝ)..z, W q t
    let C := W q (a-x) * ((J (y+d)-J y)/(W q (a+d)-W q a))-J (max (y-x) 0)
    0 ≤ C ∧ (∫⁻ t : ℝ≥0, ENNReal.ofReal (Real.exp (-q * (t : ℝ))) *
      P {w | (t : WithTop ℝ≥0) < supImpulseRuin D.X x a d w ∧ a-y ≤ supImpulseReserve D.X x a d t w}
      ∂positiveTimeLebesgue) =
    ENNReal.ofReal C := by
  intro J C
  let b := a+d
  let v := W q
  let c := a-y
  let K (C : ℝ≥0∞) (R : ℝ≥0 → ℝ) := ∫⁻ t : ℝ≥0,
    if (t : ℝ≥0∞) < C ∧ c ≤ R t then ENNReal.ofReal (Real.exp (-q * (t : ℝ))) else 0
    ∂positiveTimeLebesgue
  let F (z : ℝ) := ∫⁻ w, K (supImpulseRuin D.X z a d w) (fun t => supImpulseReserve D.X z a d t w) ∂P
  let H (z : ℝ) (w : Ω) := strictUpperCycleDiscount D.X q (a-z) b w
  let G (z : ℝ) := v (a-z) * J (y+d) / v b - J (max (y-z) 0)
  have hb : 0 < b := by dsimp [b]; linarith
  have hVn : 0 ≤ v := (hW q hq.le).2.2.1
  have hVpos : 0 < v b := (hVn a).trans_lt hstep
  have hV0 : ∀ z < 0, v z = 0 := (hW q hq.le).2.1
  have hVm : Monotone v := by
    intro i j hij
    by_cases hi : 0 ≤ i
    · exact (hW q hq.le).2.2.2.2.1 hi (hi.trans hij) hij
    · rw [hV0 i (lt_of_not_ge hi)]; exact hVn j
  have hFin (z : ℝ) : F z ≠ ⊤ := by
    let R := fun (t : ℝ≥0) (w : Ω) => (t : ℝ≥0∞) < supImpulseRuin D.X z a d w ∧
      c ≤ supImpulseReserve D.X z a d t w
    have h := positiveGridOccupationFinite P q hq R
    refine ((lt_of_eq_of_lt ?_ h) : F z < ⊤).ne
    apply lintegral_congr
    intro w
    apply lintegral_congr
    intro t
    let p := R t w
    by_cases hp : p
    · exact (if_pos hp).trans (if_pos hp).symm
    · exact (if_neg hp).trans (if_neg hp).symm
  obtain ⟨𝓕,A,hAX,_⟩ := source_result81_filtered_avram_model Ω P D ψ hψ
  have hCoef (z : ℝ) (hz : 0 ≤ z) (hza : z ≤ a) :
      (∫⁻ w, ENNReal.ofReal (H z w) ∂P) = ENNReal.ofReal (v (a-z) / v b) := by
    let HA := strictUpperCycleDiscount A.X q (a-z) b
    have hH : AEMeasurable (H z) P :=
      ((strict_cycle_exit_payoffs_measurable A.X q 0 (a-z) b
        (fun _ => A.adapted.measurable) A.rightCont).1).aemeasurable.congr (hAX.mono fun w hw => by
          let f := fun g : ℝ≥0 → ℝ => strictUpperCycleDiscount (fun t (_ : Unit) => g t) q (a-z) b ()
          change f (fun t => A.X t w) = f (fun t => D.X t w)
          rw [funext hw])
    have hN (w : Ω) : 0 ≤ H z w := by
      unfold H strictUpperCycleDiscount
      dsimp only
      split
      · unfold discountedAt; split <;> simp [Real.exp_nonneg]
      · exact le_rfl
    have hI : Integrable (H z) P := by
      apply (integrable_const (1 : ℝ)).mono' hH.aestronglyMeasurable
      exact Eventually.of_forall fun w => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hN w)]
        unfold H strictUpperCycleDiscount
        dsimp only
        split
        · unfold discountedAt
          split
          · simp
          · exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hq.le) (NNReal.coe_nonneg _))
        · exact zero_le_one
    rw [← ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall hN)]
    exact congrArg ENNReal.ofReal (source_result81_upper_exit_ratio Ω P D ψ hψ W hW q (a-z) b hq.le hb
      (by dsimp [b]; linarith))
  have hRec (z : ℝ) (hz : 0 ≤ z) (hza : z ≤ a) :
      0 ≤ G z ∧ F z = ENNReal.ofReal (G z) + ENNReal.ofReal (v (a-z) / v b) * F 0 := by
    have hr := sub_nonneg.mpr hza
    have hrb : a-z ≤ b := by dsimp [b]; linarith
    obtain ⟨U,hU,hUeq⟩ := source_result8_7_v2 Ω P D ψ W hψ hW q b (a-z) hq.le hb hr hrb
    have hD (t : ℝ) (ht : t ∈ Icc (0 : ℝ) b) : 0 ≤ killedIntervalDensity v b (a-z) t :=
      source_killed_interval_density_nonnegative_all_q Ω P D ψ hψ W hW q (a-z) b t hq.le hb hr hrb ht
    have hw := killedIntervalUpperOccupationWithSign v hVm hV0 a z y d hz hza hy hya hd.le hD
    refine ⟨hw.1,?_⟩
    have hO : U (Ici c) = ENNReal.ofReal (G z) := by rw [hUeq]; exact hw.2
    let B := shifted D.X (a-z)
    let L := fun w => K (min (tauMinus B 0 w) (tauPlus B b w)) (fun t => B t w)
    have he := sourceGridOccupationResetRecurrence Ω P D ψ hψ q z a d c hz hza ha hd
    change F z = (∫⁻ w, L w ∂P) + (∫⁻ w, ENNReal.ofReal (H z w) ∂P) * F 0 at he
    have hBoth := (sourceGridAndIntervalOccupationBothOrders Ω P D ψ hψ q z a d c hd).2
    change (∫⁻ w, L w ∂P) = ∫⁻ t : ℝ≥0, ENNReal.ofReal (Real.exp (-q * (t : ℝ))) *
      P {w | (t : WithTop ℝ≥0) < min (tauMinus B 0 w) (tauPlus B b w) ∧ c ≤ B t w}
      ∂positiveTimeLebesgue at hBoth
    have hU' := hU.2.2 (Ici c) measurableSet_Ici
    simp only [mem_Ici] at hU'
    rw [hBoth, ← hU', hO, hCoef z hz hza] at he
    exact he
  have hf := finiteImpulseCDFRecurrenceWithSign v J x a y d (F x) (F 0) (hFin x) (hFin 0)
    hVpos hstep (hVn _) (hVn _) (hRec x hx hxa).1
    (by simpa [G,max_eq_left hy] using (hRec 0 le_rfl ha.le).1)
    (hRec x hx hxa).2 (by simpa [G,max_eq_left hy] using (hRec 0 le_rfl ha.le).2)
  exact ⟨hf.1, (sourceGridAndIntervalOccupationBothOrders Ω P D ψ hψ q x a d c hd).1.symm.trans hf.2⟩
