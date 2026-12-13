-- Prove2me | solution 1 for RefractedLevy2010.Bridges.classicalUpperRestartInner
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T12:18:40.769266+00:00
-- url     : https://prove2.me/submissions/d1a8128c-e4c3-4cbc-84f7-7cd5ee6bc028

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_e8.hex_a7.Thm_RefractedLevy2010_Bridges_classicalUpperExitExact
import Theorems.hex_90.hex_6e.Thm_RefractedLevy2010_Bridges_classicalProcessGeometry
import Theorems.hex_27.hex_f3.Thm_RefractedLevy2010_Bridges_refractedStrictPassageStoppingTimes
import Theorems.hex_bc.hex_57.Thm_RefractedLevy2010_Bridges_finiteRuinAtBoundary
import Theorems.hex_b3.hex_50.Thm_RefractedLevy2010_Bridges_discountedHeightPathSplit
import Theorems.hex_f3.hex_35.Thm_RefractedLevy2010_Bridges_extendedStoppedFutureProduct
import Theorems.hex_b5.hex_29.Thm_RefractedLevy2010_Bridges_rightContinuousProgressive
import Theorems.hex_36.hex_39.Thm_RefractedLevy2010_Bridges_boundedRestartIntegral
import Theorems.hex_0b.hex_c1.Thm_RefractedLevy2010_Bridges_upperExitPathFunctional

open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology
noncomputable section
set_option maxHeartbeats 700000

private theorem exitValueIf {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (q : ℝ) (H L : Ω → ℝ≥0∞) :
    exitValue P q H {ω | H ω < L ω} =
      ∫ ω, if H ω < L ω then Real.exp (-q*(H ω).toReal) else 0 ∂P := by
  unfold exitValue
  apply integral_congr_ae
  refine Eventually.of_forall fun ω => ?_
  by_cases h : H ω < L ω
  · simp [h,h.trans_le le_top]
  · simp [h]

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    [𝓕.IsRightContinuous] (hX : ¬ (X.BoundedVariation ∧ X.drift ≤ 0))
    (q : ℝ) (hq : 0 ≤ q) (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (m t : ℝ) (hm : 0 ≤ m) (ht : 0 < t) :
    let U := baseProcess X 0
    let T := lower U 0
    let H := upper U t
    W m / W (m+t) = W 0 / W t +
      (∫ ω, if T ω < H ω then Real.exp (-q*(T ω).toReal)*W (m+U (T ω).toNNReal ω) else 0 ∂P) / W (m+t) := by
  classical
  letI := X.isProbability
  let U := baseProcess X 0
  let T := lower U 0
  let H := upper U t
  let L := lower U (-m)
  let A := {ω | T ω < H ω}
  let Z (ω : Ω) (s : ℝ≥0) := X.X s ω
  let Y (ω : Ω) (s : ℝ≥0) := X.X ((T ω).toNNReal+s) ω-X.X (T ω).toNNReal ω
  obtain ⟨hU,hR,_,_,_,_⟩ := Bridges.classicalProcessGeometry X 0
  obtain ⟨hHs,hTs⟩ := Bridges.refractedStrictPassageStoppingTimes 𝓕 U hU hR t
  have hTs : IsStoppingTime 𝓕 T :=
    (Bridges.refractedStrictPassageStoppingTimes 𝓕 U hU hR 0).2
  have hHs : IsStoppingTime 𝓕 H := hHs
  have hH : Measurable H := hHs.measurable.mono hHs.measurableSpace_le le_rfl
  have hT : Measurable T := hTs.measurable.mono hTs.measurableSpace_le le_rfl
  have hA : MeasurableSet[hTs.measurableSpace] A := by
    have he : A = {ω | T ω ≤ H ω} \ {ω | T ω = H ω} := by
      ext ω
      change T ω < H ω ↔ T ω ≤ H ω ∧ T ω ≠ H ω
      exact lt_iff_le_and_ne
    rw [he]
    exact (hTs.measurableSet_le_stopping_time hHs).diff (hTs.measurableSet_eq_stopping_time hHs)
  have hAm : MeasurableSet A := hTs.measurableSpace_le _ hA
  have hAF (ω : Ω) (hω : ω ∈ A) : T ω < ∞ := lt_of_lt_of_le hω le_top
  let B : Ω → ℝ≥0 × ℝ := fun ω => ((T ω).toNNReal, m+stoppedValue U T ω)
  have hB : Measurable[hTs.measurableSpace] B :=
    hTs.measurable.ennreal_toNNReal.prodMk
      (measurable_const.add (measurable_stoppedValue
        (Bridges.rightContinuousProgressive 𝓕 U hU hR.2.1) hTs))
  have hBm := hB.mono hTs.measurableSpace_le le_rfl
  have hZ : Measurable Z := measurable_pi_lambda _ fun s => (X.adapted s).mono (𝓕.le s) le_rfl
  have hYm : Measurable Y := by
    apply measurable_pi_lambda
    intro s
    have hXm : Measurable (Function.uncurry X.X) := by
      have he : U = X.X := by funext t ω; simp [U,baseProcess]
      exact he ▸ hR.1
    exact (hXm.comp ((hT.ennreal_toNNReal.add_const s).prodMk measurable_id)).sub
      (hXm.comp (hT.ennreal_toNNReal.prodMk measurable_id))
  have hLaw := Bridges.extendedStoppedFutureProduct X T hTs A hA hAF B hB
  let Q := P.map Z
  haveI : IsFiniteMeasure Q := Measure.isFiniteMeasure_map P Z
  obtain ⟨G,hG,hGb,hGForm⟩ := Bridges.upperExitPathFunctional q (m+t) 0 hq
  let g (p : (ℝ≥0 × ℝ) × (ℝ≥0 → ℝ)) :=
    Real.exp (-q*(p.1.1 : ℝ)) * G (p.1.2,p.2)
  have hg : Measurable g :=
    (measurable_const.mul (NNReal.continuous_coe.measurable.comp
      (measurable_fst.comp measurable_fst))).exp.mul
        (hG.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  have hgb (p : (ℝ≥0 × ℝ) × (ℝ≥0 → ℝ)) : ‖g p‖ ≤ 1 := by
    have hp : Real.exp (-q*(p.1.1 : ℝ)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hq) p.1.1.coe_nonneg)
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (hGb _).1)]
    exact mul_le_one₀ hp (hGb _).1 (hGb _).2
  have hRes := Bridges.boundedRestartIntegral (P.restrict A) Q B Y hBm hYm hLaw g hg hgb
  have hApos (ω : Ω) (hw : ω ∈ A) :
      stoppedValue U T ω = U (T ω).toNNReal ω ∧ U (T ω).toNNReal ω ≤ 0 := by
    have hn : T ω ≠ ∞ := (hAF ω hw).ne
    have he : T ω = ((T ω).toNNReal : ℝ≥0∞) := (ENNReal.coe_toNNReal hn).symm
    have hs : (T ω).untopA = (T ω).toNNReal := by
      conv_lhs => rw [he]
      rfl
    refine ⟨by simp [stoppedValue,hs],?_⟩
    exact (Bridges.finiteRuinAtBoundary U ω (hR.2.1 ω)
      (by simp [U,baseProcess,X.X_zero]) (T ω).toNNReal he).1
  have hStart (ω : Ω) (hw : ω ∈ A) : (B ω).2 ≤ m+t := by
    change m + stoppedValue U T ω ≤ m+t
    rw [(hApos ω hw).1]
    linarith [(hApos ω hw).2]
  have hGK (r : ℝ) (hr : r ≤ m+t) :
      (∫ z, G (r,z) ∂Q) = W r / W (m+t) := by
    have hmG : Measurable (fun z => G (r,z)) :=
      hG.comp (measurable_const.prodMk measurable_id)
    change (∫ z, G (r,z) ∂(P.map Z)) = _
    rw [integral_map hZ.aemeasurable hmG.aestronglyMeasurable]
    have Hex := Bridges.classicalUpperExitExact X hX q hq W hW (m+t)
      (add_pos_of_nonneg_of_pos hm ht) r hr
    dsimp only at Hex
    rw [exitValueIf] at Hex
    rw [← Hex]
    apply integral_congr_ae
    refine Eventually.of_forall fun ω => ?_
    exact hGForm r (Z ω) (X.rightCont ω)
  have hOut : (∫ ω, (∫ z, g (B ω,z) ∂Q) ∂(P.restrict A)) =
      (∫ ω, Real.exp (-q*(T ω).toReal) * (W (m+U (T ω).toNNReal ω) / W (m+t)) ∂(P.restrict A)) := by
    apply integral_congr_ae
    refine (ae_restrict_iff' hAm).2 <| Eventually.of_forall fun ω hω => ?_
    change (∫ z, Real.exp (-q*(T ω).toReal)*G ((B ω).2,z) ∂Q) = _
    rw [integral_const_mul,hGK _ (hStart ω hω)]
    simp only [B,(hApos ω hω).1]
  have hShift (ω : Ω) (hw : ω ∈ A) :
      G ((B ω).2,Y ω) =
        if upper (fun s => U ((T ω).toNNReal+s)) t ω <
          lower (fun s => U ((T ω).toNNReal+s)) (-m) ω then
          Real.exp (-q*(upper (fun s => U ((T ω).toNNReal+s)) t ω).toReal) else 0 := by
    have hh (r : ℝ≥0) : ContinuousWithinAt (Y ω) (Ici r) r :=
      (((X.rightCont ω ((T ω).toNNReal+r)).comp
        (f := fun s : ℝ≥0 => (T ω).toNNReal+s)
        (continuous_const.add continuous_id).continuousWithinAt
        (fun _ hs => add_le_add_right (mem_Ici.mp hs) _)).sub continuousWithinAt_const)
    have hC (s : ℝ≥0) : (B ω).2+Y ω s = m+U ((T ω).toNNReal+s) ω := by
      simp only [B,Y,(hApos ω hw).1,U,baseProcess,zero_add]
      ring
    have he := hGForm (B ω).2 (Y ω) hh
    simp_rw [hC] at he
    simpa only [upper,lower,add_lt_add_iff_left,show (0 : ℝ) = m+(-m) by ring] using he
  have hIn : (∫ ω, g (B ω,Y ω) ∂(P.restrict A)) =
      ∫ ω, if T ω < H ω then Real.exp (-q*(T ω).toReal) *
        (if upper (fun s => U ((T ω).toNNReal+s)) t ω <
          lower (fun s => U ((T ω).toNNReal+s)) (-m) ω then
          Real.exp (-q*(upper (fun s => U ((T ω).toNNReal+s)) t ω).toReal) else 0) else 0 ∂P := by
    rw [← integral_indicator hAm]
    apply integral_congr_ae
    refine Eventually.of_forall fun ω => ?_
    dsimp only
    by_cases hw : ω ∈ A
    · rw [indicator_of_mem hw]
      change Real.exp (-q*(T ω).toReal)*G ((B ω).2,Y ω) = _
      rw [hShift ω hw,if_pos (show T ω < H ω from hw)]
    · rw [indicator_of_notMem hw,if_neg (show ¬ T ω < H ω from hw)]
  have hOut2 : (∫ ω, Real.exp (-q*(T ω).toReal) * (W (m+U (T ω).toNNReal ω) / W (m+t))
      ∂(P.restrict A)) =
      (∫ ω, if T ω < H ω then Real.exp (-q*(T ω).toReal)*W (m+U (T ω).toNNReal ω)
        else 0 ∂P) / W (m+t) := by
    simp_rw [← mul_div_assoc]
    rw [integral_div,← integral_indicator hAm]
    congr 1
    apply integral_congr_ae
    refine Eventually.of_forall fun ω => ?_
    dsimp only
    by_cases hw : ω ∈ A
    · rw [indicator_of_mem hw,if_pos (show T ω < H ω from hw)]
    · rw [indicator_of_notMem hw,if_neg (show ¬ T ω < H ω from hw)]
  rw [hIn,hOut,hOut2] at hRes
  have hOuter := Bridges.classicalUpperExitExact X hX q hq W hW (m+t)
    (add_pos_of_nonneg_of_pos hm ht) m (le_add_of_nonneg_right ht.le)
  have hInner := Bridges.classicalUpperExitExact X hX q hq W hW t ht 0 ht.le
  have hUo : upper (baseProcess X m) (m+t) = H := by
    funext ω
    simp only [upper,H,U,baseProcess,zero_add,add_lt_add_iff_left]
  have hLo : lower (baseProcess X m) 0 = L := by
    funext ω
    have he (s : ℝ≥0) : m+X.X s ω < 0 ↔ X.X s ω < -m := by constructor <;> intro h <;> linarith
    simp only [lower,L,U,baseProcess,zero_add,he]
  dsimp only at hOuter hInner
  rw [hUo,hLo,exitValueIf] at hOuter
  rw [exitValueIf] at hInner
  change (∫ ω, if H ω < T ω then Real.exp (-q*(H ω).toReal) else 0 ∂P) = W 0/W t at hInner
  change W m/W (m+t) = W 0/W t +
    (∫ ω, if T ω < H ω then Real.exp (-q*(T ω).toReal)*W (m+U (T ω).toNNReal ω) else 0 ∂P) / W (m+t)
  rw [← hOuter,← hInner,← hRes]
  let f₁ : Ω → ℝ := fun ω => if H ω < T ω then Real.exp (-q*(H ω).toReal) else 0
  have hfI : Integrable f₁ P := (integrable_const (1 : ℝ)).mono
    (((measurable_const.mul hH.ennreal_toReal).exp).ite (measurableSet_lt hH hT)
      measurable_const).aestronglyMeasurable
    (Eventually.of_forall fun ω => by
      by_cases h : H ω < T ω
      · simpa only [f₁,if_pos h,Real.norm_eq_abs,abs_of_nonneg (Real.exp_pos _).le,abs_one] using
          Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hq) ENNReal.toReal_nonneg)
      · simp [f₁,h])
  have hgI : Integrable (fun ω => g (B ω,Y ω)) (P.restrict A) :=
    (integrable_const (1 : ℝ)).mono (hg.comp (hBm.prodMk hYm)).aestronglyMeasurable
      (Eventually.of_forall fun ω => by simpa using hgb (B ω,Y ω))
  -- Use the integrable indicator form of the restarted payoff before adding expectations.
  have hgInd := (integrable_indicator_iff hAm).2 hgI
  rw [← integral_indicator hAm] at hIn
  rw [← hIn,← integral_add hfI hgInd]
  apply integral_congr_ae
  refine Eventually.of_forall fun ω => ?_
  have hP := Bridges.discountedHeightPathSplit U ω (hR.2.1 ω) t (-m) 0 q
    (by linarith) ht (by simp [U,baseProcess,X.X_zero]) (by simp [U,baseProcess,X.X_zero,ht.le])
  dsimp only
  by_cases hw : ω ∈ A
  · rw [indicator_of_mem hw]
    change (if H ω < L ω then Real.exp (-q*(H ω).toReal) else 0) =
      f₁ ω + Real.exp (-q*(T ω).toReal)*G ((B ω).2,Y ω)
    rw [hShift ω hw]
    change _ = (if H ω < T ω then Real.exp (-q*(H ω).toReal) else 0) + _
    dsimp only at hP
    simpa only [H,L,T,if_pos (show T ω < H ω from hw)] using hP
  · rw [indicator_of_notMem hw]
    dsimp only at hP
    simpa only [H,L,T,f₁,if_neg (show ¬ T ω < H ω from hw)] using hP
