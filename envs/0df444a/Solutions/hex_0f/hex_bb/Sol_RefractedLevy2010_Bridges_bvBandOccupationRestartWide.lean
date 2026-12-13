-- Prove2me | solution 1 for RefractedLevy2010.Bridges.bvBandOccupationRestartWide
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T12:56:51.184867+00:00
-- url     : https://prove2.me/submissions/528022af-9cda-4a98-b086-b0e8f194d165
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_c6.hex_e6.Thm_RefractedLevy2010_Bridges_boundedBandOccupationFunctional
import Theorems.hex_69.hex_fd.Thm_RefractedLevy2010_Bridges_discountedOccupationSplit
import Theorems.hex_2c.hex_12.Thm_RefractedLevy2010_Bridges_shiftedPassagePair
import Theorems.hex_11.hex_6c.Thm_RefractedLevy2010_Bridges_refractedBVPathValueMarkov
import Theorems.hex_72.hex_d1.Thm_RefractedLevy2010_Bridges_bvRefractionExistence
import Theorems.hex_27.hex_f3.Thm_RefractedLevy2010_Bridges_refractedStrictPassageStoppingTimes

open MeasureTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology Classical
noncomputable section
set_option maxHeartbeats 800000

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} [𝓕.IsRightContinuous] (X : SpectrallyNegativeLevy P 𝓕)
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (δ b q a l : ℝ) (hδ : Standing X δ) (hBV : X.BoundedVariation) (hq : 0 < q)
    (B : Set ℝ) (hB : MeasurableSet B) :
    ∃ p : ℝ → ℝ, Measurable p ∧ (∀ x, 0 ≤ p x) ∧
      (∀ x (U : ℝ≥0 → Ω → ℝ), IsSolution X δ b x U →
        occupation P U q (fun ω => min (lower U l ω) (upper U a ω)) B = ENNReal.ofReal (p x)) ∧
      ∀ x (U : ℝ≥0 → Ω → ℝ), IsSolution X δ b x U →
      ∀ (T : Ω → ℝ≥0∞) (hT : IsStoppingTime 𝓕 T) (A : Set Ω),
        MeasurableSet[hT.measurableSpace] A →
        (∀ ω, T ω < min (lower U l ω) (upper U a ω) → ω ∈ A) →
        (∀ ω ∈ A, T ω ≤ min (lower U l ω) (upper U a ω) ∧ T ω < ⊤) →
        let K := fun ω => min (lower U l ω) (upper U a ω)
        occupation P U q K B = occupation P U q (fun ω => min (T ω) (K ω)) B +
          ENNReal.ofReal (∫ ω in A, Real.exp (-q*(T ω).toReal)*p (U (T ω).toNNReal ω) ∂P) := by
  letI := X.isProbability
  obtain ⟨C,G,hC,hG,hGb,hGe⟩ := Bridges.boundedBandOccupationFunctional q a l hq B hB
  have hGb' : ∀ f, ‖G f‖ ≤ 1 := fun f => by
    simpa only [Real.norm_eq_abs,abs_of_nonneg (hGb f).1] using (hGb f).2
  obtain ⟨p,hp,hinitial,hrestart⟩ := Bridges.refractedBVPathValueMarkov X δ b hδ hBV G hG hGb'
  have hInitialMeas (U : ℝ≥0 → Ω → ℝ) (hU : Regular U) :
      Measurable (fun ω => G (fun t => U t ω)) :=
    hG.comp (measurable_pi_lambda _ fun t => hU.1.comp (measurable_const.prodMk measurable_id))
  have hpn (y : ℝ) : 0 ≤ C*p y := by
    obtain ⟨U,hU,_⟩ := Bridges.bvRefractionExistence X hcomplete δ b y hδ hBV
    rw [hinitial y U hU]
    exact mul_nonneg hC.le (integral_nonneg (fun _ => (hGb _).1))
  refine ⟨fun y => C*p y,hp.const_mul C,hpn,?_ ,?_⟩
  · intro x U hU
    dsimp only
    rw [hinitial x U hU,← integral_const_mul,
      ofReal_integral_eq_lintegral_ofReal ((integrable_const (C : ℝ)).mono'
        (((hInitialMeas U hU.2.1).const_mul C).aestronglyMeasurable)
        (Eventually.of_forall fun ω => by
          have h := hGb' (fun t => U t ω)
          rw [norm_mul,Real.norm_eq_abs,abs_of_pos hC]
          exact (mul_le_mul_of_nonneg_left h hC.le).trans_eq (mul_one C)))
        (Eventually.of_forall fun ω => mul_nonneg hC.le (hGb _).1)]
    unfold occupation
    apply lintegral_congr
    intro ω
    exact hGe (fun t => U t ω) (hU.2.1.2.1 ω)
  · intro x U hU T hTs A hA hIncludes hWithin K
    have hAm : MeasurableSet A := hTs.measurableSpace_le _ hA
    have hAF (ω : Ω) (hw : ω ∈ A) : T ω < ⊤ := (hWithin ω hw).2
    let F (ω : Ω) (s : ℝ≥0) := U ((T ω).toNNReal+s) ω
    let E (ω : Ω) := Real.exp (-q*(T ω).toReal)
    have hTm := hTs.measurable.mono hTs.measurableSpace_le le_rfl
    have hFm : Measurable F := measurable_pi_lambda _ fun s =>
      hU.2.1.1.comp ((hTm.ennreal_toNNReal.add_const s).prodMk measurable_id)
    have hEm : Measurable E := (measurable_const.mul hTm.ennreal_toReal).exp
    let J (ω : Ω) := E ω*(C*G (F ω))
    have hJm : Measurable J := hEm.mul ((hG.comp hFm).const_mul C)
    have hJb (ω : Ω) : 0 ≤ J ω ∧ J ω ≤ C := by
      have he : E ω ≤ 1 := Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hq.le) ENNReal.toReal_nonneg)
      have he₀ : 0 ≤ E ω := (Real.exp_pos _).le
      have hg₀ := (hGb (F ω)).1
      have hCG := mul_nonneg hC.le hg₀
      refine ⟨mul_nonneg he₀ hCG,?_⟩
      exact (mul_le_of_le_one_left hCG he).trans ((mul_le_of_le_one_right hC.le (hGb _).2))
    have hJi : Integrable J (P.restrict A) := (integrable_const C).mono' hJm.aestronglyMeasurable
      (Eventually.of_forall fun ω => by simpa only [Real.norm_eq_abs,abs_of_nonneg (hJb ω).1] using (hJb ω).2)
    have hφ : (∫ ω in A,J ω ∂P) = ∫ ω in A,E ω*(C*p (U (T ω).toNNReal ω)) ∂P := by
      have HH := congrArg (C * ·) (hrestart x U hU T hTs A hA hAF q hq.le)
      rw [← integral_const_mul,← integral_const_mul] at HH
      simpa only [J,E,F,mul_left_comm,mul_assoc] using HH
    rw [← hφ,ofReal_integral_eq_lintegral_ofReal hJi (Eventually.of_forall fun ω => (hJb ω).1),
      ← lintegral_indicator hAm]
    unfold occupation
    rw [← lintegral_add_right _ (hJm.ennreal_ofReal.indicator hAm)]
    apply lintegral_congr
    intro ω
    let τ := (T ω).toNNReal
    let K' := min (lower (fun t => U (τ+t)) l ω) (upper (fun t => U (τ+t)) a ω)
    have hRight (s : ℝ≥0) : ContinuousWithinAt (F ω) (Ici s) s :=
      (hU.2.1.2.1 ω (τ+s)).comp (f := fun t : ℝ≥0 => τ+t)
        (continuous_const.add continuous_id).continuousWithinAt
        (fun _ ht => add_le_add_right (mem_Ici.mp ht) _)
    have hTmR (hw : T ω < K ω) : T ω = ENNReal.ofReal (T ω).toReal := by
      rw [ENNReal.ofReal_toReal (hAF ω (hIncludes ω hw)).ne]
    have hShift (ht : T ω ≤ K ω) (hTf : T ω < ⊤) : K ω = (τ : ℝ≥0∞) + K' := by
      have hτ : (τ : ℝ≥0∞) = T ω := ENNReal.coe_toNNReal hTf.ne
      have hB := le_min_iff.mp ht
      obtain ⟨h1,h2⟩ := Bridges.shiftedPassagePair U ω (hU.2.1.2.1 ω) a l τ
        (hτ.trans_le hB.2) (hτ.trans_le hB.1)
      change upper U a ω = (τ : ℝ≥0∞) + upper (fun t => U (τ+t)) a ω at h1
      change lower U l ω = (τ : ℝ≥0∞) + lower (fun t => U (τ+t)) l ω at h2
      dsimp only [K,K']
      rw [h1,h2]
      rcases le_total (lower (fun t => U (τ+t)) l ω) (upper (fun t => U (τ+t)) a ω) with H|H
      · rw [min_eq_left H,min_eq_left (add_le_add_right H _)]
      · rw [min_eq_right H,min_eq_right (add_le_add_right H _)]
    have hKr (hw : T ω < K ω) (v : ℝ) (hv : 0 < v) :
        ENNReal.ofReal ((T ω).toReal+v) < K ω ↔ ENNReal.ofReal v < K' := by
      have hTf := hAF ω (hIncludes ω hw)
      have hτ : (τ : ℝ≥0∞) = T ω := ENNReal.coe_toNNReal hTf.ne
      have hE' : ENNReal.ofReal ((T ω).toReal+v) = (τ : ℝ≥0∞) + ENNReal.ofReal v := by
        rw [ENNReal.ofReal_add ENNReal.toReal_nonneg hv.le,← hTmR hw,hτ]
      rw [hE',hShift hw.le hTf,ENNReal.add_lt_add_iff_left ENNReal.coe_ne_top]
    have hsplit := Bridges.discountedOccupationSplit (fun t : ℝ => U t.toNNReal ω)
      (hU.2.1.1.comp (measurable_real_toNNReal.prodMk measurable_const)) B hB q
      (T ω) (K ω) (T ω).toReal ENNReal.toReal_nonneg K' hTmR hKr
    rw [hsplit]
    congr 1
    by_cases hw : T ω < K ω
    · rw [if_pos hw, indicator_of_mem (hIncludes ω hw)]
      have hevals (v : ℝ) (hv : v ∈ Ioi (0 : ℝ)) :
          ((T ω).toReal+v).toNNReal = τ + v.toNNReal :=
        by simpa only [ENNReal.toNNReal_toReal_eq,τ] using
          (Real.toNNReal_add (r := (T ω).toReal) (p := v) ENNReal.toReal_nonneg hv.le)
      have hR' : (∫⁻ t in Ioi (0 : ℝ),
          if U ((T ω).toReal+t).toNNReal ω ∈ B ∧ ENNReal.ofReal t < K' then
            ENNReal.ofReal (Real.exp (-q*t)) else 0) = ENNReal.ofReal (C*G (F ω)) := by
        refine (lintegral_congr_ae ?_).trans (hGe (F ω) hRight)
        filter_upwards [ae_restrict_mem measurableSet_Ioi (μ := volume)] with t ht
        rw [hevals t ht]
        rfl
      rw [hR']
      change ENNReal.ofReal (E ω) * ENNReal.ofReal (C*G (F ω)) =
        ENNReal.ofReal (E ω*(C*G (F ω)))
      exact (ENNReal.ofReal_mul (Real.exp_pos _).le).symm
    · rw [if_neg hw]
      by_cases hIn : ω ∈ A
      · rw [indicator_of_mem hIn]
        obtain ⟨hLe,hFin⟩ := hWithin ω hIn
        have hTie : T ω = K ω := le_antisymm hLe (le_of_not_gt hw)
        have hShift' := hShift hLe hFin
        have hτ : (τ : ℝ≥0∞) = T ω := ENNReal.coe_toNNReal hFin.ne
        have h0 : K' = 0 := by
          have hEq : (τ : ℝ≥0∞)+K' = (τ : ℝ≥0∞)+0 :=
            hShift'.symm.trans (hTie.symm.trans (by rw [hτ,add_zero]))
          exact (ENNReal.add_right_inj ENNReal.coe_ne_top).mp hEq
        have hG0 : ENNReal.ofReal (C*G (F ω)) = 0 := by
          rw [← hGe (F ω) hRight]
          change (∫⁻ t in Ioi (0 : ℝ),
            if F ω t.toNNReal ∈ B ∧ ENNReal.ofReal t < K' then
            ENNReal.ofReal (Real.exp (-q*t)) else 0) = 0
          simp [h0]
        change 0 = ENNReal.ofReal (E ω*(C*G (F ω)))
        rw [ENNReal.ofReal_mul (Real.exp_pos _).le,hG0,mul_zero]
      · rw [indicator_of_notMem hIn]
