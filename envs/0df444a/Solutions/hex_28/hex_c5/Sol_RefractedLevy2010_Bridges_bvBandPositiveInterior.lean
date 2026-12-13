-- Prove2me | solution 1 for RefractedLevy2010.Bridges.bvBandPositiveInterior
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T13:15:33.318005+00:00
-- url     : https://prove2.me/submissions/cab54501-dbe3-4b30-a92e-0c44e3a22ff5
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_0f.hex_bb.Thm_RefractedLevy2010_Bridges_bvBandOccupationRestartWide
import Theorems.hex_bc.hex_df.Thm_RefractedLevy2010_Bridges_bvBandBelowScalar
import Theorems.hex_a7.hex_b1.Thm_RefractedLevy2010_Bridges_bvBandOccupationAboveRaw
import Theorems.hex_ce.hex_a4.Thm_RefractedLevy2010_Bridges_bvBandRestartScalar
import Theorems.hex_32.hex_3f.Thm_RefractedLevy2010_Bridges_bandKernelSplitIntegral
import Theorems.hex_79.hex_56.Thm_RefractedLevy2010_Bridges_bvBandOccupationAlgebra
import Theorems.hex_7b.hex_dc.Thm_RefractedLevy2010_Bridges_shiftedClassicalBandRealMass
import Theorems.hex_72.hex_d1.Thm_RefractedLevy2010_Bridges_bvRefractionExistence
import Theorems.hex_81.hex_47.Thm_RefractedLevy2010_Bridges_refractedKernelBandShape
import Theorems.hex_11.hex_24.Thm_RefractedLevy2010_Bridges_classicalScaleGlobalShape
import Theorems.hex_c4.hex_7c.Thm_RefractedLevy2010_Bridges_bvScaleOriginExact
import Theorems.hex_d8.hex_32.Thm_RefractedLevy2010_Bridges_scalePositiveOnInterior
import Theorems.hex_3e.hex_49.Thm_RefractedLevy2010_Bridges_subtractDeterministicDrift

open MeasureTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1200000

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} [𝓕.IsRightContinuous] (X : SpectrallyNegativeLevy P 𝓕)
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (δ b q a x : ℝ) (hδ : Standing X δ) (hBV : X.BoundedVariation) (hq : 0 < q)
    (hb : 0 < b) (hba : b < a) (hx : 0 ≤ x) (hxa : x ≤ a)
    (W V : ℝ → ℝ) (hW : IsScaleFunction X q W) (hV : IsScale (fun θ => X.ψ θ-δ*θ) q V)
    (U : ℝ≥0 → Ω → ℝ) (hU : IsSolution X δ b x U) :
    HasDensity P U q (fun ω => min (lower U 0 ω) (upper U a ω))
      (bandDensity W V δ b a x) := by
  letI := X.isProbability
  let w' (y : ℝ) := w W V δ b y 0
  have hno : ¬ (X.BoundedVariation ∧ X.drift ≤ 0) := fun h => (hδ.1.trans (hδ.2 hBV)).not_ge h.2
  obtain ⟨hWm,hWmon,hWn⟩ := Bridges.classicalScaleGlobalShape W hW.1 hW.2.1 hW.2.2.1 hW.2.2.2.1
  obtain ⟨hVm,hVmon,hVn⟩ := Bridges.classicalScaleGlobalShape V hV.1 hV.2.1 hV.2.2.1 hV.2.2.2.1
  have hWa := Bridges.scalePositiveOnInterior X hno q hq.le W hW a (hb.trans hba)
  have hwa : 0 < w' a := by
    have hI : 0 ≤ ∫ z in b..a,V (a-z)*deriv W z :=
      intervalIntegral.integral_nonneg hba.le (fun z _ => mul_nonneg (hVn _) hWmon.deriv_nonneg)
    simpa only [w',w,sub_zero] using hWa.trans_le (le_add_of_nonneg_right (mul_nonneg hδ.1.le hI))
  obtain ⟨Y,_,hσ,hν,hψ,hdY⟩ := Bridges.subtractDeterministicDrift X δ
  have hYd : 0 < Y.drift := by rw [hdY]; exact sub_pos.mpr (hδ.2 hBV)
  have hYno : ¬ (Y.BoundedVariation ∧ Y.drift ≤ 0) := fun h => hYd.not_ge h.2
  have hYbv : Y.BoundedVariation := by
    simpa only [SpectrallyNegativeLevy.BoundedVariation,hσ,hν] using hBV
  have hVY : IsScaleFunction Y q V := by
    refine ⟨hV.1,hV.2.1,hV.2.2.1,hV.2.2.2.1,?_⟩
    intro θ hθ H
    simpa only [hψ,neg_mul] using hV.2.2.2.2 θ hθ (by simpa only [hψ] using H)
  have hV0 : 0 < V 0 := by rw [Bridges.bvScaleOriginExact Y q hq.le hYbv hYd V hVY]; positivity
  have hVa : 0 < V (a-b) := hV0.trans_le (hVmon (sub_nonneg.mpr hba.le))
  let d (y : ℝ) := w' x/w' a*kernel W V δ b a y - kernel W V δ b x y
  have hD : bandDensity W V δ b a x = (Icc 0 a).indicator d := by
    funext y
    by_cases hy : 0 ≤ y ∧ y ≤ a <;> simp [bandDensity,d,w',hy]
  have hK (t : ℝ) (ht : t ∈ Icc 0 a) := Bridges.refractedKernelBandShape X hno q δ b t a
    hq.le hδ.1.le hb.le ht.1 ht.2 W V hW hV
  have hd : Measurable d :=
    (((hK a ⟨(hb.trans hba).le,le_rfl⟩).1).const_mul _).sub (hK x ⟨hx,hxa⟩).1
  have hIntd : IntegrableOn d (Icc 0 a) := by
    have hbnd (t : ℝ) (ht : t ∈ Icc 0 a) : IntegrableOn (kernel W V δ b t) (Icc 0 a) := by
      have A := Bridges.bandKernelSplitIntegral X hno q δ b a hq.le hδ.1.le hb.le hba.le W V hW hV
        Set.univ MeasurableSet.univ t ht
      simpa only [univ_inter] using A.1
    exact ((hbnd a ⟨(hb.trans hba).le,le_rfl⟩).const_mul _).sub (hbnd x ⟨hx,hxa⟩)
  have hInt : Integrable (bandDensity W V δ b a x) volume := hD ▸ hIntd.integrable_indicator measurableSet_Icc
  have hMass (B : Set ℝ) (hB : MeasurableSet B) :
      0 ≤ (∫ y in B, bandDensity W V δ b a x y) ∧
      occupation P U q (fun ω => min (lower U 0 ω) (upper U a ω)) B =
        ENNReal.ofReal (∫ y in B, bandDensity W V δ b a x y) := by
    let D := B ∩ Icc 0 b
    let E := B ∩ Ioc b a
    let M := B ∩ Icc 0 a
    let k (t : ℝ) := ∫ y in M,kernel W V δ b t y
    have hDsub : D ⊆ Icc 0 b := inter_subset_right
    obtain ⟨p,hPm,hPN,hP,hRest⟩ :=
      Bridges.bvBandOccupationRestartWide X hcomplete δ b q a 0 hδ hBV hq B hB
    let R := ((∫ y in D,W (b-y))+p b)/W b
    have hLow := Bridges.bvBandBelowScalar X hcomplete δ b q a hδ hBV hq hb hba W hW B hB p hPN hP hRest
    have hK' (t : ℝ) (ht : t ∈ Icc 0 a) :=
      Bridges.bandKernelSplitIntegral X hno q δ b a hq.le hδ.1.le hb.le hba.le W V hW hV B hB t ht
    have hBelow (t : ℝ) (ht : 0 ≤ t) (htb : t ≤ b) : p t = w' t*R-k t := by
      rw [hLow t htb]
      rw [show k t = ∫ y in D,W (t-y) from (hK' t ⟨ht,htb.trans hba.le⟩).2.2.2 htb]
      have hs : w' t = W t := by
        simpa only [w',sub_zero] using (hK t ⟨ht,htb.trans hba.le⟩).2.2.2 0 ⟨le_rfl,hb.le⟩ htb
      rw [hs]
    have hAbove (t : ℝ) (hbt : b ≤ t) (hta : t ≤ a) :
        p t = (V (t-b)/V (a-b))*k a-k t + (w' t-(V (t-b)/V (a-b))*w' a)*R := by
      obtain ⟨Ut,hUt,_⟩ := Bridges.bvRefractionExistence X hcomplete δ b t hδ hBV
      have hRaw := Bridges.bvBandOccupationAboveRaw X δ b q a t hδ hBV hq hb.le hba hbt hta
        V hV B hB Ut hUt p (hP t Ut hUt) (hRest t Ut hUt)
      have hMark (ω : Ω) : 0 ≤ Real.exp (-q*(lower Ut b ω).toReal)*p (Ut (lower Ut b ω).toNNReal ω) :=
        mul_nonneg (Real.exp_pos _).le (hPN _)
      have hmN : 0 ≤ ∫ ω in {ω | lower Ut b ω < upper Ut a ω},
          Real.exp (-q*(lower Ut b ω).toReal)*p (Ut (lower Ut b ω).toNNReal ω) ∂P :=
        integral_nonneg hMark
      obtain ⟨hShift,hN⟩ := Bridges.shiftedClassicalBandRealMass Y hYno q hq.le V hVY a b t hba hbt hta B hB
      rw [hShift,← ENNReal.ofReal_add hN hmN] at hRaw
      have he := (ENNReal.ofReal_eq_ofReal_iff (hPN t) (add_nonneg hN hmN)).mp hRaw
      have hRestMark := Bridges.bvBandRestartScalar X hcomplete δ b q a t hδ hBV hq.le hb.le
        hba hbt hta W V hW hV D (hB.inter measurableSet_Icc) hDsub Ut hUt p R hLow
      rw [hRestMark, integral_sub (hK' t ⟨hb.le.trans hbt,hta⟩).2.1
        ((hK' a ⟨(hb.trans hba).le,le_rfl⟩).2.1.const_mul _),integral_const_mul] at he
      rw [he]
      dsimp only [k]
      rw [(hK' a ⟨(hb.trans hba).le,le_rfl⟩).2.2.1,
        (hK' t ⟨hb.le.trans hbt,hta⟩).2.2.1]
      dsimp [w',D,E]
      ring
    have hBeta : V (b-b)/V (a-b) ≠ 0 := by rw [sub_self]; exact div_ne_zero hV0.ne' hVa.ne'
    have hBoundary := hAbove b le_rfl hba.le
    have hR : R = k a/w' a := by
      rw [hBelow b hb.le le_rfl] at hBoundary
      have hZero : (V (b-b)/V (a-b))*(k a-w' a*R)=0 := by linear_combination -hBoundary
      exact (eq_div_iff hwa.ne').2 (by nlinarith [(mul_eq_zero.mp hZero).resolve_left hBeta])
    have hFinal : p x = w' x/w' a*k a-k x := by
      by_cases hxb : x ≤ b
      · rw [hBelow x hx hxb,hR]; ring
      · rw [hAbove x (le_of_not_ge hxb) hxa,hR]
        field_simp [hwa.ne']
        <;> ring
    have hIntegral : (∫ y in B,bandDensity W V δ b a x y) = w' x/w' a*k a-k x := by
      rw [hD,integral_indicator measurableSet_Icc,Measure.restrict_restrict measurableSet_Icc,
        inter_comm (Icc 0 a) B]
      change (∫ y in M,d y) = _
      unfold d
      rw [integral_sub ((hK' a ⟨(hb.trans hba).le,le_rfl⟩).1.const_mul _)
        (hK' x ⟨hx,hxa⟩).1,integral_const_mul]
    rw [hIntegral,← hFinal]
    exact ⟨hPN x,hP x U hU⟩
  have hNonneg := ae_nonneg_of_forall_setIntegral_nonneg hInt (fun B hB _ => (hMass B hB).1)
  refine ⟨hD ▸ hd.indicator measurableSet_Icc,hNonneg,fun B hB => ?_⟩
  rw [(hMass B hB).2,ofReal_integral_eq_lintegral_ofReal hInt.integrableOn
      (ae_mono Measure.restrict_le_self hNonneg)]
