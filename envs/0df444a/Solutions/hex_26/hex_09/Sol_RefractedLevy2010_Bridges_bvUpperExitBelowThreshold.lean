-- Prove2me | solution 1 for RefractedLevy2010.Bridges.bvUpperExitBelowThreshold
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T12:46:30.193501+00:00
-- url     : https://prove2.me/submissions/e0079495-7759-4e0b-84f5-7de15a3c58b4

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_4a.hex_e6.Thm_RefractedLevy2010_Bridges_discountedUpperAfterEarlierUpper
import Theorems.hex_b4.hex_17.Thm_RefractedLevy2010_Bridges_upperPassageAtLevel
import Theorems.hex_da.hex_ea.Thm_RefractedLevy2010_Bridges_refractedPathsHaveNoPositiveJumps
import Theorems.hex_a7.hex_18.Thm_RefractedLevy2010_Bridges_upperAtRefractionThreshold
import Theorems.hex_0d.hex_92.Thm_RefractedLevy2010_Bridges_lowerBeforeRefractionThreshold
import Theorems.hex_bf.hex_43.Thm_RefractedLevy2010_Bridges_distinctPassageNoFiniteTie
import Theorems.hex_27.hex_f3.Thm_RefractedLevy2010_Bridges_refractedStrictPassageStoppingTimes
import Theorems.hex_e8.hex_a7.Thm_RefractedLevy2010_Bridges_classicalUpperExitExact

open MeasureTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology Classical
noncomputable section
set_option maxHeartbeats 650000

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} [𝓕.IsRightContinuous]
    (X : SpectrallyNegativeLevy P 𝓕) (δ b q a x : ℝ)
    (hδ : Standing X δ) (hBV : X.BoundedVariation) (hq : 0 ≤ q)
    (hb : 0 < b) (hba : b ≤ a) (hx : 0 ≤ x) (hxb : x ≤ b)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (U : ℝ≥0 → Ω → ℝ) (hU : IsSolution X δ b x U)
    (p : ℝ → ℝ)
    (hRestart : ∀ (T : Ω → ℝ≥0∞) (hT : IsStoppingTime 𝓕 T) (A : Set Ω),
        MeasurableSet[hT.measurableSpace] A → (∀ ω ∈ A, T ω < ∞) →
        (∫ ω in A, Real.exp (-q*(T ω).toReal) *
          (if upper (fun s => U ((T ω).toNNReal+s)) a ω <
            lower (fun s => U ((T ω).toNNReal+s)) 0 ω then
            Real.exp (-q*(upper (fun s => U ((T ω).toNNReal+s)) a ω).toReal) else 0) ∂P) =
        ∫ ω in A, Real.exp (-q*(T ω).toReal) * p (U (T ω).toNNReal ω) ∂P) :
    exitValue P q (upper U a) {ω | upper U a ω < lower U 0 ω} = W x/W b*p b := by
  let T := upper U b
  let H := upper U a
  let L := lower U 0
  let A := {ω | T ω < L ω}
  let V := baseProcess X x
  let T' := upper V b
  let L' := lower V 0
  have hNo : ¬ (X.BoundedVariation ∧ X.drift ≤ 0) :=
    fun hh => (hδ.1.trans (hδ.2 hBV)).not_ge hh.2
  have hTs : IsStoppingTime 𝓕 T :=
    (Bridges.refractedStrictPassageStoppingTimes 𝓕 U hU.1 hU.2.1 b).1
  have hLs : IsStoppingTime 𝓕 L :=
    (Bridges.refractedStrictPassageStoppingTimes 𝓕 U hU.1 hU.2.1 0).2
  have hA : MeasurableSet[hTs.measurableSpace] A := by
    have he : A = {ω | T ω ≤ L ω} \ {ω | T ω = L ω} := by
      ext ω
      change T ω < L ω ↔ T ω ≤ L ω ∧ T ω ≠ L ω
      exact lt_iff_le_and_ne
    rw [he]
    exact (hTs.measurableSet_le_stopping_time hLs).diff (hTs.measurableSet_eq_stopping_time hLs)
  have hAm : MeasurableSet A := hTs.measurableSpace_le _ hA
  have hAF (ω : Ω) (hω : ω ∈ A) : T ω < ∞ := lt_of_lt_of_le hω le_top
  have hTval : ∀ᵐ ω ∂P, ω ∈ A → U (T ω).toNNReal ω = b := by
    filter_upwards [hU.2.2,Bridges.refractedPathsHaveNoPositiveJumps X δ b x U hU] with ω he hj
    intro hw
    have h0 : U 0 ω = x := by
      simpa only [X.X_zero,add_zero,NNReal.coe_zero,intervalIntegral.integral_same,mul_zero,sub_zero] using he 0
    exact Bridges.upperPassageAtLevel U ω (hU.2.1.2.1 ω) (hU.2.1.2.2 ω) hj b
      (h0 ▸ hxb) (T ω).toNNReal (ENNReal.coe_toNNReal (hAF ω hw).ne).symm
  have hCmp : ∀ᵐ ω ∂P, T ω = T' ω ∧ (T ω < L ω ↔ T' ω < L' ω) := by
    filter_upwards [hU.2.2,Bridges.upperAtRefractionThreshold X δ b x hδ.1.le U hU,
      Bridges.lowerBeforeRefractionThreshold X δ b x 0 hδ.1.le U hU] with ω he hT hL
    change T ω = T' ω at hT
    change (L ω < T ω ↔ L' ω < T' ω) at hL
    have h0 : U 0 ω = x := by
      simpa only [X.X_zero,add_zero,NNReal.coe_zero,intervalIntegral.integral_same,mul_zero,sub_zero] using he 0
    have h0' : V 0 ω = x := by simp [V,baseProcess,X.X_zero]
    have htie : L ω = T ω → T ω = ⊤ :=
      Bridges.distinctPassageNoFiniteTie U ω (hU.2.1.2.1 ω) b 0
        (h0 ▸ hx) (h0 ▸ hxb) hb
    have htie' : L' ω = T' ω → T' ω = ⊤ :=
      Bridges.distinctPassageNoFiniteTie V ω
        (fun t => continuousWithinAt_const.add (X.rightCont ω t)) b 0
        (h0' ▸ hx) (h0' ▸ hxb) hb
    refine ⟨hT,?_⟩
    constructor
    · intro ht
      rcases lt_trichotomy (T' ω) (L' ω) with H|H|H
      · exact H
      · exact False.elim ((ht.trans_le le_top).ne (hT.trans (htie' H.symm)))
      · exact False.elim (ht.not_ge (hL.mpr H).le)
    · intro ht
      rcases lt_trichotomy (T ω) (L ω) with H|H|H
      · exact H
      · exact False.elim ((ht.trans_le le_top).ne (hT.symm.trans (htie H.symm)))
      · exact False.elim (ht.not_ge (hL.mp H).le)
  have hClassic := Bridges.classicalUpperExitExact X hNo q hq W hW b hb x hxb
  dsimp only at hClassic
  have hFactor : (∫ ω in A, Real.exp (-q*(T ω).toReal) ∂P) = W x/W b := by
    rw [← hClassic,← integral_indicator hAm,exitValue]
    apply integral_congr_ae
    filter_upwards [hCmp] with ω hw
    by_cases ht : ω ∈ A
    · rw [indicator_of_mem ht]
      have hv := hw.2.mp (show T ω < L ω from ht)
      have hc : T' ω < L' ω ∧ T' ω < ⊤ := ⟨hv,hv.trans_le le_top⟩
      rw [if_pos hc,hw.1]
    · rw [indicator_of_notMem ht]
      have hv : ¬ T' ω < L' ω := fun hv => ht (hw.2.mpr hv)
      have hc : ¬ (T' ω < L' ω ∧ T' ω < ⊤) := fun H => hv H.1
      rw [if_neg hc]
  have hUsed := hRestart T hTs A hA hAF
  have hR : (∫ ω in A, Real.exp (-q*(T ω).toReal) * p (U (T ω).toNNReal ω) ∂P) =
      W x/W b*p b := by
    rw [← hFactor,← integral_mul_const]
    apply integral_congr_ae
    filter_upwards [ae_mono Measure.restrict_le_self hTval,ae_restrict_mem hAm (μ := P)] with ω hv hw
    rw [hv hw]
  rw [← hR,← hUsed,← integral_indicator hAm]
  unfold exitValue
  apply integral_congr_ae
  refine Eventually.of_forall fun ω => ?_
  have Hsplit := Bridges.discountedUpperAfterEarlierUpper U ω (hU.2.1.2.1 ω) a b 0 q hba
  dsimp only at Hsplit ⊢
  by_cases hw : ω ∈ A
  · rw [indicator_of_mem hw]
    by_cases hh : H ω < L ω
    · have hL' : upper U a ω < lower U 0 ω ∧ upper U a ω < ⊤ :=
        ⟨hh,hh.trans_le le_top⟩
      simp only [mem_setOf_eq,if_pos hL']
      simpa only [H,L,T,if_pos hh,if_pos (show T ω < L ω from hw)] using Hsplit
    · have hL' : ¬ (upper U a ω < lower U 0 ω ∧ upper U a ω < ⊤) := fun h => hh h.1
      simp only [mem_setOf_eq,if_neg hL']
      simpa only [H,L,T,if_neg hh,if_pos (show T ω < L ω from hw)] using Hsplit
  · rw [indicator_of_notMem hw]
    have hh : ¬ H ω < L ω := by
      intro Hh
      have hle : T ω ≤ H ω := by
        apply le_iInf₂
        intro t ht
        exact (iInf_le _ t).trans (iInf_le _ ⟨ht.1,hba.trans_lt ht.2⟩)
      exact hw (hle.trans_lt Hh)
    simp [H,L,hh]
