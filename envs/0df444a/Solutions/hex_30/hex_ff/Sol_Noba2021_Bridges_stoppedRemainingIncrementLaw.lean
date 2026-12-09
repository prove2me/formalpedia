-- Prove2me | solution 1 for Noba2021.Bridges.stoppedRemainingIncrementLaw
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T17:29:41.983509+00:00
-- url     : https://prove2.me/submissions/ebbd481b-7d80-48b4-9430-813e9730dfe4

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_e9.hex_81.Thm_Noba2021_Bridges_stoppedObservableFutureJoint
import Theorems.hex_b2.hex_32.Thm_Noba2021_Bridges_measurableCadlagPathEvaluation
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime F τ)
    (t : ℝ≥0) (G : ℝ → ℝ≥0∞) (hG : Measurable G) :
    let A := {ω | τ ω < (t:WithTop ℝ≥0)}
    let s (ω : Ω) := (τ ω).untopD 0
    (∫⁻ ω in A, G (M.X t ω-M.X (s ω) ω) ∂P) =
      ∫⁻ ω in A, ∫⁻ u, G (M.X (t-s ω) u) ∂P ∂P := by
  dsimp only
  let A := {ω | τ ω < (t:WithTop ℝ≥0)}
  let S := {ω | τ ω ≠ ⊤}
  let s (ω : Ω) := (τ ω).untopD 0
  let W (ω : Ω) := (τ ω,s ω)
  let Y (ω : Ω) (r : ℝ≥0) := M.X r ω
  let V (ω : Ω) (r : ℝ≥0) := M.X (s ω+r) ω-M.X (s ω) ω
  let m := P.restrict S
  obtain ⟨Eval,hEval,hEv⟩ := Noba2021.Bridges.measurableCadlagPathEvaluation
  have hs : Measurable[hτ.measurableSpace] s := ENNReal.measurable_toNNReal.comp hτ.measurable
  have hW : Measurable[hτ.measurableSpace] W := hτ.measurable.prodMk hs
  have hY : Measurable Y := measurable_pi_lambda _ (fun r => (M.adapted r).mono (F.le r) le_rfl)
  let K (p : (WithTop ℝ≥0 × ℝ≥0) × (ℝ≥0 → ℝ)) : ℝ≥0∞ :=
    if p.1.1<(t:WithTop ℝ≥0) then G (Eval (p.2,t-p.1.2)) else 0
  have hM : Measurable K := by
    unfold K
    have H₁ : Measurable (fun p : (WithTop ℝ≥0 × ℝ≥0) × (ℝ≥0 → ℝ) => p.1.1) :=
      measurable_fst.comp measurable_fst
    have H₂ : Measurable (fun p : (WithTop ℝ≥0 × ℝ≥0) × (ℝ≥0 → ℝ) => t-p.1.2) :=
      measurable_const.sub (measurable_snd.comp measurable_fst)
    exact Measurable.ite (measurableSet_lt H₁ measurable_const)
      (hG.comp (hEval.comp (measurable_snd.prodMk H₂))) measurable_const
  have ⟨hV,hLaw⟩ := Noba2021.Bridges.stoppedObservableFutureJoint M τ hτ W hW
  have hWm : Measurable W := hW.mono hτ.measurableSpace_le le_rfl
  have hJ : AEMeasurable (fun ω => (W ω,V ω)) m := hWm.aemeasurable.prodMk hV.restrict
  have hI : (∫⁻ ω, K (W ω,V ω) ∂m)=∫⁻ ω, ∫⁻ u, K (W ω,Y u) ∂P ∂m := by
    rw [← lintegral_map' hM.aemeasurable hJ,hLaw,lintegral_prod _ hM.aemeasurable,
      lintegral_map hM.lintegral_prod_right' hWm]
    have H (z : WithTop ℝ≥0 × ℝ≥0) : Measurable (fun p => K (z,p)) :=
      hM.comp (measurable_const.prodMk measurable_id)
    exact lintegral_congr_ae (Eventually.of_forall (fun ω => lintegral_map (H (W ω)) hY))
  have hAm : MeasurableSet A := measurableSet_lt (hτ.measurable.mono hτ.measurableSpace_le le_rfl) measurable_const
  have hAS : A ⊆ S := fun ω hw => ne_top_of_lt (show τ ω < (t:WithTop ℝ≥0) from hw)
  have hLeft : (∫⁻ ω, K (W ω,V ω) ∂m)=∫⁻ ω in A, G (M.X t ω-M.X (s ω) ω) ∂P := by
    rw [← show m.restrict A=P.restrict A by
      change (P.restrict S).restrict A=P.restrict A
      rw [Measure.restrict_restrict hAm,inter_eq_left.mpr hAS],← lintegral_indicator hAm]
    apply lintegral_congr_ae
    filter_upwards [M.levy.cadlag_ae.filter_mono (ae_mono (Measure.restrict_le_self (s:=S)))] with ω ho
    by_cases hw : ω∈A
    · have hlt : τ ω < (t:WithTop ℝ≥0) := hw
      have hs' : s ω≤t := by
        cases hh : τ ω with
        | top => rw [hh] at hlt; exact (not_top_lt hlt).elim
        | coe r =>
          rw [hh] at hlt
          simpa only [s,hh,WithTop.untopD_coe] using (WithTop.coe_lt_coe.mp hlt).le
      have hv (r : ℝ≥0) : ContinuousWithinAt (V ω) (Ici r) r := by
        have hc : ContinuousWithinAt (fun u : ℝ≥0 => s ω+u) (Ici r) r :=
          (continuous_const.add continuous_id).continuousWithinAt
        have hm : MapsTo (fun u : ℝ≥0 => s ω+u) (Ici r) (Ici (s ω+r)) :=
          fun u hu => show s ω+r ≤ s ω+u by gcongr; exact hu
        exact (((ho (s ω+r)).1).comp (f := fun u : ℝ≥0 => s ω+u) hc hm).sub continuousWithinAt_const
      rw [indicator_of_mem hw]
      change (if τ ω < (t:WithTop ℝ≥0) then G (Eval (V ω,t-s ω)) else 0)=_
      rw [if_pos hlt,hEv _ hv]
      unfold V
      rw [add_tsub_cancel_of_le hs']
    · rw [indicator_of_notMem hw]
      exact if_neg hw
  have hRight : (∫⁻ ω, ∫⁻ u, K (W ω,Y u) ∂P ∂m)=
      ∫⁻ ω in A, ∫⁻ u, G (M.X (t-s ω) u) ∂P ∂P := by
    rw [← show m.restrict A=P.restrict A by
      change (P.restrict S).restrict A=P.restrict A
      rw [Measure.restrict_restrict hAm,inter_eq_left.mpr hAS],← lintegral_indicator hAm]
    apply lintegral_congr_ae
    refine Eventually.of_forall (fun ω => ?_)
    by_cases hw : ω ∈ A
    · rw [indicator_of_mem hw]
      apply lintegral_congr_ae
      filter_upwards [M.levy.cadlag_ae] with u hu
      change (if τ ω < (t:WithTop ℝ≥0) then G (Eval (Y u,t-s ω)) else 0)=_
      have hlt : τ ω < (t:WithTop ℝ≥0) := hw
      rw [if_pos hlt,hEv _ (fun r => (hu r).1)]
    · rw [indicator_of_notMem hw]
      have hzero (u : Ω) : K (W ω,Y u)=0 := if_neg hw
      simp only [hzero,lintegral_zero]
  exact hLeft.symm.trans (hI.trans hRight)
