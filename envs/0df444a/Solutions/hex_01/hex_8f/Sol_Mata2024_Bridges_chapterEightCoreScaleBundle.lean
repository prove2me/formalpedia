-- Prove2me | solution 1 for Mata2024.Bridges.chapterEightCoreScaleBundle
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T19:40:42.436219+00:00
-- url     : https://prove2.me/submissions/dc11165b-77b0-4472-b8db-00c5f346923d

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_94.hex_a4.Thm_Mata2024_Bridges_aVScaleDerivativePositiveUBV
import Theorems.hex_dd.hex_90.Thm_Kyprianou_Ch08_StageB_source_result8_1_v2
import Theorems.hex_a5.hex_ad.Thm_Kyprianou_Ch08_StageB_source_result81_convex_root_bridge
import Theorems.hex_bb.hex_ca.Thm_Kyprianou_Ch10_Exercise102Repair_chapter_eight_source_model_of_avram
import Theorems.hex_45.hex_2a.Thm_Kyprianou_Ch10_Exercise102Repair_avram_source_is_levy_process
import Theorems.hex_3e.hex_c7.Thm_LoeffenRenaud2010_Bridges_positive_exponent_not_antitone
import Theorems.hex_8a.hex_af.Thm_AvramDividend_Classical_rightContinuous_measurable_sections_joint_evaluation
import Theorems.hex_3e.hex_c0.Thm_AvramDividend_Classical_levy_laplace_exponent_convexOn_nonnegative
import Theorems.hex_1f.hex_a2.Thm_AvramDividend_Classical_levy_laplace_exponent_continuousOn_nonnegative
import Theorems.hex_f0.hex_6e.Thm_AvramDividend_Classical_chat04_psi_eventually_gt_of_unbounded_variation
import Theorems.hex_33.hex_21.Thm_AvramDividend_Classical_scaleFunction_continuous_of_zero_origin
import Theorems.hex_14.hex_d4.Thm_Noba2018_Periodic_Bridges_unboundedActualOrigin
import Theorems.hex_39.hex_23.Thm_Noba2018_Periodic_Bridges_scaleFunctionGlobalMonotone
import Theorems.hex_47.hex_90.Thm_Noba2021_Bridges_ubvPositiveDiscountScaleC1
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type} [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 m) (L : SpectrallyNegativeLevy P F) (hV : ¬ L.BoundedVariation) :
    ∃ (D : SpectrallyNegativeModel Ω P) (ψ : ℝ→ℝ) (W : ℝ→ℝ→ℝ),
      D.X=L.X ∧ IsLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ ∧ HasSourceScaleFamily ψ W ∧
        (∀ q>0, IsScaleFunction L q (W q) ∧ Monotone (W q) ∧ Continuous (W q) ∧
          (∀ t≤0,W q t=0) ∧ ContDiffOn ℝ 1 (W q) (Ioi 0) ∧
          (∀ x>0,0<W q x ∧ 0 < deriv (W q) x)) ∧
        ∀ (q x a : ℝ), 0≤q → 0<a → x≤a →
          downBeforeUpExpectation P D.X q x a=Zscale q (W q) x-Zscale q (W q) a*W q x/W q a := by
  have hv (r : ℝ) : ∃ t : ℝ, 0<t ∧ r<L.ψ t := by
    obtain ⟨t,ht,hT⟩ := chat04_psi_eventually_gt_of_unbounded_variation L (max r 1)
      (zero_lt_one.trans_le (le_max_right ..)) hV
    exact ⟨t+1,by linarith,(le_max_left ..).trans_lt (hT (t+1) (by linarith))⟩
  have hL := Kyprianou.Ch10.Exercise102Repair.avram_source_is_levy_process P F L
  have hJoint := rightContinuous_measurable_sections_joint_evaluation L.X
    (fun t => (L.adapted t).mono (F.le t) le_rfl) L.rightCont
  obtain ⟨t,ht,hψt⟩ := hv 0
  have hNA := LoeffenRenaud2010.Bridges.positive_exponent_not_antitone L t ht.le hψt
  obtain ⟨D,hX,hψD⟩ :=
    Kyprianou.Ch10.Exercise102Repair.chapter_eight_source_model_of_avram P F L hL hJoint hNA L.ψ (fun _ _ => rfl)
  obtain ⟨ψ,W,hψ,hW,_,_,_,hPos⟩ := source_result8_1_v2 Ω P D
  have hEq (u : ℝ) (hu : 0≤u) : ψ u=L.ψ u :=
    (hψ u 1 hu zero_lt_one).2.trans (hψD u 1 hu zero_lt_one).2.symm
  have H0 : ψ 0=0 := by rw [hEq 0 le_rfl]; simp [SpectrallyNegativeLevy.ψ,laplaceExponent]
  have hc : ConvexOn ℝ (Ici 0) ψ := (levy_laplace_exponent_convexOn_nonnegative L).congr
    (fun x hx => (hEq x hx).symm)
  have hCon : ContinuousOn ψ (Ioi 0) :=
    ((levy_laplace_exponent_continuousOn_nonnegative L).mono Ioi_subset_Ici_self).congr
      (fun x hx => hEq x (mem_Ioi.mp hx).le)
  have hD (q : ℝ) (hq : 0≤q) : IsScaleTransformDomainBridge ψ q :=
    source_result81_convex_root_bridge ψ H0 hc hCon
      (fun y => by obtain ⟨x,hx,hy⟩ := hv y; exact ⟨x,hx,by rwa [hEq x hx.le]⟩) q hq
  refine ⟨D,ψ,W,hX,hψ,hW,?_,fun q x a hq ha hxa => (hPos q x a hq ha hxa).2.2⟩
  intro q hq
  obtain ⟨_,hNeg,hNon,hC,hMon,hLap⟩ := hW q hq.le
  have hW' : IsScaleFunction L q (W q) := by
    refine ⟨hNeg,fun x _ => hNon x,hC,hMon,?_⟩
    intro x hx hq'
    rw [← hEq x hx] at hq' ⊢
    have H := hLap x hx (((hD q hq.le).2 x hx).mpr hq')
    simpa only [neg_mul] using H
  have hOrigin := Noba2018.Periodic.Bridges.unboundedActualOrigin L q hq (W q) hW' hV
  refine ⟨hW',Noba2018.Periodic.Bridges.scaleFunctionGlobalMonotone L q (W q) hW',
    scaleFunction_continuous_of_zero_origin L q (W q) hW' hOrigin,?_,
    Noba2021.Bridges.ubvPositiveDiscountScaleC1 L q hq (W q) hW' hV,?_⟩
  · intro x hx
    rcases hx.lt_or_eq with hl|rfl
    · exact hNeg x hl
    · exact hOrigin
  · intro x hx
    have H := (hPos q 0 x hq.le hx hx.le).1
    exact ⟨H,Mata2024.Bridges.aVScaleDerivativePositiveUBV L q x hq hx (W q) hW' hV H⟩
