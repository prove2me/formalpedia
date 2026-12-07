-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.actual_negative_levy_model_for_branching_triplet
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T11:50:28.896622+00:00
-- url     : https://prove2.me/submissions/83971ea4-c533-4576-b648-97e5d9fea5d7

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Definitions.hex_80.hex_55.Def_LeanLevy_Levy_LevyKhintchine
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Theorems.hex_06.hex_16.Thm_Kyprianou_Ch10_LampertiRepair_branching_mechanism_has_reflected_real_levy_triplet
import Theorems.hex_48.hex_22.Thm_Kyprianou_Ch10_LampertiRepair_avram_negative_triplet_exponent_eq_chapter_eight
import Theorems.hex_fc.hex_c9.Thm_Kyprianou_Ch10_LampertiRepair_levy_existence_from_expanded_triplet_exponent
import Theorems.hex_7e.hex_d6.Thm_Kyprianou_Ch03_snlCommonAllPathRegularizationV1
import Theorems.hex_5a.hex_45.Thm_Kyprianou_Ch03_negativeLevyLaplaceFromTripleV1
import Theorems.hex_5e.hex_44.Thm_AvramDividend_Classical_avram_e0_natural_filtration_from_leanlevy_increment
import Theorems.hex_ad.hex_25.Thm_Kyprianou_Ch10_Levy_tripletLaplace_eq_psi0

open MeasureTheory ProbabilityTheory Set Filter Function Kyprianou.Ch10
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution (T : Mechanism.Parameters) :
    ∃ (Ω : Type) (m : MeasurableSpace Ω),
      letI : MeasurableSpace Ω := m
      ∃ (P : Measure Ω) (F : Filtration Time m)
        (D : AvramDividend.Classical.SpectrallyNegativeLevy P F),
        ∀ q : Time, D.ψ (q : ℝ) = Mechanism.psi T q + (T.killing : ℝ) := by
  obtain ⟨B,hdr,hga,hjump,hneg⟩ := Kyprianou.Ch10.LampertiRepair.branching_mechanism_has_reflected_real_levy_triplet T
  obtain ⟨Ω,m,P,X,hProb,hLX,hXm,hLK⟩ := Kyprianou.Ch10.LampertiRepair.levy_existence_from_expanded_triplet_exponent B
  letI : MeasurableSpace Ω := m
  letI : IsProbabilityMeasure P := hProb
  obtain ⟨Y,hYX,hYm,h0,hRC,hLL,hNo⟩ :=
    Kyprianou.Ch03.snlCommonAllPathRegularizationV1 P X hLX B hLK hneg
  let sy (t : Time) : StronglyMeasurable (Y t) := (hYm t).stronglyMeasurable
  let F : Filtration Time m := Filtration.natural Y sy
  have hYi : HasIndependentIncrements Y P := by
    intro n ts hts
    apply (hLX.indep_increments n ts hts).congr
    intro j
    filter_upwards [hYX] with w hw
    simp [ProbabilityTheory.increment,hw]
  have hY0 : Y 0 = fun _ => 0 := funext h0
  obtain ⟨hAda,hInd⟩ := AvramDividend.Classical.avram_e0_natural_filtration_from_leanlevy_increment
    Y sy hY0 hYi
  have hSta (s t : Time) (hst : s ≤ t) :
      IdentDistrib (fun w => Y t w-Y s w) (Y (t-s)) P P := by
    have H := hLX.stationary_increments s (t-s)
    have hst' : s+(t-s) = t := add_tsub_cancel_of_le hst
    have E₁ : ProbabilityTheory.increment X s (s+(t-s)) =ᵐ[P] fun w => Y t w-Y s w := by
      filter_upwards [hYX] with w hw
      simp only [ProbabilityTheory.increment,hst',hw]
    have E₂ : ProbabilityTheory.increment X 0 (t-s) =ᵐ[P] Y (t-s) := by
      filter_upwards [hYX] with w hw
      simp only [ProbabilityTheory.increment,← hw,h0,sub_zero]
    exact ⟨((hYm t).sub (hYm s)).aemeasurable,(hYm (t-s)).aemeasurable,
      (Measure.map_congr E₁).symm.trans (H.map_eq.trans (Measure.map_congr E₂))⟩
  let σ : ℝ := Real.sqrt (B.gaussianVariance : ℝ)
  let D : AvramDividend.Classical.SpectrallyNegativeLevy P F :=
    ⟨Y,B.drift,σ,B.levyMeasure,hProb,Real.sqrt_nonneg _,hneg,B.levyMeasure_isLevyMeasure.2,
      h0,hRC,hLL,hNo,hAda.adapted,hInd,hSta,
      Kyprianou.Ch03.negativeLevyLaplaceFromTripleV1 P X hLX B hLK hneg Y hYX hYm⟩
  refine ⟨Ω,m,P,F,D,?_⟩
  intro q
  have hσ : σ ^ 2 = (T.gaussianVariance : ℝ) := by
    rw [← hga]
    exact Real.sq_sqrt B.gaussianVariance.coe_nonneg
  have hJ : B.levyMeasure = (T.jumps.map ((↑) : Time → ℝ)).map Neg.neg := by
    rw [hjump]
    exact (Measure.map_map measurable_neg (show Measurable ((↑) : Time → ℝ) from measurable_subtype_coe)).symm
  change AvramDividend.Classical.laplaceExponent B.drift σ B.levyMeasure (q : ℝ) = _
  rw [hdr,Kyprianou.Ch10.LampertiRepair.avram_negative_triplet_exponent_eq_chapter_eight T.drift σ (q : ℝ) B.levyMeasure hneg,hJ]
  exact Kyprianou.Ch10.Levy.tripletLaplace_eq_psi0 T σ hσ q
