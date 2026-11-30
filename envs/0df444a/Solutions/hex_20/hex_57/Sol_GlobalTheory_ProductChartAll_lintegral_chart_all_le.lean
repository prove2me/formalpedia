-- Prove2me | solution 1 for GlobalTheory.ProductChartAll.lintegral_chart_all_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T04:41:44.512137+00:00
-- url     : https://prove2.me/submissions/ccaa7843-99fa-4b0e-8c2c-58e195f4b71d

import Mathlib
import Definitions.hex_ba.hex_eb.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_ConvolutionSmoothL2
import Definitions.hex_ea.hex_95.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsLimitOfChart
import Definitions.hex_17.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_EventuallyBallSubset
import Definitions.hex_70.hex_17.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LintegralProductExpChartAllRealPlacesLe
import Theorems.hex_5e.hex_27.Thm_GlobalTheory_ProductChartAll_le_smul_pi
import Theorems.hex_08.hex_d2.Thm_GlobalTheory_ProductChartAll_exp_sub_one_le
import Theorems.hex_96.hex_0e.Thm_GlobalTheory_ProductChartAll_dOp_chart_le
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_1e.hex_21.Thm_GlobalTheory_GaugeConst_uMat_injective
import Theorems.hex_b2.hex_45.Thm_GlobalTheory_ProductChart_continuous_chart
import Theorems.hex_1b.hex_95.Thm_GlobalTheory_ProductChart_lintegral_chart_le
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec
open scoped InnerProductSpace ContDiff
open GlobalTheory GlobalTheory.ProductChartAll
namespace GlobalTheory.ProductChartAll
theorem _root_.solution : ∀ (I : AutInst) (c : InfinitePlace I.F → ℝ) (s : ℝ) (E : InfinitePlace I.F → Fin (I.n ^ 2) → Matrix (Fin I.n) (Fin I.n) ℂ) (Θ : (InfinitePlace I.F → Fin (I.n ^ 2) → ℝ) → I.Ginf), (∀ v, IsGauge (I.ε v) (c v)) → (∀ v i, inG (I.ε v) (E v i)) → (∀ v i j, ((E v i * (E v j)ᴴ).trace).re = if i = j then 1 else 0) → 0 < s → 12 * (I.n : ℝ) ^ 3 * s ≤ 1 → 8 * (I.n : ℝ) ^ 5 * s ≤ 1 → (∀ t v, uMat (Θ t v) = (List.ofFn fun i => NormedSpace.exp ((t v i : ℂ) • E v i)).prod) → ∃ S : Set I.Ginf, MeasurableSet S ∧ (∀ a ∈ S, ∀ a' ∈ S, ∀ v, dOp (uMat ((a * a'⁻¹) v)) ≤ Real.log 2) ∧ ∀ Φ : I.Ginf → ENNReal, Measurable Φ → ∫⁻ t in Set.pi Set.univ (fun _ => Set.pi Set.univ fun _ => Set.Icc (0 : ℝ) s), Φ (Θ t) ≤ ENNReal.ofReal (Real.exp I.f * ∏ v, c v) * ∫⁻ y in S, Φ y ∂(muInf I) := by
  intro I c s E Θ hc hG hE hs h12 h8 hΘ
  classical

  have hn0 : (0 : ℝ) ≤ I.n := Nat.cast_nonneg _
  have hnum : (I.n : ℝ) * (Real.exp (3 * (I.n : ℝ) ^ 2 * s) - 1) ≤ 1 / 2 ∧
      Real.exp (2 * (I.n : ℝ) ^ 2 * s) ≤ 2 ∧
      Real.exp (2 * (I.n : ℝ) ^ 3 * (Real.exp (2 * (I.n : ℝ) ^ 2 * s) - 1)) ≤ Real.exp 1 := by
    rcases Nat.eq_zero_or_pos I.n with h | h
    · simp only [h, Nat.cast_zero]
      norm_num
    · have hm : (1 : ℝ) ≤ I.n := by exact_mod_cast h
      have hsq : (I.n : ℝ) ^ 2 * s ≤ (I.n : ℝ) ^ 3 * s := by
        have : (I.n : ℝ) ^ 2 ≤ (I.n : ℝ) ^ 3 := by nlinarith
        nlinarith
      have hsq5 : (I.n : ℝ) ^ 5 * s = (I.n : ℝ) ^ 3 * ((I.n : ℝ) ^ 2 * s) := by ring
      have h3 : 3 * (I.n : ℝ) ^ 2 * s ≤ 1 := by nlinarith
      have h2 : 2 * (I.n : ℝ) ^ 2 * s ≤ 1 := by nlinarith
      have hp : 0 ≤ (I.n : ℝ) ^ 2 * s := by positivity
      have e3 := exp_sub_one_le (by positivity) h3
      have e2 := exp_sub_one_le (by positivity) h2
      refine ⟨?_, ?_, ?_⟩
      · have : (I.n : ℝ) * (Real.exp (3 * (I.n : ℝ) ^ 2 * s) - 1) ≤ (I.n : ℝ) * (2 * (3 * (I.n : ℝ) ^ 2 * s)) :=
          mul_le_mul_of_nonneg_left e3 hn0
        nlinarith
      · nlinarith
      · apply Real.exp_le_exp.2
        have hn3 : 0 ≤ 2 * (I.n : ℝ) ^ 3 := by positivity
        have := mul_le_mul_of_nonneg_left e2 hn3
        nlinarith
  obtain ⟨hchart, hexp2, hK1⟩ := hnum

  let C : Set (Fin (I.n ^ 2) → ℝ) := Set.pi Set.univ fun _ => Set.Icc (0 : ℝ) s
  let Θv : ∀ v, (Fin (I.n ^ 2) → ℝ) → UJ (I.ε v) := fun v x => Θ (fun _ => x) v
  have hΘv : ∀ v x, uMat (Θv v x) = (List.ofFn fun i => NormedSpace.exp ((x i : ℂ) • E v i)).prod :=
    fun v x => hΘ (fun _ => x) v
  have hΘeq : ∀ t, Θ t = fun v => Θv v (t v) := by
    intro t
    funext v
    exact GlobalTheory.GaugeConst.uMat_injective (I.ε v) ((hΘ t v).trans (hΘv v (t v)).symm)
  have hcont : ∀ v, Continuous (Θv v) := by
    intro v
    have hE' : Continuous fun y : EuclideanSpace ℝ (Fin (I.n ^ 2)) => Θv v (WithLp.ofLp y) := by
      refine GlobalTheory.ProductChart.continuous_chart (E := E v) _ fun y => ?_
      rw [hΘv]
      simp only [Complex.coe_smul]
    exact hE'.comp (PiLp.continuous_toLp _ _)
  have hmeas : ∀ v, Measurable (Θv v) := fun v => (hcont v).measurable
  have hCc : IsCompact C := isCompact_univ_pi fun _ => isCompact_Icc
  let Sv : ∀ v, Set (UJ (I.ε v)) := fun v => Θv v '' C
  have hSv : ∀ v, MeasurableSet (Sv v) := fun v => ((hCc.image (hcont v)).isClosed).measurableSet
  refine ⟨Set.pi Set.univ Sv, MeasurableSet.univ_pi hSv, ?_, ?_⟩
  ·
    intro a ha a' ha' v
    obtain ⟨x, hx, hxa⟩ := ha v (Set.mem_univ v)
    obtain ⟨x', hx', hxa'⟩ := ha' v (Set.mem_univ v)
    have hb : ∀ y ∈ C, ∀ i, |y i| ≤ s := fun y hy i => by
      have hyi := hy i (Set.mem_univ i)
      rw [abs_of_nonneg hyi.1]
      exact hyi.2
    have e1 : uMat (a v) = (List.ofFn fun i => NormedSpace.exp ((x i : ℂ) • E v i)).prod := by
      rw [← hxa]
      exact hΘv v x
    have e2 : uMat (a' v) = (List.ofFn fun i => NormedSpace.exp ((x' i : ℂ) • E v i)).prod := by
      rw [← hxa']
      exact hΘv v x'
    exact dOp_chart_le (hE v) hs.le hexp2 (a v) (a' v) x x' (hb x hx) (hb x' hx') e1 e2
  · intro Φ hΦ

    set Kc := Real.exp (2 * (I.n : ℝ) ^ 3 * (Real.exp (2 * (I.n : ℝ) ^ 2 * s) - 1)) with hKc
    have hone : ∀ v (Ψ : UJ (I.ε v) → ENNReal), Measurable Ψ →
        ∫⁻ t in C, Ψ (Θv v t) ≤ ENNReal.ofReal (Kc * c v) * ∫⁻ y in Sv v, Ψ y ∂(muG (I.ε v)) :=
      fun v => GlobalTheory.ProductChart.lintegral_chart_le I.n (I.ε v) (c v) s (E v) (Θv v) (hc v) (hG v) (hE v)
        hs hchart (hΘv v)
    haveI : IsFiniteMeasure ((volume : Measure (Fin (I.n ^ 2) → ℝ)).restrict C) :=
      isFiniteMeasure_restrict.2 hCc.measure_lt_top.ne
    let ν : ∀ v, Measure (UJ (I.ε v)) := fun v => ((volume : Measure (Fin (I.n ^ 2) → ℝ)).restrict C).map (Θv v)
    let μS : ∀ v, Measure (UJ (I.ε v)) := fun v => (muG (I.ε v)).restrict (Sv v)
    have hfac : ∀ v (A : Set (UJ (I.ε v))), MeasurableSet A → ν v A ≤ ENNReal.ofReal (Kc * c v) * μS v A := by
      intro v A hA
      have hind : Measurable (A.indicator (1 : UJ (I.ε v) → ENNReal)) := measurable_one.indicator hA
      calc ν v A = ∫⁻ y, A.indicator 1 y ∂(ν v) := (lintegral_indicator_one hA).symm
        _ = ∫⁻ t in C, A.indicator 1 (Θv v t) := lintegral_map hind (hmeas v)
        _ ≤ ENNReal.ofReal (Kc * c v) * ∫⁻ y in Sv v, A.indicator 1 y ∂(muG (I.ε v)) := hone v _ hind
        _ = ENNReal.ofReal (Kc * c v) * μS v A := by rw [lintegral_indicator_one hA]
    set K : ENNReal := ∏ v, ENNReal.ofReal (Kc * c v) with hK
    have hbox : ∀ A : ∀ v, Set (UJ (I.ε v)), (∀ v, MeasurableSet (A v)) →
        Measure.pi ν (Set.pi Set.univ A) ≤ K * ∏ v, μS v (A v) := by
      intro A hA
      rw [Measure.pi_pi, hK, ← Finset.prod_mul_distrib]
      exact Finset.prod_le_prod' fun v _ => hfac v (A v) (hA v)
    have hle : Measure.pi ν ≤ K • Measure.pi μS := by
      by_cases hK0 : K = 0
      · have h0 : Measure.pi ν = 0 := by
          rw [← Measure.measure_univ_eq_zero, ← Set.pi_univ]
          have := hbox (fun _ => Set.univ) fun _ => MeasurableSet.univ
          rw [hK0, zero_mul] at this
          exact le_antisymm this zero_le
        rw [h0]
        exact Measure.zero_le _
      · exact le_smul_pi (Measure.pi ν) μS hK0
          (ENNReal.prod_ne_top fun v _ => ENNReal.ofReal_ne_top) hbox

    have hKle : K ≤ ENNReal.ofReal (Real.exp I.f * ∏ v, c v) := by
      by_cases hc0 : ∀ v, 0 ≤ c v
      · have hKc0 : 0 ≤ Kc := (Real.exp_pos _).le
        rw [hK, ← ENNReal.ofReal_prod_of_nonneg fun v _ => mul_nonneg hKc0 (hc0 v)]
        apply ENNReal.ofReal_le_ofReal
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
        apply mul_le_mul_of_nonneg_right _ (Finset.prod_nonneg fun v _ => hc0 v)
        have hcard : Fintype.card (InfinitePlace I.F) ≤ I.f := by
          have h1 := NumberField.InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces (K := I.F)
          have h2 := NumberField.InfinitePlace.card_add_two_mul_card_eq_rank (K := I.F)
          have h3 : I.f = Module.finrank ℚ I.F := by unfold AutInst.f; rfl
          omega
        calc Kc ^ Fintype.card (InfinitePlace I.F) ≤ Real.exp 1 ^ Fintype.card (InfinitePlace I.F) :=
              pow_le_pow_left₀ hKc0 hK1 _
          _ = Real.exp (Fintype.card (InfinitePlace I.F) * 1) := (Real.exp_nat_mul _ _).symm
          _ ≤ Real.exp I.f := by
              apply Real.exp_le_exp.2
              rw [mul_one]
              exact_mod_cast hcard
      · push_neg at hc0
        obtain ⟨v, hv⟩ := hc0
        have : ENNReal.ofReal (Kc * c v) = 0 :=
          ENNReal.ofReal_eq_zero.2 (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hv.le)
        rw [hK, Finset.prod_eq_zero (Finset.mem_univ v) this]
        exact zero_le

    have hvol : (volume : Measure (InfinitePlace I.F → Fin (I.n ^ 2) → ℝ)).restrict
        (Set.pi Set.univ fun _ => C) = Measure.pi fun _ => (volume : Measure (Fin (I.n ^ 2) → ℝ)).restrict C := by
      rw [show (volume : Measure (InfinitePlace I.F → Fin (I.n ^ 2) → ℝ)) =
        Measure.pi fun _ => (volume : Measure (Fin (I.n ^ 2) → ℝ)) from rfl, Measure.restrict_pi_pi]
    have hmapm : Measurable fun t : InfinitePlace I.F → Fin (I.n ^ 2) → ℝ => fun v => Θv v (t v) :=
      measurable_pi_lambda _ fun v => (hmeas v).comp (measurable_pi_apply v)
    have hmap : (Measure.pi fun _ => (volume : Measure (Fin (I.n ^ 2) → ℝ)).restrict C).map
        (fun t v => Θv v (t v)) = Measure.pi ν :=
      Measure.pi_map_pi fun v => (hmeas v).aemeasurable
    have hmu : (muInf I).restrict (Set.pi Set.univ Sv) = Measure.pi μS := by
      rw [show muInf I = Measure.pi fun v => muG (I.ε v) from rfl, Measure.restrict_pi_pi]
    calc ∫⁻ t in Set.pi Set.univ (fun _ => Set.pi Set.univ fun _ => Set.Icc (0 : ℝ) s), Φ (Θ t)
        = ∫⁻ t, Φ (fun v => Θv v (t v)) ∂(Measure.pi fun _ =>
            (volume : Measure (Fin (I.n ^ 2) → ℝ)).restrict C) := by
          have hset : (Set.pi Set.univ fun _ => Set.pi Set.univ fun _ => Set.Icc (0 : ℝ) s) =
              Set.pi Set.univ fun _ : InfinitePlace I.F => C := rfl
          rw [hset, hvol]
          exact lintegral_congr fun t => by rw [hΘeq t]
      _ = ∫⁻ y, Φ y ∂(Measure.pi ν) := by rw [← hmap, lintegral_map hΦ hmapm]
      _ ≤ ∫⁻ y, Φ y ∂(K • Measure.pi μS) := lintegral_mono' hle le_rfl
      _ = K * ∫⁻ y in Set.pi Set.univ Sv, Φ y ∂(muInf I) := by
          rw [lintegral_smul_measure, hmu, smul_eq_mul]
      _ ≤ ENNReal.ofReal (Real.exp I.f * ∏ v, c v) * ∫⁻ y in Set.pi Set.univ Sv, Φ y ∂(muInf I) := by
          gcongr
end GlobalTheory.ProductChartAll
