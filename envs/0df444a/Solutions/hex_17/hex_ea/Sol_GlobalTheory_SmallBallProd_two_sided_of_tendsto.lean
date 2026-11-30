-- Prove2me | solution 1 for GlobalTheory.SmallBallProd.two_sided_of_tendsto
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T04:30:03.942542+00:00
-- url     : https://prove2.me/submissions/39331e42-8c6e-4c2e-b7e0-98ff5e45ab97

import Mathlib
import Definitions.hex_bf.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsGaugeAll
import Definitions.hex_52.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TendstoProdSmallBallAsymptotics
import Theorems.hex_c1.hex_0e.Thm_GlobalTheory_SmallBallProd_cmp_zero
import Theorems.hex_fe.hex_61.Thm_GlobalTheory_SmallBallProd_vol_level
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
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
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
open GlobalTheory GlobalTheory.SmallBallProd
namespace GlobalTheory.SmallBallProd
theorem _root_.solution {X : Type*} [MeasurableSpace X] (ν : Measure X) [IsFiniteMeasure ν]
    (ρ : X → ℝ) (hρ : Measurable ρ) (d : ℕ) (C : ℝ) (hC : 0 < C)
    (h : Filter.Tendsto (fun r : ℝ => ν {x | Real.sqrt (ρ x) ≤ r} / ENNReal.ofReal (r ^ d))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (ENNReal.ofReal C * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1))))
    (t : ENNReal) (ht : 1 < t) (ht' : t ≠ ⊤) :
    ∃ r0 > 0, (∀ s, 0 ≤ s → s ≤ r0 → 1 * ν {x | Real.sqrt (ρ x) ≤ s} ≤ (t * ENNReal.ofReal C) *
        (volume : Measure (EuclideanSpace ℝ (Fin d))) {y | Real.sqrt (‖y‖ ^ 2) ≤ s}) ∧
      (∀ s, 0 ≤ s → s ≤ r0 → ENNReal.ofReal C *
        (volume : Measure (EuclideanSpace ℝ (Fin d))) {y | Real.sqrt (‖y‖ ^ 2) ≤ s}
          ≤ t * ν {x | Real.sqrt (ρ x) ≤ s}) := by
  set V := (volume : Measure (EuclideanSpace ℝ (Fin d))) (Metric.ball 0 1) with hVdef
  have hV0 : V ≠ 0 := (Metric.measure_ball_pos _ _ one_pos).ne'
  have hVt : V ≠ ⊤ := measure_ball_lt_top.ne
  set K := ENNReal.ofReal C * V with hKdef
  have hK0 : K ≠ 0 := mul_ne_zero (ENNReal.ofReal_pos.2 hC).ne' hV0
  have hKt : K ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hVt
  have ht0 : t ≠ 0 := (zero_lt_one.trans ht).ne'
  have hup : K < t * K := by simpa using ENNReal.mul_lt_mul_left hK0 hKt ht
  have hKK : K < K * t := by rw [mul_comm]; exact hup
  have hlow : K / t < K := ENNReal.div_lt_of_lt_mul hKK
  have e1 := h.eventually (gt_mem_nhds hup)
  have e2 := h.eventually (lt_mem_nhds hlow)
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (e1.and e2)
  have hu0 : (0 : ℝ) < u := hu
  have hX : ∀ s : ℝ, 0 < s → ENNReal.ofReal (s ^ d) ≠ 0 ∧ ENNReal.ofReal (s ^ d) ≠ ⊤ := fun s hs =>
    ⟨(ENNReal.ofReal_pos.2 (pow_pos hs d)).ne', ENNReal.ofReal_ne_top⟩
  have hvol : ∀ s : ℝ, 0 ≤ s → (volume : Measure (EuclideanSpace ℝ (Fin d)))
      {y | Real.sqrt (‖y‖ ^ 2) ≤ s} = ENNReal.ofReal (s ^ d) * V := fun s hs => vol_level d s hs
  have hm : Measurable (fun y : EuclideanSpace ℝ (Fin d) => ‖y‖ ^ 2) := (continuous_norm.pow 2).measurable
  refine ⟨u / 2, by positivity, ?_, ?_⟩
  · refine cmp_zero ν volume ρ (fun y => ‖y‖ ^ 2) hm 1 (t * ENNReal.ofReal C)
      (ENNReal.mul_ne_top ht' ENNReal.ofReal_ne_top) (u / 2) (by positivity) ?_ ?_
    · show (volume : Measure (EuclideanSpace ℝ (Fin d))) {y | Real.sqrt (‖y‖ ^ 2) ≤ u / 2} ≠ ⊤
      rw [hvol _ (by positivity)]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hVt
    · intro s hs hsu
      have hs' : s ∈ Set.Ioo 0 u := ⟨hs, by linarith⟩
      obtain ⟨h1, -⟩ := hsub hs'
      have h1' : ν {x | Real.sqrt (ρ x) ≤ s} / ENNReal.ofReal (s ^ d) ≤ t * K := h1.le
      show 1 * ν {x | Real.sqrt (ρ x) ≤ s}
        ≤ t * ENNReal.ofReal C * (volume : Measure (EuclideanSpace ℝ (Fin d))) {y | Real.sqrt (‖y‖ ^ 2) ≤ s}
      rw [hvol s hs.le]
      obtain ⟨hX0, hXt⟩ := hX s hs
      calc 1 * ν {x | Real.sqrt (ρ x) ≤ s}
          = ν {x | Real.sqrt (ρ x) ≤ s} / ENNReal.ofReal (s ^ d) * ENNReal.ofReal (s ^ d) := by
            rw [one_mul, ENNReal.div_mul_cancel hX0 hXt]
        _ ≤ t * K * ENNReal.ofReal (s ^ d) := by gcongr
        _ = t * ENNReal.ofReal C * (ENNReal.ofReal (s ^ d) * V) := by rw [hKdef]; ring
  · refine cmp_zero volume ν (fun y => ‖y‖ ^ 2) ρ hρ (ENNReal.ofReal C) t ht' (u / 2) (by positivity)
      (measure_ne_top ν _) ?_
    intro s hs hsu
    have hs' : s ∈ Set.Ioo 0 u := ⟨hs, by linarith⟩
    obtain ⟨-, h2⟩ := hsub hs'
    have h2' : K < ν {x | Real.sqrt (ρ x) ≤ s} / ENNReal.ofReal (s ^ d) * t :=
      (ENNReal.div_lt_iff (Or.inl ht0) (Or.inl ht')).1 h2
    have h2'' := h2'.le
    show ENNReal.ofReal C * (volume : Measure (EuclideanSpace ℝ (Fin d))) {y | Real.sqrt (‖y‖ ^ 2) ≤ s}
      ≤ t * ν {x | Real.sqrt (ρ x) ≤ s}
    rw [hvol s hs.le]
    obtain ⟨hX0, hXt⟩ := hX s hs
    calc ENNReal.ofReal C * (ENNReal.ofReal (s ^ d) * V) = K * ENNReal.ofReal (s ^ d) := by
          rw [hKdef]; ring
      _ ≤ ν {x | Real.sqrt (ρ x) ≤ s} / ENNReal.ofReal (s ^ d) * t * ENNReal.ofReal (s ^ d) := by
          gcongr
      _ = t * ν {x | Real.sqrt (ρ x) ≤ s} := by
          rw [mul_comm _ t, mul_assoc, ENNReal.div_mul_cancel hX0 hXt]
end GlobalTheory.SmallBallProd
