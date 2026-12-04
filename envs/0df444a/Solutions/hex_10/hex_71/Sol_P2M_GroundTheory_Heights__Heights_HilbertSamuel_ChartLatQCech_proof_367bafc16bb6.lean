-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartLatQCech_proof_367bafc16bb6
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T13:32:07.72804+00:00
-- url     : https://prove2.me/submissions/f569e1fd-8649-452d-8cb5-8969ff876112

import Mathlib
import Definitions.hex_b0.hex_63.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsChartLatQCech
import Definitions.hex_39.hex_9f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenOnFibres
import Definitions.hex_93.hex_cd.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PZeroCocycleSection
import Definitions.hex_cc.hex_e1.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PChartLatQCech
import Theorems.hex_ba.hex_c3.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartLatQCech_cellMon_aevalQ_ne_2e20492a0007
import Theorems.hex_e3.hex_ff.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartLatQCech_val_liftOfLE_b2cc174c1f64
import Theorems.hex_f1.hex_18.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartLatQCech_locPart_liftOfLE_0696e274e3f4
import Theorems.hex_b7.hex_da.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartLatQCech_eq_zero_of_val_75d155bdabb7
import Theorems.hex_97.hex_76.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartLatQCech_eq_of_val_eq_4b57803337b0
import Theorems.hex_70.hex_9c.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartLatQCech_exists_rep_e3cdedb553fc
import Theorems.hex_2a.hex_77.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartLatQCech_val_mul_mem_chartRingQ_cd31b2d1c8db
import Theorems.hex_d2.hex_81.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartLatQCech_val_chart_eq_3e528ba52468
import Theorems.hex_b8.hex_d1.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartLatQCech_cell_good_cab441e3467d
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_48.hex_69.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_smul
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_0a.hex_d7.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_cechD_zero_eq_zero_2f833dfd3279
import Theorems.hex_64.hex_61.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_cellChart_mem_d182b281da33
import Theorems.hex_6e.hex_57.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_cellMon_mono_f8d3d71db184
import Theorems.hex_ce.hex_04.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_cellRes_of_le_da3efbb3ed84
import Theorems.hex_56.hex_8c.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_cmon_mem_2a2df3a9625f
import Theorems.hex_a0.hex_e9.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_subsingleton_loc_1a24d5a091bb
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_12.hex_29.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ZeroCocycleSection_chartCell_good_3e91037a10cd
import Theorems.hex_75.hex_c8.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ZeroCocycleSection_eq_chartCell_0e11c7255772
import Theorems.hex_a9.hex_e3.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ZeroCocycleSection_val_chart_eq_ac4d28e5f3c5
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open ChartLatQCech GenOnFibres ZeroCocycleSection
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
namespace ChartLatQCech
theorem _root_.solution : ChartLatQCech.Statement := by
  intro K _ _ ι _ _ Ω _ _ y d b hA
  classical
  obtain ⟨c0, hc0⟩ : ∃ c0 : ∀ k, ι k, ∀ k, y ⟨k, c0 k⟩ ≠ 0 := by
    choose c0 hc0 using hA.2.1.2.2
    refine ⟨c0, fun k h => hc0 k ?_⟩
    show mConeMap y (X ⟨k, c0 k⟩) = 0
    simp [mConeMap, h]
  have hZ : ∀ v ∈ KH.cechZc ι (KH.quotPart ℚ (idealOver y ℚ)) b 0,
      (∀ J : KH.Cell K ι 0, v J ∈ KH.locPart ι (KH.quotPart ℚ (idealOver y ℚ)) (KH.cellMon ℚ J.1) b) ∧
        KH.cechD ℚ ι _ 0 v = 0 := fun v hv =>
    ⟨fun J => (Submodule.mem_inf.mp hv).1 J (Set.mem_univ _), (Submodule.mem_inf.mp hv).2⟩
  let Ψ : ↥(KH.cechZc ι (KH.quotPart ℚ (idealOver y ℚ)) b 0) →ₗ[ℚ] Ω :=
    { toFun := fun v => val y _ (v.1 (chartCell c0))
      map_add' := fun v w => val_add _ _ _
      map_smul' := fun r v => val_smul _ r _ }
  have hinj : Function.Injective Ψ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    rw [LinearMap.mem_ker] at hv
    obtain ⟨hloc, hz⟩ := hZ v.1 v.2
    refine Subtype.ext (funext fun J => ?_)
    by_cases hJ : ∀ k, y ⟨k, cellChart J k⟩ ≠ 0
    · have eJ := eq_chartCell (cellChart_mem J)
      have h1 : val y _ (v.1 (chartCell (cellChart J))) = 0 := by
        rw [← val_chart_eq hz hc0 hJ]
        exact hv
      have h2 := eq_zero_of_val (cellMon_aevalQ_ne (chartCell_good hJ)) (hloc _) h1
      rw [← eJ] at h2
      exact h2
    · push Not at hJ
      obtain ⟨k, h0⟩ := hJ
      have := subsingleton_loc (S := ℚ) (y := y) (cellChart_mem J k) h0
      exact Subsingleton.elim _ _
  have hrange : LinearMap.range Ψ = chartLatQ y b 1 := by
    ext s
    constructor
    · rintro ⟨v, rfl⟩
      obtain ⟨hloc, hz⟩ := hZ v.1 v.2
      intro c hc
      have h := val_mul_mem_chartRingQ hc (hloc (chartCell c))
      show val y _ (v.1 (chartCell c0)) * _ ∈ chartRingQ y c
      rw [val_chart_eq hz hc0 hc]
      simp only [Nat.cast_one, one_mul]
      exact h
    · intro hs
      have hex : ∀ J : KH.Cell K ι 0, (∀ k, y ⟨k, cellChart J k⟩ ≠ 0) →
          ∃ x ∈ KH.locPart ι (KH.quotPart ℚ (idealOver y ℚ)) (KH.cellMon ℚ J.1) b, val y _ x = s := by
        intro J hJ
        have h := hs (cellChart J) hJ
        simp only [Nat.cast_one, one_mul] at h
        exact exists_rep (cellMon_aevalQ_ne (cell_good J hJ)) (cellChart J) hJ
          (fun e => cmon_mem ℚ (cellChart_mem J) e) h
      let w : KH.CechC ℚ ι (MRingOver ℚ ι ⧸ idealOver y ℚ) 0 := fun J =>
        if h : ∃ x ∈ KH.locPart ι (KH.quotPart ℚ (idealOver y ℚ)) (KH.cellMon ℚ J.1) b, val y _ x = s then
          h.choose else 0
      have hw : ∀ J, w J ∈ KH.locPart ι (KH.quotPart ℚ (idealOver y ℚ)) (KH.cellMon ℚ J.1) b := by
        intro J
        simp only [w]
        split_ifs with h
        exacts [h.choose_spec.1, zero_mem _]
      have hwv : ∀ J : KH.Cell K ι 0, (∀ k, y ⟨k, cellChart J k⟩ ≠ 0) → val y _ (w J) = s := by
        intro J hJ
        simp only [w]
        rw [dif_pos (hex J hJ)]
        exact (hex J hJ).choose_spec.2
      have hwZ : w ∈ KH.cechZc ι (KH.quotPart ℚ (idealOver y ℚ)) b 0 := by
        refine Submodule.mem_inf.mpr ⟨fun J _ => hw J, ?_⟩
        rw [Submodule.restrictScalars_mem, LinearMap.mem_ker]
        funext I
        refine cechD_zero_eq_zero _ I fun J J' hJ hJ' => ?_
        by_cases hbad : ∃ k, ∃ i ∈ I.1 k, y ⟨k, i⟩ = 0
        · obtain ⟨k, i, hi, h0⟩ := hbad
          have := subsingleton_loc (S := ℚ) (y := y) hi h0
          exact Subsingleton.elim _ _
        · push Not at hbad
          have hI := cellMon_aevalQ_ne hbad
          have hJc : ∀ k, y ⟨k, cellChart J k⟩ ≠ 0 := fun k => hbad k _ (hJ k (cellChart_mem J k))
          have hJc' : ∀ k, y ⟨k, cellChart J' k⟩ ≠ 0 := fun k => hbad k _ (hJ' k (cellChart_mem J' k))
          rw [cellRes_of_le (cellMon_mono hJ), cellRes_of_le (cellMon_mono hJ')]
          refine eq_of_val_eq hI (locPart_liftOfLE _ (hw J)) (locPart_liftOfLE _ (hw J')) ?_
          rw [val_liftOfLE _ hI, val_liftOfLE _ hI, hwv J hJc, hwv J' hJc']
      refine ⟨⟨w, hwZ⟩, ?_⟩
      show val y _ (w (chartCell c0)) = s
      refine hwv _ fun k => ?_
      rw [Finset.mem_singleton.mp (cellChart_mem (chartCell c0) k)]
      exact hc0 k
  have e0 : KH.cechHc ι (KH.quotPart ℚ (idealOver y ℚ)) b 0 ≃ₗ[ℚ]
      ↥(KH.cechZc ι (KH.quotPart ℚ (idealOver y ℚ)) b 0) :=
    Submodule.quotEquivOfEqBot _ (by
      rw [show KH.cechBc ι (KH.quotPart ℚ (idealOver y ℚ)) b 0 = ⊥ from rfl, Submodule.comap_bot,
        Submodule.ker_subtype])
  exact ⟨(LinearEquiv.ofEq _ _ hrange).symm.trans ((LinearEquiv.ofInjective Ψ hinj).symm.trans e0.symm)⟩
end ChartLatQCech
end GroundTheory.Heights₂.Heights.HilbertSamuel
