-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.WSq.FamCh.charts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T02:10:15.341136+00:00
-- url     : https://prove2.me/submissions/40fb46fc-4405-4707-a47a-5818722f42bb

import Mathlib
import Definitions.hex_cb.hex_60.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BasePartFlagPt
import Definitions.hex_37.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BaseVectorProperties
import Definitions.hex_68.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LiftToLogResolutionAnalytic
import Definitions.hex_5d.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAnalyticSpaceNonempty
import Definitions.hex_e5.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAnalyticProjectionBijective
import Definitions.hex_af.hex_e4.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogResolutionFunctorialHolomorphic
import Definitions.hex_05.hex_39.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAdjacentPluckerOrbit
import Definitions.hex_f6.hex_29.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagPointInMultiprojectivePoints
import Definitions.hex_28.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAdjacentTwistedResolutionThirdStatement
import Definitions.hex_9b.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BaseChartHolomorphicCompositionStatement
import Definitions.hex_c6.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAdjacentArithVarietyFirstStatement
import Definitions.hex_55.hex_48.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAdjacentTwistedResolutionFifth
import Theorems.hex_ef.hex_09.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_FamCh_same_block
import Theorems.hex_3e.hex_33.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_FamCh_flags_ok
import Theorems.hex_8d.hex_9b.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_FamCh_hfam_update
import Theorems.hex_8d.hex_db.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_FamCh_an_hfam
import Theorems.hex_6b.hex_c2.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_FamCh_an_chart_comp
import Theorems.hex_38.hex_92.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_FamCh_an_tail
import Theorems.hex_16.hex_7b.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_FamCh_an_tail_tail
import Theorems.hex_b1.hex_14.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_FamCh_pull_base
import Theorems.hex_cd.hex_dc.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_FamCh_an_flagPt
import Theorems.hex_da.hex_09.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_FamCh_an_wVec
import Theorems.hex_b2.hex_d3.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_FamCh_base_orbit
import Theorems.hex_69.hex_08.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_FamCh_fst_orbit
import Theorems.hex_75.hex_26.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_FamCh_snd_orbit
import Theorems.hex_e7.hex_12.Thm_GlobalTheory_CompanionTheory_Ar_PB_CovMap_LocImg_An_LocAn_det
import Theorems.hex_9e.hex_ee.Thm_GlobalTheory_CompanionTheory_Ar_PB_CovMap_LocImg_base_orbit
import Theorems.hex_46.hex_ae.Thm_GlobalTheory_CompanionTheory_Ar_PB_HoloLift_holo_of_analytic_lift
import Theorems.hex_b9.hex_2a.Thm_GlobalTheory_CompanionTheory_Ar_PB_Proj_not_mem_mcPts_top
import Theorems.hex_00.hex_6f.Thm_GlobalTheory_CompanionTheory_Ar_PB_Proj_orbit_symm
import Theorems.hex_40.hex_56.Thm_GlobalTheory_CompanionTheory_Ar_PB_Proj_orbit_trans
import Theorems.hex_22.hex_96.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_FC_basePart_flagPt
import Theorems.hex_0a.hex_ce.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_FC_bvec_good
import Theorems.hex_c0.hex_de.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_FC_flagPt_mem_mcPts
import Theorems.hex_c4.hex_22.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_FC_fstPt_sndPt_wVec
import Theorems.hex_0e.hex_5c.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_FC_re_pi_bijective
import Theorems.hex_39.hex_e3.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_FibNonempty_flagAn_S_nonempty
import Theorems.hex_83.hex_58.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_orbit_symm
import Theorems.hex_d6.hex_6b.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_orbit_trans
import Theorems.hex_56.hex_1a.Thm_GlobalTheory_T_flag_adjacent_arith_variety_first
import Theorems.hex_4a.hex_db.Thm_GlobalTheory_T_flag_adjacent_twisted_resolution_third
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_3a.hex_d8.Thm_GroundTheory_Automorphic_HermitianForm_equivOfIsometry_apply
import Theorems.hex_52.hex_ac.Thm_GroundTheory_Automorphic_HermitianForm_restrict_apply
import Theorems.hex_bc.hex_05.Thm_GroundTheory_Automorphic_conj_conj
import Theorems.hex_a0.hex_42.Thm_GroundTheory_Automorphic_finiteAdeleUnitaryEquiv_apply
import Theorems.hex_76.hex_44.Thm_GroundTheory_Automorphic_matrixCoords_zero
import Theorems.hex_78.hex_8f.Thm_GroundTheory_Automorphic_unitaryPiEquiv_apply
import Theorems.hex_00.hex_9b.Thm_GroundTheory_Global_IdeleGroup_coe_finiteEmbedding
import Theorems.hex_16.hex_4a.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj
import Theorems.hex_04.hex_92.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj_diagonal
import Theorems.hex_4e.hex_63.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteEmbedding
import Theorems.hex_f3.hex_08.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj
import Theorems.hex_cb.hex_99.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj_diagonal
import Theorems.hex_a4.hex_30.Thm_GroundTheory_Global_IdeleGroup_finiteAdeleSingle_apply_self
import Theorems.hex_01.hex_52.Thm_GroundTheory_Global_IdeleGroup_finiteProj_finiteEmbedding
import Theorems.hex_75.hex_53.Thm_GroundTheory_Global_IdeleGroup_finiteUnitsEquiv_apply
import Theorems.hex_c6.hex_e8.Thm_GroundTheory_Global_IdeleGroup_infiniteProj_infiniteEmbedding
import Theorems.hex_df.hex_db.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_fst
import Theorems.hex_13.hex_87.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_snd
import Theorems.hex_58.hex_1c.Thm_GroundTheory_Global_RestrictedProduct_continuousUnitsEquiv_apply
import Theorems.hex_62.hex_08.Thm_GroundTheory_Global_residueFieldEquiv_mk
import Theorems.hex_cd.hex_13.Thm_GroundTheory_LocalField_coe_normUnits
import Theorems.hex_70.hex_f9.Thm_GroundTheory_LocalField_ord_zero
import Theorems.hex_32.hex_4f.Thm_GroundTheory_LocalField_residueAlgEquiv_residue
import Theorems.hex_18.hex_0b.Thm_GroundTheory_LocalField_unitsEquivResidueProd_fst
import Theorems.hex_35.hex_67.Thm_GroundTheory_LocalField_unitsEquivResidueProd_symm_apply
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_b8.hex_ed.Thm_PositivityTheory_Xgp_W_HasVal_sub
import Theorems.hex_93.hex_5b.Thm_PositivityTheory_Xgp_W_IsPt_comp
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
attribute [local simp] GroundTheory.Automorphic.HermitianForm.equivOfIsometry_apply
attribute [local simp] GroundTheory.Automorphic.HermitianForm.restrict_apply
attribute [local simp] GroundTheory.Automorphic.conj_conj
attribute [local simp] GroundTheory.Automorphic.finiteAdeleUnitaryEquiv_apply
attribute [local simp] GroundTheory.Automorphic.matrixCoords_zero
attribute [local simp] GroundTheory.Automorphic.unitaryPiEquiv_apply
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteAdeleSingle_apply_self
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteProj_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.IdeleGroup.infiniteProj_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_fst
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_snd
attribute [local simp] GroundTheory.Global.RestrictedProduct.continuousUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.residueFieldEquiv_mk
attribute [local simp] GroundTheory.LocalField.coe_normUnits
attribute [local simp] GroundTheory.LocalField.ord_zero
attribute [local simp] GroundTheory.LocalField.residueAlgEquiv_residue
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_fst
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_symm_apply
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
open GlobalTheory.CompanionTheory.Ar.PB.WSq
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.WSq GlobalTheory.CompanionTheory.Ar.PB.WSq.FamCh
namespace GlobalTheory.CompanionTheory.Ar.PB.WSq.FamCh
theorem _root_.solution : ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (Φ : Type) [Field Φ] (y : (Σ k, ι k) → Φ) (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N j : ℕ) (M : FlagModel y Ψ N j) (n d : ℕ) (BM : BaseMetric M n) (FA : FlagAn BM d) (τ : Ψ) (a b : Fin N) (k₀ : K) (ca cb : Fin N), (b : ℕ) = a + 1 → ((b : ℕ) < j ∨ j ≤ (a : ℕ)) → M.blk (τ, a) = some k₀ → (ca : ℕ) = lastCol N j a → (cb : ℕ) = ca + 1 → ∀ (RW : AnLogRes (mCoordIdeal (M.wCo (τ, a) k₀ ca cb RatFunc.X)) ⊤ (d + 2)) (q : Fin 2 → RW.X → FA.S.X), (∀ i, HoloMap RW.A FA.S.A (q i)) → (∀ x x₀, FA.Re.π x₀ = q 0 x → SameOrbit (FA.Re.R.lift x₀ x₀) (fstPt k₀ (RW.lift x x))) → (∀ x x₀, FA.Re.π x₀ = q 1 x → SameOrbit (FA.Re.R.lift x₀ x₀) (sndPt k₀ (RW.lift x x))) → (Function.Injective fun w => (q 0 w, q 1 w)) → ∀ (l : Fin BM.q) (Un : Set (Fin d → ℂ)) (H : Ψ → (Fin d → ℂ) → Matrix (Fin N) (Fin N) ℂ) (bp : (Fin d → ℂ) → BM.Rb.X), IsOpen Un → (∀ τ' r s, AnalyticOnNhd ℂ (fun w => H τ' w r s) Un) → ContinuousOn bp Un → (∀ k, AnalyticOnNhd ℂ (BM.Rb.A.chart k ∘ bp) (Un ∩ bp ⁻¹' (BM.Rb.A.chart k).source)) → (∀ w ∈ Un, bp w ∈ BM.O l \ bdry BM.s ∧ ∀ τ', IsBlockDiag j (H τ' w) ∧ (H τ' w).det ≠ 0) → ∃ (ΦY : (Fin (d + 1) → ℂ) → FA.S.X) (ΦW : (Fin (d + 2) → ℂ) → RW.X), ContinuousOn ΦY {z | Fin.tail z ∈ Un} ∧ (∀ k, AnalyticOnNhd ℂ (FA.S.A.chart k ∘ ΦY) ({z | Fin.tail z ∈ Un} ∩ ΦY ⁻¹' (FA.S.A.chart k).source)) ∧ ContinuousOn ΦW {z | Fin.tail (Fin.tail z) ∈ Un} ∧ (∀ k, AnalyticOnNhd ℂ (RW.A.chart k ∘ ΦW) ({z | Fin.tail (Fin.tail z) ∈ Un} ∩ ΦW ⁻¹' (RW.A.chart k).source)) ∧ (∀ z : Fin (d + 1) → ℂ, Fin.tail z ∈ Un → FA.pr (ΦY z) = bp (Fin.tail z) ∧ ∀ x₀, FA.Re.π x₀ = ΦY z → SameOrbit (FA.Re.R.lift x₀ x₀) (FC.flagPt M (BM.F l) (FC.bvec BM l (bp (Fin.tail z))) (Function.update (fun τ' => H τ' (Fin.tail z)) τ (H τ (Fin.tail z) * (1 + Matrix.single cb ca (z 0)))))) ∧ (∀ z : Fin (d + 2) → ℂ, Fin.tail (Fin.tail z) ∈ Un → SameOrbit (RW.lift (ΦW z) (ΦW z)) (FC.wVec M (BM.F l) (FC.bvec BM l (bp (Fin.tail (Fin.tail z)))) (Function.update (fun τ' => H τ' (Fin.tail (Fin.tail z))) τ (H τ (Fin.tail (Fin.tail z)) * (1 + Matrix.single cb ca (z 0)))) τ a k₀ ca cb (z 1 - z 0)) ∧ q 0 (ΦW z) = ΦY (Fin.cons (z 0) (Fin.tail (Fin.tail z))) ∧ q 1 (ΦW z) = ΦY (Fin.tail z)) := by
  intro K _ ι _ Φ _ y Ψ _ _ N j M n d BM FA τ a b k₀ ca cb hba hab hk₀ hca hcb RW q hq hq0 hq1 hqi l Un H bp hUn hH hbc hba' hOk
  have hne : ca ≠ cb := fun e => by rw [e] at hcb; omega
  have hsb := same_block M.j_le hba hab hca hcb
  have hbi := FC.re_pi_bijective K ι Φ y Ψ N j M n d BM FA
  haveI : Nonempty FA.S.X := FibNonempty.flagAn_S_nonempty K ι Φ y Ψ N j M n d BM FA
  haveI : Nonempty FA.Re.R.X := by
    obtain ⟨x⟩ := ‹Nonempty FA.S.X›
    exact (hbi.2 x).elim fun r _ => ⟨r⟩
  haveI : Nonempty RW.X := GlobalTheory.T.flag_adjacent_twisted_resolution_third K ι Φ y Ψ N j M n d BM FA τ a b k₀ ca cb hba hab hk₀ hca hcb RW
  have hO : ∀ w ∈ Un, bp w ∈ BM.O l := fun w hw => (hOk w hw).1.1
  have hfl : ∀ w ∈ Un, ∀ t τ', IsBlockDiag j (hfam H τ ca cb w t τ') ∧ (hfam H τ ca cb w t τ').det ≠ 0 :=
    fun w hw t => flags_ok (hOk w hw).2 τ hsb hne t
  have hnot : ∀ z, z ∉ mcPts FA.Re.J := fun z => by rw [FA.J_top]; exact Proj.not_mem_mcPts_top z
  have exY : ∀ z : Fin (d + 1) → ℂ, Fin.tail z ∈ Un → ∃ x, SameOrbit (FA.Re.R.lift x x)
      (FC.flagPt M (BM.F l) (FC.bvec BM l (bp (Fin.tail z))) (hfam H τ ca cb (Fin.tail z) (z 0))) := fun z hz =>
    FA.Re.R.surj _ (FC.flagPt_mem_mcPts K ι Φ y Ψ N j M n BM l _ (hO _ hz) _ (hfl _ hz _)) (hnot _)
  have exW : ∀ z : Fin (d + 2) → ℂ, Fin.tail (Fin.tail z) ∈ Un → ∃ x, SameOrbit (RW.lift x x)
      (FC.wVec M (BM.F l) (FC.bvec BM l (bp (Fin.tail (Fin.tail z)))) (hfam H τ ca cb (Fin.tail (Fin.tail z)) (z 0))
        τ a k₀ ca cb (z 1 - z 0)) := fun z hz =>
    RW.surj _ (GlobalTheory.T.flag_adjacent_arith_variety_first K ι Φ y Ψ N j M n BM d τ a b k₀ ca cb hba hab hk₀ hca hcb FA.Re.arith l _ (hO _ hz) _ _
      (hfl _ hz _)) (Proj.not_mem_mcPts_top _)
  choose! g hg using exY
  choose! ΦW hW using exW

  have hwc1 : Continuous (Fin.tail : (Fin (d + 1) → ℂ) → Fin d → ℂ) :=
    continuous_pi fun i => continuous_apply _
  have hwc2 : Continuous (fun z : Fin (d + 2) → ℂ => Fin.tail (Fin.tail z)) :=
    continuous_pi fun i => continuous_apply _
  have hV1 : IsOpen {z : Fin (d + 1) → ℂ | Fin.tail z ∈ Un} := hUn.preimage hwc1
  have hV2 : IsOpen {z : Fin (d + 2) → ℂ | Fin.tail (Fin.tail z) ∈ Un} := hUn.preimage hwc2
  have hp1 := pull_base BM.Rb.A hwc1 an_tail hbc hba'
  have hp2 := pull_base BM.Rb.A hwc2 an_tail_tail hbc hba'
  have hH1 : ∀ τ' r s, AnalyticOnNhd ℂ (fun z : Fin (d + 1) → ℂ => H τ' (Fin.tail z) r s) {z | Fin.tail z ∈ Un} :=
    fun τ' r s z hz => by
      have h1 : AnalyticAt ℂ (fun w => H τ' w r s) (Fin.tail z) := hH τ' r s _ hz
      exact h1.comp (an_tail z trivial)
  have hH2 : ∀ τ' r s, AnalyticOnNhd ℂ (fun z : Fin (d + 2) → ℂ => H τ' (Fin.tail (Fin.tail z)) r s)
      {z | Fin.tail (Fin.tail z) ∈ Un} :=
    fun τ' r s z hz => by
      have h1 : AnalyticAt ℂ (fun w => H τ' w r s) (Fin.tail (Fin.tail z)) := hH τ' r s _ hz
      exact AnalyticAt.comp (f := fun z : Fin (d + 2) → ℂ => Fin.tail (Fin.tail z)) h1 (an_tail_tail z trivial)
  have ht1 : AnalyticOnNhd ℂ (fun z : Fin (d + 1) → ℂ => z 0) {z | Fin.tail z ∈ Un} := fun z _ =>
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (d + 1) => ℂ) 0).analyticAt z
  have ht2 : AnalyticOnNhd ℂ (fun z : Fin (d + 2) → ℂ => z 0) {z | Fin.tail (Fin.tail z) ∈ Un} := fun z _ =>
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (d + 2) => ℂ) 0).analyticAt z
  have ht3 : AnalyticOnNhd ℂ (fun z : Fin (d + 2) → ℂ => z 1 - z 0) {z | Fin.tail (Fin.tail z) ∈ Un} := fun z hz =>
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (d + 2) => ℂ) 1).analyticAt z).sub (ht2 z hz)
  have anY : ∀ q', AnalyticOnNhd ℂ (fun z : Fin (d + 1) → ℂ => FC.flagPt M (BM.F l) (FC.bvec BM l (bp (Fin.tail z)))
      (hfam H τ ca cb (Fin.tail z) (z 0)) q') {z | Fin.tail z ∈ Un} :=
    an_flagPt BM l hV1 hp1.1 hp1.2 (fun z hz => hO _ hz) (fun z => hfam H τ ca cb (Fin.tail z) (z 0)) (an_hfam hH1 ht1)
  have anW : ∀ q', AnalyticOnNhd ℂ (fun z : Fin (d + 2) → ℂ => FC.wVec M (BM.F l) (FC.bvec BM l (bp (Fin.tail (Fin.tail z))))
      (hfam H τ ca cb (Fin.tail (Fin.tail z)) (z 0)) τ a k₀ ca cb (z 1 - z 0) q') {z | Fin.tail (Fin.tail z) ∈ Un} :=
    an_wVec BM l hV2 hp2.1 hp2.2 (fun z hz => hO _ hz) (fun z => hfam H τ ca cb (Fin.tail (Fin.tail z)) (z 0))
      (an_hfam hH2 ht2) τ a k₀ ca cb ht3
  obtain ⟨hgc, hga⟩ := HoloLift.holo_of_analytic_lift _ _ _ _ _ _ FA.Re.R FA.J_top _ _ g hV1 anY hg
  obtain ⟨hWc, hWa⟩ := HoloLift.holo_of_analytic_lift _ _ _ _ _ _ RW rfl _ _ ΦW hV2 anW hW
  refine ⟨fun z => FA.Re.π (g z), ΦW, FA.Re.holo.1.comp_continuousOn hgc,
    an_chart_comp FA.Re.R.A FA.S.A FA.Re.holo hV1 hgc hga, hWc, hWa, fun z hz => ⟨?_, fun x₀ hx₀ => ?_⟩,
    fun z hz => ⟨hW z hz, ?_, ?_⟩⟩
  · have h1 := FA.pr_eq (g z)
    have h2 := base_orbit M.blk (hg z hz)
    rw [FC.basePart_flagPt] at h2
    have h3 := (FC.bvec_good K ι Φ y Ψ N j M n BM l _ (hO _ hz)).2.2.2
    exact BM.Rb.inj _ _ (Proj.not_mem_mcPts_top _) (orbit_trans (orbit_symm h1) (orbit_trans h2 h3))
  · rw [hbi.1 hx₀]
    exact hg z hz
  · have hs := FC.fstPt_sndPt_wVec K ι Φ y Ψ N j M τ a b k₀ ca cb hba hab hk₀ hca hcb (BM.F l)
      (FC.bvec BM l (bp (Fin.tail (Fin.tail z)))) (hfam H τ ca cb (Fin.tail (Fin.tail z)) (z 0)) (z 1 - z 0)
    obtain ⟨x₀, hx₀⟩ := hbi.2 (q 0 (ΦW z))
    have o1 := hq0 (ΦW z) x₀ hx₀
    have o2 := fst_orbit k₀ (hW z hz)
    rw [hs.1] at o2
    have o3 := hg (Fin.cons (z 0) (Fin.tail (Fin.tail z))) (by simpa [Fin.tail_cons] using hz)
    rw [Fin.tail_cons, Fin.cons_zero] at o3
    rw [← hx₀, FA.Re.R.inj _ _ (hnot _) (orbit_trans o1 (orbit_trans o2 (orbit_symm o3)))]
  · have hs := FC.fstPt_sndPt_wVec K ι Φ y Ψ N j M τ a b k₀ ca cb hba hab hk₀ hca hcb (BM.F l)
      (FC.bvec BM l (bp (Fin.tail (Fin.tail z)))) (hfam H τ ca cb (Fin.tail (Fin.tail z)) (z 0)) (z 1 - z 0)
    obtain ⟨x₀, hx₀⟩ := hbi.2 (q 1 (ΦW z))
    have o1 := hq1 (ΦW z) x₀ hx₀
    have o2 := snd_orbit k₀ (hW z hz)
    rw [hs.2, hfam_update H τ hne, add_sub_cancel] at o2
    have o3 := hg (Fin.tail z) hz
    have e1 : Fin.tail z 0 = z 1 := by simp [Fin.tail]
    rw [e1] at o3
    rw [← hx₀, FA.Re.R.inj _ _ (hnot _) (orbit_trans o1 (orbit_trans o2 (orbit_symm o3)))]
end GlobalTheory.CompanionTheory.Ar.PB.WSq.FamCh
