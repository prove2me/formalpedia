-- Prove2me | solution 1 for PositivityTheory.Xgp.c_sqsys.met
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T14:33:42.973963+00:00
-- url     : https://prove2.me/submissions/5fa47ff7-f759-4f1f-86fc-a40d050d8a9b

import Mathlib
import Definitions.hex_ab.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverFramesValueAtPoint
import Definitions.hex_52.hex_36.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverArithmeticFirst
import Definitions.hex_55.hex_11.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverArithmeticFifth
import Definitions.hex_91.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverArithmeticEighth
import Definitions.hex_f7.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_TransPtBase
import Definitions.hex_c6.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SamePotBlock
import Definitions.hex_ad.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverArithmeticSecondStatement
import Definitions.hex_54.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverFramesAtPointStatement
import Definitions.hex_74.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PullbackPullback
import Definitions.hex_0d.hex_90.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_IsOpenHoloPreimage
import Theorems.hex_63.hex_4f.Thm_PositivityTheory_Xgp_c_sqsys_log_smul
import Theorems.hex_77.hex_17.Thm_PositivityTheory_Xgp_c_sqsys_sum_dy
import Theorems.hex_e1.hex_9c.Thm_PositivityTheory_Xgp_c_sqsys_exists_exact
import Theorems.hex_7d.hex_5a.Thm_PositivityTheory_Xgp_c_sqsys_img_exact
import Theorems.hex_73.hex_64.Thm_GlobalTheory_CompanionTheory_Ar_PB_CPts_base_mem
import Theorems.hex_25.hex_46.Thm_GlobalTheory_CompanionTheory_Ar_PB_CPts_flag_fwd
import Theorems.hex_ce.hex_d9.Thm_GlobalTheory_CompanionTheory_Ar_PB_CovLift_comp_orbit
import Theorems.hex_9e.hex_ee.Thm_GlobalTheory_CompanionTheory_Ar_PB_CovMap_LocImg_base_orbit
import Theorems.hex_c3.hex_a1.Thm_GlobalTheory_CompanionTheory_Ar_PB_CovMap_LocImg_comp_orbit
import Theorems.hex_83.hex_cf.Thm_GlobalTheory_CompanionTheory_Ar_PB_CovMap_LocImg_exists_blk_cover
import Theorems.hex_fd.hex_f4.Thm_GlobalTheory_CompanionTheory_Ar_PB_CovMap_LocImg_ideal_orbit
import Theorems.hex_d0.hex_d3.Thm_GlobalTheory_CompanionTheory_Ar_PB_CovMap_LocImg_img_base
import Theorems.hex_6f.hex_ff.Thm_GlobalTheory_CompanionTheory_Ar_PB_CovMap_LocImg_img_spec
import Theorems.hex_36.hex_00.Thm_GlobalTheory_CompanionTheory_Ar_PB_CovMap_LocImg_valAt_orbit
import Theorems.hex_2c.hex_3b.Thm_GlobalTheory_CompanionTheory_Ar_PB_FibreCount_chart_ne
import Theorems.hex_f5.hex_95.Thm_GlobalTheory_CompanionTheory_Ar_PB_FibreCount_comp_orbit
import Theorems.hex_b1.hex_49.Thm_GlobalTheory_CompanionTheory_Ar_PB_FibreCount_exists_normal_base
import Theorems.hex_83.hex_58.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_orbit_symm
import Theorems.hex_d6.hex_6b.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_orbit_trans
import Theorems.hex_ed.hex_49.Thm_GlobalTheory_T_flag_cover_base_point_in_points
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_5d.hex_7d.Thm_P2M_GroundTheory_Heights__Heights_CoordinateConeArithVar_isMultiHomogIdeal_e52032a6c383
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_21.hex_28.Thm_ReciprocityTheory_ChartRestriction_G_Geo_mem_mcPts_of_sameOrbit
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
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
open GlobalTheory.CompanionTheory.Ar.PB.WSq GlobalTheory.CompanionTheory.Ar.PB.CovMap GlobalTheory.CompanionTheory.Ar.PB.CovGraph GlobalTheory.CompanionTheory.Ar.PB.CovMap.LocImg
noncomputable section
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.c_sqsys
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Φ : Type} [Field Φ] {y : (Σ k, ι k) → Φ}
  {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N j : ℕ}
variable {K' : Type} [Fintype K'] {ι' : K' → Type} [∀ k, Fintype (ι' k)] {Φ' : Type} [Field Φ'] {y' : (Σ k, ι' k) → Φ'}
variable {M : FlagModel y Ψ N j} {M' : FlagModel y' Ψ N j}
variable {n d : ℕ} {BM : BaseMetric M n} {FA : FlagAn BM d} {Cv : FlagCover M' M}
namespace PositivityTheory.Xgp.c_sqsys
theorem _root_.solution (CR : CovReal FA Cv) {z : (Σ k, ι' k) → ℂ} (hz : z ∈ mcPts (mCoordIdeal y'))
    {F' : FrameData ι' Ψ N M'.Ω M'.blk} {F : FrameData ι Ψ N M.Ω M.blk} (hF' : M'.IsFrame F') (hF : M.IsFrame F)
    (hg' : M'.GoodAt F' (mCoordIdeal (basePart M'.blk z)))
    (hg : M.GoodAt F (mCoordIdeal (basePart M'.blk z ∘ Cv.v))) (p : Ψ × Fin N) :
    Real.log ((CR.Re.ref p).h z) = Real.log ((fsHerm ι (M.dy p)).h (img Cv F' F z)) +
      ∑ kb, (M.b p kb : ℝ) * Real.log ‖(basePart M'.blk z ∘ Cv.v) ⟨kb, F.c kb⟩‖ -
      ∑ kb, (M'.b p kb : ℝ) * Real.log ‖basePart M'.blk z ⟨kb, F'.c kb⟩‖ +
      (M.blk p).elim (Real.log ‖valAt M.x (F.υ p) (basePart M'.blk z ∘ Cv.v)‖) (fun _ => 0) -
      (M'.blk p).elim (Real.log ‖valAt M'.x (F'.υ p) (basePart M'.blk z)‖) (fun _ => 0) +
      Real.log ‖detFac j p.2 (Cv.trans F' F (basePart M'.blk z) p.1)‖ := by
  have hb := CPts.base_mem M' hz
  have hbv := (GlobalTheory.T.flag_cover_base_point_in_points K ι Φ y Ψ N j M K' ι' Φ' y' M' Cv _ hb).1
  have hI' := CoordinateConeArithVar.isMultiHomogIdeal y'
  obtain ⟨z₁, o₁, n₁⟩ := FibreCount.exists_normal_base M'.blk F'.c z fun k => FibreCount.chart_ne (hg'.1 k)
  obtain ⟨h, H⟩ := CPts.flag_fwd M' hF' (mem_mcPts_of_sameOrbit hI' o₁ hz)
    (by rw [ideal_orbit (base_orbit o₁)]; exact hg') n₁
  obtain ⟨z₂, o₂, -, hex⟩ := exists_exact M' H
  have o := orbit_trans o₂ o₁
  have hz₂ := mem_mcPts_of_sameOrbit hI' o hz
  have ob := base_orbit (blk := M'.blk) o
  have obv := comp_orbit Cv.block ob
  have htr : Cv.trans F' F (basePart M'.blk z₂) p.1 = Cv.trans F' F (basePart M'.blk z) p.1 := by
    ext a c
    exact valAt_orbit ob hb _
  obtain ⟨c, hc, rfl⟩ := o
  obtain ⟨hw, -⟩ := img_spec K ι Φ y Ψ N j M K' ι' Φ' y' M' Cv z F' F hz hF' hF hg' hg
  have hch : ∀ k, (basePart M'.blk z ∘ Cv.v) ⟨k, F.c k⟩ ≠ 0 := fun k => FibreCount.chart_ne (hg.1 k)
  obtain ⟨e, he, heb, hes⟩ : ∃ e : K → ℂ, (∀ k, e k ≠ 0) ∧
      (∀ kb : NonPluckerBlocks M.blk, e kb.1 = ((basePart M'.blk z ∘ Cv.v) ⟨kb, F.c kb⟩)⁻¹) ∧
      ∀ k k', M.blk p = some k → M'.blk p = some k' → e k = c k' := by
    refine ⟨fun k => if hk : ∀ p, M.blk p ≠ some k then ((basePart M'.blk z ∘ Cv.v) ⟨⟨k, hk⟩, F.c ⟨k, hk⟩⟩)⁻¹
      else (M'.blk p).elim 1 c, fun k => ?_, fun kb => dif_pos kb.2, fun k k' h1 h2 => ?_⟩
    · dsimp only
      split_ifs with hk
      · exact inv_ne_zero (hch _)
      · cases M'.blk p <;> simp [hc]
    · dsimp only
      rw [dif_neg fun h => h p h1, h2]
      rfl
  have ow : SameOrbit (fun q => e q.1 * img Cv F' F z q) (img Cv F' F z) := ⟨e, he, rfl⟩
  have owb : SameOrbit (basePart M.blk fun q => e q.1 * img Cv F' F z q) (basePart M'.blk z ∘ Cv.v) := by
    rw [← img_base Cv F' F z]; exact base_orbit ow
  have hM := CR.metric _ hz₂ _ (mem_mcPts_of_sameOrbit (CoordinateConeArithVar.isMultiHomogIdeal y) ow hw) F' F hF' hF
    (by rw [ideal_orbit ob]; exact hg') (by rw [ideal_orbit obv]; exact hg) (orbit_trans owb (orbit_symm obv)) p (h p.1)
    (H.2.1 _).1 (H.2.1 _).2 (hex p) ⟨fun kb => by
      show e kb.1 * basePart M.blk (img Cv F' F z) ⟨kb, F.c kb⟩ = 1
      rw [heb, img_base, inv_mul_cancel₀ (hch kb)], fun k hk m => by
      obtain ⟨k', hk'⟩ := exists_blk_cover M' hk
      have h1 := img_exact Cv z F' F h hb hF' hg' (fun τ => (H.2.1 τ).1) hk hk' (a := (c k')⁻¹) (fun m' => by
        have h2 := (hex p).2 k' hk' m'
        simp only [valAt_orbit ob hb] at h2
        rw [plk, ← h2, inv_mul_cancel_left₀ (hc k')]) m
      simp only [valAt_orbit owb hbv, htr]
      rw [h1, hes k k' hk hk', mul_inv_cancel_left₀ (hc k')]
      rfl⟩
  rw [log_smul _ c hc hz.1, log_smul _ e he hw.1, CR.ref_deg, show (fsHerm ι (M.dy p)).a = M.dy p from rfl,
    sum_dy, sum_dy, htr] at hM
  simp only [FlagModel.upsLog, valAt_orbit ob hb, valAt_orbit owb hbv, heb, norm_inv, Real.log_inv] at hM
  have hcb : ∀ kb : NonPluckerBlocks M'.blk, Real.log ‖c kb.1‖ = -Real.log ‖basePart M'.blk z ⟨kb, F'.c kb⟩‖ := fun kb => by
    have h1 : c kb.1 * basePart M'.blk z ⟨kb, F'.c kb⟩ = 1 := (hex p).1 kb
    rw [eq_inv_of_mul_eq_one_left h1, norm_inv, Real.log_inv]
  have hel : (M'.blk p).elim 0 (fun k => Real.log ‖c k‖) = (M.blk p).elim 0 fun k => Real.log ‖e k‖ := by
    cases hp : M.blk p with
    | none => rw [(M'.blk_none p).2 ((M.blk_none p).1 hp)]; rfl
    | some k =>
      obtain ⟨k', hk'⟩ := exists_blk_cover M' hp
      simp only [hk', Option.elim, hes k k' hp hk']
  simp only [hcb, hel, mul_neg, Finset.sum_neg_distrib] at hM
  linarith
end PositivityTheory.Xgp.c_sqsys
