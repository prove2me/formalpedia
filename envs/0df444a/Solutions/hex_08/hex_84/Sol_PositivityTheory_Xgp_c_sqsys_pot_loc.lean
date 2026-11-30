-- Prove2me | solution 1 for PositivityTheory.Xgp.c_sqsys.pot_loc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:50:01.562679+00:00
-- url     : https://prove2.me/submissions/65280c3e-d244-43c6-842d-8d080d8549cf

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
import Theorems.hex_d1.hex_e2.Thm_PositivityTheory_Xgp_c_sqsys_holo_mono
import Theorems.hex_2e.hex_d1.Thm_PositivityTheory_Xgp_c_sqsys_LocRe_congr
import Theorems.hex_45.hex_49.Thm_PositivityTheory_Xgp_c_sqsys_LocRe_zero
import Theorems.hex_db.hex_03.Thm_PositivityTheory_Xgp_c_sqsys_LocRe_smul
import Theorems.hex_e1.hex_ca.Thm_PositivityTheory_Xgp_c_sqsys_LocRe_sub
import Theorems.hex_15.hex_48.Thm_PositivityTheory_Xgp_c_sqsys_LocRe_sum
import Theorems.hex_dd.hex_b0.Thm_PositivityTheory_Xgp_c_sqsys_holo_comp_an
import Theorems.hex_c6.hex_4c.Thm_PositivityTheory_Xgp_c_sqsys_isOpen_holo_preimage
import Theorems.hex_63.hex_4f.Thm_PositivityTheory_Xgp_c_sqsys_log_smul
import Theorems.hex_40.hex_1b.Thm_PositivityTheory_Xgp_c_sqsys_met
import Theorems.hex_c6.hex_69.Thm_PositivityTheory_Xgp_c_sqsys_detFac_analytic
import Theorems.hex_4a.hex_71.Thm_PositivityTheory_Xgp_c_sqsys_val_ne_zero
import Theorems.hex_3f.hex_7d.Thm_PositivityTheory_Xgp_c_sqsys_locRe_val
import Theorems.hex_73.hex_64.Thm_GlobalTheory_CompanionTheory_Ar_PB_CPts_base_mem
import Theorems.hex_5c.hex_7f.Thm_GlobalTheory_CompanionTheory_Ar_PB_CPts_detFac_ne_zero
import Theorems.hex_9d.hex_0e.Thm_GlobalTheory_CompanionTheory_Ar_PB_CovMap_LocImg_An_LocAn_add
import Theorems.hex_33.hex_84.Thm_GlobalTheory_CompanionTheory_Ar_PB_CovMap_LocImg_An_LocAn_sum
import Theorems.hex_c4.hex_47.Thm_GlobalTheory_CompanionTheory_Ar_PB_CovMap_LocImg_FrameChange_detFac_ne_zero
import Theorems.hex_6f.hex_ff.Thm_GlobalTheory_CompanionTheory_Ar_PB_CovMap_LocImg_img_spec
import Theorems.hex_2c.hex_3b.Thm_GlobalTheory_CompanionTheory_Ar_PB_FibreCount_chart_ne
import Theorems.hex_16.hex_e7.Thm_GlobalTheory_CompanionTheory_Ar_PB_FibreCount_trans_unit
import Theorems.hex_96.hex_e9.Thm_GlobalTheory_T_flag_cover_arithmetic_second
import Theorems.hex_ed.hex_49.Thm_GlobalTheory_T_flag_cover_base_point_in_points
import Theorems.hex_28.hex_31.Thm_GlobalTheory_T_flag_cover_frames_at_point
import Theorems.hex_20.hex_19.Thm_GlobalTheory_T_flag_model_base_projection_points
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_cb.hex_66.Thm_GroundTheory_Arith_Toric_LowerBound_sum
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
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
theorem _root_.solution (CR : CovReal FA Cv) (hy : IsArithVar (mCoordIdeal y) (d + 2))
    (hy' : IsArithVar (mCoordIdeal y') (d + 2)) {e : ℕ} {X : Type} [TopologicalSpace X] {A : FinHolAtlas e X} {x : X}
    {W : Set X} (hW : IsOpen W) (hx : x ∈ W) {Z : X → (Σ k, ι' k) → ℂ} (hZ : ∀ q, A.HoloOn W fun y => Z y q)
    (hm : ∀ u ∈ W, Z u ∈ mcPts (mCoordIdeal y')) {Y : X → (Σ k, ι k) → ℂ} (hY : ∀ q, A.HoloOn W fun y => Y y q)
    (hY0 : ∀ u ∈ W, ∀ k, ∃ i, Y u ⟨k, i⟩ ≠ 0) (hi : ∀ u ∈ W, IsImg Cv (Z u) (Y u)) (p : Ψ × Fin N) :
    LocRe A x fun u => Real.log ((CR.Re.ref p).h (Z u)) - Real.log ((fsHerm ι (M.dy p)).h (Y u)) := by
  have hz := hm x hx
  have hb := CPts.base_mem M' hz
  have hbv := fun u hu => (GlobalTheory.T.flag_cover_base_point_in_points K ι Φ y Ψ N j M K' ι' Φ' y' M' Cv _ (CPts.base_mem M' (hm u hu))).1
  obtain ⟨F', hF', hg'⟩ := (GlobalTheory.T.flag_model_base_projection_points K' ι' Φ' y' Ψ N j M').2.1 _ hb
  obtain ⟨F, hF, hg⟩ := (GlobalTheory.T.flag_model_base_projection_points K ι Φ y Ψ N j M).2.1 _ (hbv x hx)
  obtain ⟨V, f, hV, hzV, hf, hs⟩ := GlobalTheory.T.flag_cover_frames_at_point K ι Φ y Ψ N j M K' ι' Φ' y' M' Cv _ F' F hz hF' hF hg' hg
  have hO := isOpen_holo_preimage hW hZ hV
  have hxO : x ∈ W ∩ Z ⁻¹' V := ⟨hx, hzV⟩
  have hfZ : ∀ q, A.HoloOn (W ∩ Z ⁻¹' V) fun u => f (Z u) q := fun q =>
    holo_comp_an (r := fun z => f z q) (fun q => holo_mono (hZ q) Set.inter_subset_left)
      fun u hu => analyticAt_pi_iff.1 (hf _ hu.2) q
  have horb : ∀ u ∈ W ∩ Z ⁻¹' V, SameOrbit (f (Z u)) (Y u) := fun u hu => by
    obtain ⟨g1, g2, e1⟩ := hs _ ⟨hu.2, hm u hu.1⟩
    rw [e1]
    exact GlobalTheory.T.flag_cover_arithmetic_second K ι Φ y Ψ N j M K' ι' Φ' y' M' Cv d hy hy' _ (hm u hu.1) _ _
      (img_spec K ι Φ y Ψ N j M K' ι' Φ' y' M' Cv _ F' F (hm u hu.1) hF' hF g1 g2).2 (hi u hu.1)
  choose m hm0 using hY0 x hx
  have hO₂ : IsOpen (W ∩ Y ⁻¹' {w | ∀ k, w ⟨k, m k⟩ ≠ 0}) := isOpen_holo_preimage hW hY (by
    rw [Set.setOf_forall]
    exact isOpen_iInter_of_finite fun k => isOpen_ne_fun (continuous_apply _) continuous_const)
  have hfx : ∀ k, f (Z x) ⟨k, m k⟩ ≠ 0 := fun k => by
    obtain ⟨c, hc, e1⟩ := horb x hxO
    rw [e1]
    exact mul_ne_zero (hc k) (hm0 k)
  have L1 : LocRe A x fun u => ∑ k, (M.dy p k : ℝ) * (Real.log ‖f (Z u) ⟨k, m k⟩‖ - Real.log ‖Y u ⟨k, m k⟩‖) :=
    LocRe.sum _ fun k => ((LocRe.log hO (hfZ _) hxO (hfx k)).sub (LocRe.log hW (hY _) hx (hm0 k))).smul _
  have L2 : LocRe A x fun u => ∑ kb, (M.b p kb : ℝ) * Real.log ‖(basePart M'.blk (Z u) ∘ Cv.v) ⟨kb, F.c kb⟩‖ :=
    LocRe.sum _ fun kb => (LocRe.log hW (hZ _) hx (FibreCount.chart_ne (z := basePart M'.blk (Z x) ∘ Cv.v) (hg.1 kb))).smul _
  have L3 : LocRe A x fun u => ∑ kb, (M'.b p kb : ℝ) * Real.log ‖basePart M'.blk (Z u) ⟨kb, F'.c kb⟩‖ :=
    LocRe.sum _ fun kb => (LocRe.log hW (hZ _) hx (FibreCount.chart_ne (z := basePart M'.blk (Z x)) (hg'.1 kb))).smul _
  have hev : ∀ u : Unit → ℂ, AnalyticAt ℂ (fun u : Unit → ℂ => u ()) u := fun u =>
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Unit => ℂ) ()).analyticAt u
  have L4 : LocRe A x fun u =>
      (M.blk p).elim (Real.log ‖valAt M.x (F.υ p) (basePart M'.blk (Z u) ∘ Cv.v)‖) (fun _ => 0) := by
    cases hp : M.blk p with
    | some k => exact LocRe.zero
    | none =>
      obtain ⟨h1, h2, h3⟩ := hg.2.2 p hp
      exact locRe_val hW hx (Z := fun u => basePart M'.blk (Z u) ∘ Cv.v) (fun q => hZ _) hbv (fun _ : Unit => F.υ p)
        (fun _ => h2) (fun u => u ()) hev (val_ne_zero (hbv x hx) h1 h2 h3)
  have L5 : LocRe A x fun u =>
      (M'.blk p).elim (Real.log ‖valAt M'.x (F'.υ p) (basePart M'.blk (Z u))‖) (fun _ => 0) := by
    cases hp : M'.blk p with
    | some k => exact LocRe.zero
    | none =>
      obtain ⟨h1, h2, h3⟩ := hg'.2.2 p hp
      exact locRe_val hW hx (Z := fun u => basePart M'.blk (Z u)) (fun q => hZ _)
        (fun u hu => CPts.base_mem M' (hm u hu)) (fun _ : Unit => F'.υ p)
        (fun _ => h2) (fun u => u ()) hev (val_ne_zero hb h1 h2 h3)
  have L6 : LocRe A x fun u => Real.log ‖detFac j p.2 (Cv.trans F' F (basePart M'.blk (Z u)) p.1)‖ := by
    have hT := FibreCount.trans_unit Cv hb hF' hF hg' hg p.1
    exact locRe_val hW hx (Z := fun u => basePart M'.blk (Z u)) (fun q => hZ _)
      (fun u hu => CPts.base_mem M' (hm u hu))
      (fun ab : Fin N × Fin N => (((F.T p.1).map Cv.φ)⁻¹ * F'.T p.1) ab.1 ab.2)
      (fun ab => (Cv.agree _ hb F' F hF' hF hg' hg p.1 ab.1 ab.2).1)
      (fun u => detFac j p.2 (Matrix.of fun a b => u (a, b)))
      (fun u => detFac_analytic p.2 _ u fun a b =>
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin N × Fin N => ℂ) (a, b)).analyticAt u)
      (CPts.detFac_ne_zero M.j_le p.2 hT.1 hT.2)
  refine (((((L1.add L2).sub L3).add L4).sub L5).add L6).congr (hO.inter hO₂) ⟨hxO, hx, hm0⟩ fun u hu => ?_
  obtain ⟨g1, g2, e1⟩ := hs _ ⟨hu.1.2, hm u hu.1.1⟩
  rw [met CR (hm u hu.1.1) hF' hF g1 g2 p, ← e1]
  obtain ⟨c, hc, e2⟩ := horb u hu.1
  have h3 : ∀ k, Real.log ‖f (Z u) ⟨k, m k⟩‖ - Real.log ‖Y u ⟨k, m k⟩‖ = Real.log ‖c k‖ := fun k => by
    rw [e2, norm_mul, Real.log_mul (norm_ne_zero_iff.2 (hc k)) (norm_ne_zero_iff.2 (hu.2.2 k))]
    ring
  simp only [h3]
  rw [e2, log_smul _ c hc fun k => ⟨m k, hu.2.2 k⟩, show (fsHerm ι (M.dy p)).a = M.dy p from rfl]
  ring
end PositivityTheory.Xgp.c_sqsys
