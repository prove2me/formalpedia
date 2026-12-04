-- Prove2me | solution 1 for PositivityTheory.Xgp.c_sqsys.norm_pt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T11:14:05.93898+00:00
-- url     : https://prove2.me/submissions/9729f677-c68a-41bc-bd48-33a891f5113a

import Mathlib
import Definitions.hex_c2.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MinorIJEqSubmatrix
import Definitions.hex_49.hex_95.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_BlockFnFieldCompLe
import Definitions.hex_0d.hex_90.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_IsOpenHoloPreimage
import Definitions.hex_d4.hex_51.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_LognormOrbit
import Theorems.hex_91.hex_bf.Thm_PositivityTheory_Xgp_c_sqsys_mfac_mul
import Theorems.hex_27.hex_c4.Thm_PositivityTheory_Xgp_c_sqsys_mfac_ne
import Theorems.hex_ff.hex_62.Thm_PositivityTheory_Xgp_c_sqsys_sum_detFac
import Theorems.hex_6f.hex_ff.Thm_PositivityTheory_Xgp_c_sqsys_sum_xi_prod
import Theorems.hex_90.hex_2e.Thm_PositivityTheory_Xgp_c_sqsys_log_fac
import Theorems.hex_bc.hex_24.Thm_PositivityTheory_Xgp_c_sqsys_lognorm_orbit
import Theorems.hex_e6.hex_16.Thm_PositivityTheory_Xgp_c_sqsys_flag_of_exact
import Theorems.hex_8e.hex_40.Thm_PositivityTheory_Xgp_c_sqsys_log_A
import Theorems.hex_73.hex_64.Thm_GlobalTheory_CompanionTheory_Ar_PB_CPts_base_mem
import Theorems.hex_e7.hex_12.Thm_GlobalTheory_CompanionTheory_Ar_PB_CovMap_LocImg_An_LocAn_det
import Theorems.hex_9e.hex_ee.Thm_GlobalTheory_CompanionTheory_Ar_PB_CovMap_LocImg_base_orbit
import Theorems.hex_fd.hex_f4.Thm_GlobalTheory_CompanionTheory_Ar_PB_CovMap_LocImg_ideal_orbit
import Theorems.hex_36.hex_00.Thm_GlobalTheory_CompanionTheory_Ar_PB_CovMap_LocImg_valAt_orbit
import Theorems.hex_16.hex_e7.Thm_GlobalTheory_CompanionTheory_Ar_PB_FibreCount_trans_unit
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_9c.hex_4b.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_Pts_basePart_snd
import Theorems.hex_8d.hex_b2.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_Pts_snd_mem
import Theorems.hex_d6.hex_6b.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_orbit_trans
import Theorems.hex_ed.hex_49.Thm_GlobalTheory_T_flag_cover_base_point_in_points
import Theorems.hex_20.hex_19.Thm_GlobalTheory_T_flag_model_base_projection_points
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_e5.hex_19.Thm_GroundTheory_Automorphic_HermitianForm_Isometric_trans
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
import Theorems.hex_5d.hex_7d.Thm_P2M_GroundTheory_Heights__Heights_CoordinateConeArithVar_isMultiHomogIdeal_e52032a6c383
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_53.hex_da.Thm_P2M_PositivityTheory_Xgp_c_sqsys_join_v__23f866c4c99f
import Theorems.hex_4d.hex_60.Thm_PositivityTheory_Xgp_c_sqsys_Sw_data
import Theorems.hex_90.hex_66.Thm_PositivityTheory_Xgp_c_sqsys_Sw_snd_mem
import Theorems.hex_e1.hex_9c.Thm_PositivityTheory_Xgp_c_sqsys_exists_exact
import Theorems.hex_0c.hex_a5.Thm_PositivityTheory_Xgp_c_sqsys_fst_mem
import Theorems.hex_ab.hex_fe.Thm_PositivityTheory_Xgp_c_sqsys_fst_orbit
import Theorems.hex_c3.hex_22.Thm_PositivityTheory_Xgp_c_sqsys_join_orbit
import Theorems.hex_b6.hex_83.Thm_PositivityTheory_Xgp_c_sqsys_minor_transv
import Theorems.hex_8e.hex_d2.Thm_PositivityTheory_Xgp_c_sqsys_snd_orbit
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
open GlobalTheory.CompanionTheory.Ar.PB.WSq GlobalTheory.CompanionTheory.Ar.PB.CovMap GlobalTheory.CompanionTheory.Ar.PB.CovGraph GlobalTheory.CompanionTheory.Ar.PB.CovMap.LocImg PositivityTheory.Xgp.c_algsq
noncomputable section
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.c_sqsys
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Φ : Type} [Field Φ] {y : (Σ k, ι k) → Φ}
  {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N j : ℕ}
variable {K' : Type} [Fintype K'] {ι' : K' → Type} [∀ k, Fintype (ι' k)] {Φ' : Type} [Field Φ'] {y' : (Σ k, ι' k) → Φ'}
variable {M : FlagModel y Ψ N j} {M' : FlagModel y' Ψ N j} {n d : ℕ} {BM : BaseMetric M n} {FA : FlagAn BM d}
  {Cv : FlagCover M' M} {τ : Ψ} {a b : Fin N} {k₀' : K'} {ca cb : Fin N}
namespace PositivityTheory.Xgp.c_sqsys
theorem _root_.solution (CR : CovReal FA Cv) (S' : Sw M' τ a b k₀' ca cb) (hy' : IsArithVar (mCoordIdeal y') (d + 2))
    {g h : MRing fun o : Option K' => ι' (o.getD k₀')} {dg dh : Option K' → ℕ} (hg : IsMultiHomog g dg)
    (hh : IsMultiHomog h dh) (hxi : ∑ p, xiCoef τ a p * (CR.Re.ref p).a k₀' = -2)
    (hdeg : ∀ o : Option K', (dg o : ℤ) - dh o =
      o.elim 1 fun k => -(∑ p, xiCoef τ a p * (CR.Re.ref p).a k) - if k₀' = k then 1 else 0)
    (LC : ∀ z ∈ mcPts (mCoordIdeal (M'.wCo (τ, a) k₀' ca cb RatFunc.X)), ∀ F, M'.IsFrame F →
      M'.GoodAt F (mCoordIdeal (basePart M'.blk (fstPt k₀' z))) → ∀ (hm : Matrix (Fin N) (Fin N) ℂ) (t : ℂ),
      IsBlockDiag j hm → hm.det ≠ 0 → (∀ i, M'.ExactAt F (τ, i) (fstPt k₀' z) hm) →
      M'.ExactAt F (τ, a) (sndPt k₀' z) (hm * (1 + Matrix.single cb ca t)) →
      eval z (map (Int.castRingHom ℂ) g) = t * (∏ i : Fin N, (if IsProperStep N j i then 1 else
        valAt M'.x (F.υ (τ, i)) (basePart M'.blk (fstPt k₀' z)) * mfac j a i hm) ^ xiCoef τ a (τ, i)) *
        eval z (map (Int.castRingHom ℂ) h))
    {z : (Σ o : Option K', ι' (o.getD k₀')) → ℂ} (hz : z ∈ mcPts (mCoordIdeal (M'.wCo (τ, a) k₀' ca cb RatFunc.X)))
    (g0 : eval z (map (Int.castRingHom ℂ) g) ≠ 0) (h0 : eval z (map (Int.castRingHom ℂ) h) ≠ 0)
    {w₀ w₁ : (Σ k, ι k) → ℂ} (hw₀ : w₀ ∈ mcPts (mCoordIdeal y)) (hw₁ : w₁ ∈ mcPts (mCoordIdeal y))
    (i₀ : IsImg Cv (fstPt k₀' z) w₀) (i₁ : IsImg Cv (sndPt k₀' z) w₁) :
    ∃ (z₀ z₁ : (Σ k, ι k) → ℂ) (F : FrameData ι Ψ N M.Ω M.blk) (hm : Matrix (Fin N) (Fin N) ℂ) (t : ℂ),
      M.IsFrame F ∧ M.GoodAt F (mCoordIdeal (basePart M.blk z₀)) ∧ SameOrbit z₀ w₀ ∧ SameOrbit z₁ w₁ ∧
      IsBlockDiag j hm ∧ hm.det ≠ 0 ∧ t ≠ 0 ∧ (∀ i, M.ExactAt F (τ, i) z₀ hm) ∧
      (∀ i, M.ExactAt F (τ, i) z₁ (hm * (1 + Matrix.single cb ca t))) ∧
      lognorm τ a k₀' g h CR.Re.ref z = normRhs M τ a F z₀ z₁ hm t := by
  have hz₀ := fst_mem hz
  have hz₁ := S'.snd_mem hy' hz
  obtain ⟨F', hF', hg'⟩ := (GlobalTheory.T.flag_model_base_projection_points K' ι' Φ' y' Ψ N j M').2.1 _ (CPts.base_mem M' hz₀)
  obtain ⟨z', oz', H, t, fl₀, fl₁⟩ := S'.data hz₀ hz₁ hF' hg'
  obtain ⟨u₀, ou₀, bu₀, ex₀⟩ := exists_exact M' fl₀
  obtain ⟨u₁, ou₁, bu₁, ex₁⟩ := exists_exact M' fl₁
  have bu : basePart M'.blk u₁ = basePart M'.blk u₀ := by rw [bu₀, bu₁, Pts.basePart_snd M' S'.hk]
  have e₁ : sndPt k₀' (joinPt k₀' u₀ u₁) = u₁ := by
    refine join_v₁ fun k hk m => ?_
    by_cases hkb : ∀ p, M'.blk p ≠ some k
    · exact (congrFun bu ⟨⟨k, hkb⟩, m⟩).symm
    · obtain ⟨⟨τ', i⟩, hp⟩ : ∃ p, M'.blk p = some k := by simpa using hkb
      rw [(ex₀ _).2 k hp m, (ex₁ _).2 k hp m, bu]
      by_cases e' : τ' = τ
      · subst e'
        have hi : i ≠ a := fun e => hk (by rw [e, S'.hk] at hp; exact (Option.some.inj hp).symm)
        simp only [Function.update_self, minor_transv M'.j_le S'.hb S'.hab S'.hca S'.hcb hi]
      · simp only [Function.update_of_ne e']
  have e₀ : fstPt k₀' (joinPt k₀' u₀ u₁) = u₀ := rfl
  have oj : SameOrbit (joinPt k₀' u₀ u₁) z := orbit_trans (join_orbit ou₀ ou₁) oz'
  obtain ⟨g1, h1, hl⟩ := lognorm_orbit hg hh hxi hdeg oj hz₀.1 hz₁.1 g0 h0
  have hj := mem_mcPts_of_sameOrbit (CoordinateConeArithVar.isMultiHomogIdeal _) oj hz
  have o₀ : SameOrbit u₀ (fstPt k₀' z) := e₀ ▸ fst_orbit oj
  have o₁ : SameOrbit u₁ (sndPt k₀' z) := e₁ ▸ snd_orbit oj
  have m₀ := mem_mcPts_of_sameOrbit hy'.2.1.2.1 o₀ hz₀
  have m₁ := mem_mcPts_of_sameOrbit hy'.2.1.2.1 o₁ hz₁
  have hb := CPts.base_mem M' m₀
  have hG' : M'.GoodAt F' (mCoordIdeal (basePart M'.blk u₀)) := by rw [ideal_orbit (base_orbit o₀)]; exact hg'
  have hlc := LC _ hj F' hF' hG' (H τ) t (fl₀.2.1 τ).1 (fl₀.2.1 τ).2 (fun i => ex₀ (τ, i))
    (by rw [e₁]; simpa only [Function.update_self] using ex₁ (τ, a))
  rw [e₀] at hlc
  have ht : t ≠ 0 := fun e => g1 (by rw [hlc, e, zero_mul, zero_mul])
  have hbv := (GlobalTheory.T.flag_cover_base_point_in_points K ι Φ y Ψ N j M K' ι' Φ' y' M' Cv _ hb).1
  obtain ⟨F, hF, hG⟩ := (GlobalTheory.T.flag_model_base_projection_points K ι Φ y Ψ N j M).2.1 _ hbv
  obtain ⟨x₀, ox₀, bx₀, fx₀⟩ := i₀ u₀ o₀ F' F hF' hF hG' hG H (flag_of_exact M' (τ, a) fl₀.2.1 ex₀)
  obtain ⟨x₁, ox₁, bx₁, fx₁⟩ := i₁ u₁ o₁ F' F hF' hF (by rw [bu]; exact hG') (by rw [bu]; exact hG) _
    (flag_of_exact M' (τ, a) fl₁.2.1 ex₁)
  obtain ⟨z₀, oz₀, bz₀, ez₀⟩ := exists_exact M fx₀
  obtain ⟨z₁, oz₁, bz₁, ez₁⟩ := exists_exact M fx₁
  rw [← bz₀] at bx₀
  rw [← bz₁] at bx₁
  have hI := CoordinateConeArithVar.isMultiHomogIdeal y
  have M₀ := fun p => CR.metric _ m₀ _ (mem_mcPts_of_sameOrbit hI (orbit_trans oz₀ ox₀) hw₀) F' F hF' hF hG' hG bx₀ p _
    (fl₀.2.1 p.1).1 (fl₀.2.1 p.1).2 (ex₀ p) (ez₀ p)
  have M₁ := fun p => CR.metric _ m₁ _ (mem_mcPts_of_sameOrbit hI (orbit_trans oz₁ ox₁) hw₁) F' F hF' hF
    (by rw [bu]; exact hG') (by rw [bu]; exact hG) bx₁ p _ (fl₁.2.1 p.1).1 (fl₁.2.1 p.1).2 (ex₁ p) (ez₁ p)
  rw [bu] at bx₁ ez₁
  have hT := FibreCount.trans_unit Cv hb hF' hF hG' hG τ
  have hGz : M.GoodAt F (mCoordIdeal (basePart M.blk z₀)) := by rw [ideal_orbit bx₀]; exact hG
  have hbz := mem_mcPts_of_sameOrbit (CoordinateConeArithVar.isMultiHomogIdeal _) bx₀ hbv
  refine ⟨z₀, z₁, F, Cv.trans F' F (basePart M'.blk u₀) τ * H τ, t, hF, hGz, orbit_trans oz₀ ox₀, orbit_trans oz₁ ox₁,
    (fx₀.2.1 τ).1, (fx₀.2.1 τ).2, ht, fun i => ez₀ (τ, i),
    fun i => by simpa only [Function.update_self, Matrix.mul_assoc] using ez₁ (τ, i), ?_⟩
  have A' := fun i => log_A M' hb hG' τ a i (fl₀.2.1 τ).1 (fl₀.2.1 τ).2
  have A := fun i => log_A M hbz hGz τ a i (fx₀.2.1 τ).1 (fx₀.2.1 τ).2
  have hU' : ∀ p, M'.upsLog F' p u₁ = M'.upsLog F' p u₀ := fun p => by simp only [FlagModel.upsLog, bu]
  have hU : ∀ p, M.upsLog F p z₁ = M.upsLog F p z₀ := fun p => by
    simp only [FlagModel.upsLog, valAt_orbit bx₀ hbv, valAt_orbit bx₁ hbv]
  have hs := sum_detFac M.j_le S'.hb S'.hab hT.1 hT.2
  have hx : ∀ i, xiCoef () a ((), i) = xiCoef τ a (τ, i) := fun i => by simp [xiCoef]
  simp only [hx] at hs
  rw [← hl, lognorm, hlc, e₀, e₁, norm_mul, Real.log_mul (norm_ne_zero_iff.2 (left_ne_zero_of_mul (hlc ▸ g1)))
    (norm_ne_zero_iff.2 h1), log_fac τ a ht fun i => (A' i).1]
  show _ = Real.log ‖t * ∏ i : Fin N, (if IsProperStep N j i then 1 else valAt M.x (F.υ (τ, i)) (basePart M.blk z₀) *
      mfac j a i (Cv.trans F' F (basePart M'.blk u₀) τ * H τ)) ^ xiCoef τ a (τ, i)‖ + _
  rw [log_fac τ a ht fun i => (A i).1, sum_xi_prod, sum_xi_prod]
  simp only [fun i => (A' i).2, fun i => (A i).2]
  have fin : ∀ i, (xiCoef τ a (τ, i) : ℝ) * (M'.upsLog F' (τ, i) u₀ + if IsProperStep N j i then 0 else
        Real.log ‖mfac j a i (H τ)‖) + (1 / 2) * ((xiCoef τ a (τ, i) : ℝ) *
        (Real.log ((CR.Re.ref (τ, i)).h u₀) + Real.log ((CR.Re.ref (τ, i)).h u₁))) =
      (xiCoef τ a (τ, i) : ℝ) * (M.upsLog F (τ, i) z₀ + if IsProperStep N j i then 0 else
        Real.log ‖mfac j a i (Cv.trans F' F (basePart M'.blk u₀) τ * H τ)‖) + (1 / 2) * ((xiCoef τ a (τ, i) : ℝ) *
        (Real.log ((fsHerm ι (M.dy (τ, i))).h z₀) + Real.log ((fsHerm ι (M.dy (τ, i))).h z₁))) +
      (xiCoef τ a (τ, i) : ℝ) * (Real.log ‖detFac j i (Cv.trans F' F (basePart M'.blk u₀) τ)‖ -
        if IsProperStep N j i then 0 else Real.log ‖mfac j a i (Cv.trans F' F (basePart M'.blk u₀) τ)‖) := fun i => by
    have r₀ := M₀ (τ, i)
    have r₁ := M₁ (τ, i)
    rw [hU, hU', bu] at r₁
    rw [mfac_mul a i _ (fl₀.2.1 τ).1, norm_mul, Real.log_mul (norm_ne_zero_iff.2 (mfac_ne a i hT.1 hT.2))
      (norm_ne_zero_iff.2 (mfac_ne a i (fl₀.2.1 τ).1 (fl₀.2.1 τ).2))]
    split_ifs
    · linear_combination (1 / 2 * (xiCoef τ a (τ, i) : ℝ)) * (r₀ + r₁)
    · linear_combination (1 / 2 * (xiCoef τ a (τ, i) : ℝ)) * (r₀ + r₁)
  have tot := Finset.sum_congr (rfl : (Finset.univ : Finset (Fin N)) = _) fun i _ => fin i
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hs] at tot
  linarith
end PositivityTheory.Xgp.c_sqsys
