-- Prove2me | solution 1 for PositivityTheory.Xgn.QuotientUniformizationCharts.exists_charts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T12:45:40.439172+00:00
-- url     : https://prove2.me/submissions/088d407e-b523-47a6-8b55-b5695d38e988

import Mathlib
import Definitions.hex_52.hex_6b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AbBound
import Definitions.hex_af.hex_28.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_CoordinateIdeals
import Definitions.hex_fc.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsFormNotInCoordIdeal
import Definitions.hex_43.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_JoinModelPointsProject
import Definitions.hex_35.hex_41.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AdjoinCoordsArithVarStatement
import Definitions.hex_16.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsTorusStableSncChartsStatement
import Definitions.hex_8d.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptInteriorGenericStatement
import Definitions.hex_56.hex_27.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsArithVarOfBlockAlgebraicStatement
import Definitions.hex_e2.hex_06.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PCoordConeArithVar
import Definitions.hex_06.hex_5e.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_Assembly
import Definitions.hex_54.hex_c5.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_QuotientUniformizationCharts
import Theorems.hex_eb.hex_19.Thm_PositivityTheory_Xgn_QuotientUniformizationCharts_exists_arith
import Theorems.hex_34.hex_79.Thm_PositivityTheory_Xgn_QuotientUniformizationCharts_evC_aeval
import Theorems.hex_07.hex_43.Thm_PositivityTheory_Xgn_QuotientUniformizationCharts_mem_ptsOver_iff
import Theorems.hex_07.hex_bc.Thm_PositivityTheory_Xgn_QuotientUniformizationCharts_torus_mem
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_3f.hex_35.Thm_GlobalTheory_Cartier_IsRegularFn_mem
import Theorems.hex_b8.hex_bd.Thm_GlobalTheory_CompanionTheory_Ar_Ht_JoinFacts_exists_join_lift
import Theorems.hex_0b.hex_c9.Thm_GlobalTheory_CompanionTheory_Ar_Ht_JoinFacts_joinInl_injective
import Theorems.hex_37.hex_b2.Thm_GlobalTheory_CompanionTheory_Ar_Ht_JoinFacts_rename_mem
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_a3.hex_e2.Thm_GlobalTheory_T_adjoin_coords_arith_var
import Theorems.hex_f2.hex_fd.Thm_GlobalTheory_T_exists_torus_stable_snc_charts
import Theorems.hex_05.hex_ca.Thm_GlobalTheory_T_isArithVar_of_block_algebraic
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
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
import Theorems.hex_22.hex_73.Thm_P2M_GroundTheory_Heights__Heights_CoordinateConeArithVar_horizontal_871a820b28bd
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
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
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.PDiv.digit_zero
attribute [local simp] GlobalTheory.PDiv.muChar_muT
attribute [local simp] GlobalTheory.PDivGroup.muLieGen_dlogT
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.restrictPoints_val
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TensorProduct Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.QuotUnif Metric
noncomputable section
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.QuotientUniformizationCharts
open MvPolynomial GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.Flat.CptIn.Intr GlobalTheory.CompanionTheory.Ar.Flat.UnitChart
variable {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)] {Ω : Type} [Field Ω]
namespace PositivityTheory.Xgn.QuotientUniformizationCharts
theorem _root_.solution (hR : Geo.ResK.ResKStatement) [CharZero Ω] (y : (Σ k, J k) → Ω) (c : ∀ k, J k)
    (hc : ∀ k, y ⟨k, c k⟩ ≠ 0) (β : MRing J) (b : K → ℕ) (hβ : IsMultiHomog β b) (hβ0 : β ∉ mCoordIdeal y) :
    ∃ (n nc : ℕ) (w : Fin nc → (Fin n → ℂ) → (Σ k, J k) → ℂ) (a : Fin nc → ℕ), (∀ i, a i ≤ n) ∧
      (∀ i, AnalyticOnNhd ℂ (w i) (ball 0 1)) ∧ (∀ i, ∀ t ∈ ball (0 : Fin n → ℂ) 1, w i t ∈ mcPts (mCoordIdeal y)) ∧
      (∀ i, ∀ t ∈ ball (0 : Fin n → ℂ) 1, (∀ j : Fin n, (j : ℕ) < a i → t j ≠ 0) → evC (w i t) β ≠ 0) ∧
      ∀ x ∈ mcPts (mCoordIdeal y), ∃ (i : Fin nc) (t : Fin n → ℂ) (b : K → ℂ), ‖t‖ ≤ 1 / 2 ∧ (∀ k, b k ≠ 0) ∧
        x = GroundTheory.Heights₂.Heights.LowerBoundFree.torusSmul b (w i t) := by
  classical
  rcases isEmpty_or_nonempty K with hK | hK
  · haveI : IsEmpty (Σ k, J k) := ⟨fun p => hK.false p.1⟩
    obtain ⟨m, rfl⟩ : ∃ m : ℤ, β = C m := ⟨_, eq_C_of_isEmpty β⟩
    refine ⟨0, 1, fun _ _ => 0, fun _ => 0, fun _ => le_rfl, fun _ => analyticOnNhd_const, fun _ t _ => ?_,
      fun _ t _ _ => ?_, fun x _ => ⟨0, 0, fun _ => 1, by rw [norm_zero]; norm_num, fun _ => one_ne_zero, Subsingleton.elim _ _⟩⟩
    · refine ⟨fun k => (hK.false k).elim, fun f hf => ?_⟩
      obtain ⟨m', rfl⟩ : ∃ m : ℤ, f = C m := ⟨_, eq_C_of_isEmpty f⟩
      have h : m' ∈ (mCoordIdeal y).comap (C : ℤ →+* MRing J) := hf
      rw [GroundTheory.Heights₂.Heights.CoordinateConeArithVar.horizontal y] at h
      obtain rfl : m' = 0 := h
      simp
    · have hm : m ≠ 0 := by
        rintro rfl
        exact hβ0 (by simp)
      simpa [evC] using hm
  obtain ⟨e, he⟩ := exists_arith hK y c hc
  obtain ⟨M, y', I, hy', hfn, hI, -, hsnc, hbd⟩ := GlobalTheory.T.adjoin_coords_arith_var hR K J Ω y e β b he hβ hβ0
  have eL : joinVec y y' ∘ joinInl J (fun _ : Unit => Fin M) = y := rfl
  have hA : IsArithVar (mCoordIdeal (joinVec y y')) (e + 1) := by
    have hblock : ReciprocityTheory.ChartRestriction.G.AI.I1.IsBlockMap (Sum.inl : K → K ⊕ Unit) (joinInl J fun _ : Unit => Fin M) := by
      refine ⟨Sum.inl_injective, GlobalTheory.CompanionTheory.Ar.Ht.JoinFacts.joinInl_injective, fun _ => rfl, ?_⟩
      rintro ⟨_, q⟩ ⟨k, rfl⟩
      exact ⟨⟨k, q⟩, rfl⟩
    have hnz : ∀ k, ∃ q, joinVec y y' ⟨k, q⟩ ≠ 0 := by
      intro k
      cases k with
      | inl k => exact ⟨c k, hc k⟩
      | inr k => exact hy'
    refine GlobalTheory.T.isArithVar_of_block_algebraic _ _ _ _ Sum.inl (joinInl J fun _ : Unit => Fin M) Ω (joinVec y y') _ hblock hnz
      (by rw [eL]; exact he) fun t ht => ?_
    rw [eL]
    exact isAlgebraic_algebraMap (⟨t, hfn ▸ ht⟩ : ReciprocityTheory.ChartRestriction.G.AI.I4.blockFnField y)
  obtain ⟨nc, χ, hχ⟩ := GlobalTheory.T.exists_torus_stable_snc_charts _ _ Ω (joinVec y y') e I hsnc hA fun z hz b' hb' =>
    ⟨torus_mem hA.2.1.2.1 hz.1 b' hb', torus_mem hI hz.2 b' hb'⟩
  refine ⟨e, nc, fun i t p => (χ i).γ t (joinInl J (fun _ : Unit => Fin M) p), fun i => (χ i).a, fun i => (χ i).a_le,
    fun i => ?_, fun i t ht => ?_, fun i t ht hne h0 => ?_, fun x hx => ?_⟩
  · exact AnalyticOnNhd.pi fun p => ((analyticOnNhd_pi_iff.1 (χ i).analytic) _)
  · have hz := (mem_ptsOver_iff _ _).2 ((χ i).mem t ht)
    refine (mem_ptsOver_iff _ _).1 ⟨fun k => hz.1 (Sum.inl k), fun f hf => ?_⟩
    have h1 := hz.2 _ (GlobalTheory.CompanionTheory.Ar.Ht.JoinFacts.rename_mem (κ := Sum.inl) (v := joinInl J fun _ : Unit => Fin M)
      (fun _ => rfl) (joinVec y y') (f := f) hf)
    rw [aeval_rename] at h1
    exact h1
  · have h1 : (χ i).γ t ∈ mcPts I := by
      refine hbd _ ((χ i).mem t ht) ?_
      rw [evC_aeval, aeval_rename]
      rw [evC_aeval] at h0
      exact h0
    obtain ⟨j, hj, hj0⟩ := ((χ i).boundary t ht).1 ⟨(χ i).mem t ht, h1⟩
    exact hne j hj hj0
  · obtain ⟨z, hz, hzx⟩ := GlobalTheory.CompanionTheory.Ar.Ht.JoinFacts.exists_join_lift y y' (fun _ => hy') x ((mem_ptsOver_iff _ _).2 hx)
    obtain ⟨i, t, ht, b', hb', hzb⟩ := hχ z ((mem_ptsOver_iff _ _).1 hz)
    refine ⟨i, t, fun k => b' (Sum.inl k), ht, fun k => hb' _, ?_⟩
    rw [← hzx, hzb]
    rfl
end PositivityTheory.Xgn.QuotientUniformizationCharts
