-- Prove2me | solution 1 for GlobalTheory.LetterBasis.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T08:26:46.938563+00:00
-- url     : https://prove2.me/submissions/c7213647-b06f-4d01-932c-59db62b12fc7

import Mathlib
import Definitions.hex_7a.hex_09.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ModelsAt
import Definitions.hex_64.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_SqrtNegDiscMemCoeffField
import Definitions.hex_35.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsConstantEigenbasisTangentArc
import Definitions.hex_45.hex_19.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_LieImgIffIsLieComb
import Definitions.hex_0e.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsIntegralDiscrMulOfTraceInt
import Definitions.hex_8f.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsPullOfIsSmulPt
import Definitions.hex_f4.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_EqZeroOfPow
import Definitions.hex_7d.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LeftEqOfIsLieCombSingle
import Definitions.hex_f2.hex_19.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_FormallyUnramifiedOfTangentMapInjective
import Definitions.hex_15.hex_51.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_CmLettersIsLieBasisAlongArc
import Theorems.hex_cd.hex_1c.Thm_GlobalTheory_LetterBasis_isPull_smulPt_split
import Theorems.hex_b5.hex_b8.Thm_GlobalTheory_LetterBasis_dlog_eq_zero
import Theorems.hex_c5.hex_e1.Thm_GlobalTheory_LetterBasis_eig_of_isPull
import Theorems.hex_7c.hex_8f.Thm_GlobalTheory_LetterBasis_arcLieBasis_of_indep
import Theorems.hex_59.hex_a5.Thm_GlobalTheory_LetterBasis_letter_eq
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_db.hex_cf.Thm_GlobalTheory_ArcQ_pairE_properties
import Theorems.hex_ab.hex_bc.Thm_GlobalTheory_ConstLie_main
import Theorems.hex_85.hex_1b.Thm_GlobalTheory_ConstTanFormal_main
import Theorems.hex_ec.hex_19.Thm_GlobalTheory_ConstTanRed_main
import Theorems.hex_82.hex_c7.Thm_GlobalTheory_ConstTan_fst_dualMapR
import Theorems.hex_cc.hex_d6.Thm_GlobalTheory_ConstTan_fst_jet
import Theorems.hex_65.hex_c6.Thm_GlobalTheory_ConstTan_snd_dualMapR
import Theorems.hex_a2.hex_36.Thm_GlobalTheory_ConstTan_snd_jet
import Theorems.hex_62.hex_b0.Thm_GlobalTheory_Conv_coe_expandConv
import Theorems.hex_8f.hex_6f.Thm_GlobalTheory_Conv_coe_expandConvLaurent
import Theorems.hex_23.hex_c0.Thm_GlobalTheory_Conv_evLoc_algebraMap
import Theorems.hex_0f.hex_09.Thm_GlobalTheory_Conv_expandConv_u
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_52.hex_bf.Thm_GlobalTheory_ExtDiv_main
import Theorems.hex_a7.hex_09.Thm_GlobalTheory_FormalPoint_HasCoords_comp
import Theorems.hex_cf.hex_b9.Thm_GlobalTheory_FormalValue_HasCoords_comp
import Theorems.hex_b2.hex_b2.Thm_GlobalTheory_Forms_coe_levelEquiv
import Theorems.hex_aa.hex_01.Thm_GlobalTheory_FunDescent_hom_ext
import Theorems.hex_79.hex_12.Thm_GlobalTheory_GrpTangent_epsScale_one
import Theorems.hex_20.hex_27.Thm_GlobalTheory_GrpTangent_pow_eq_epsScale_comp
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_43.hex_2e.Thm_GlobalTheory_IntegerShiftSingle_main
import Theorems.hex_0a.hex_bc.Thm_GlobalTheory_IrreducibleGeneralizations_main
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_d4.hex_fc.Thm_GlobalTheory_IsAlgebraicIn_comp
import Theorems.hex_e0.hex_3d.Thm_GlobalTheory_IsRigFrame_comp
import Theorems.hex_55.hex_40.Thm_GlobalTheory_LamF_Ind_lamInd
import Theorems.hex_f7.hex_23.Thm_GlobalTheory_LamF_LetterEigen_letter_eigen
import Theorems.hex_9d.hex_e1.Thm_GlobalTheory_LieEigen_isTangent_prodPts
import Theorems.hex_79.hex_9d.Thm_GlobalTheory_LieEigen_prodPts_injective
import Theorems.hex_48.hex_2a.Thm_GlobalTheory_LieEigen_prodPts_prodPts
import Theorems.hex_0a.hex_09.Thm_GlobalTheory_NilpotentLift_main
import Theorems.hex_b3.hex_13.Thm_GlobalTheory_PrincipalDatum_act_tmul
import Theorems.hex_a9.hex_69.Thm_GlobalTheory_SecSpread_main
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_d1.hex_e7.Thm_GlobalTheory_ThickDiv_main
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_TorusExt_qkMk_g
import Theorems.hex_c7.hex_2c.Thm_GlobalTheory_TorusExt_qkMk_y
import Theorems.hex_17.hex_05.Thm_GlobalTheory_TorusType_main
import Theorems.hex_8f.hex_63.Thm_GlobalTheory_coe_modNEquivTorsion_mk
import Theorems.hex_f3.hex_80.Thm_GlobalTheory_coe_symplecticGroupMap
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_64.hex_b9.Thm_P2M_GlobalTheory_GtAn__y_apply_0bf7c0e9446a
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.ConstTan.fst_dualMapR
attribute [local simp] GlobalTheory.ConstTan.fst_jet
attribute [local simp] GlobalTheory.ConstTan.snd_dualMapR
attribute [local simp] GlobalTheory.ConstTan.snd_jet
attribute [local simp] GlobalTheory.Conv.coe_expandConv
attribute [local simp] GlobalTheory.Conv.coe_expandConvLaurent
attribute [local simp] GlobalTheory.Conv.evLoc_algebraMap
attribute [local simp] GlobalTheory.Conv.expandConv_u
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.Forms.coe_levelEquiv
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.PrincipalDatum.act_tmul
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.TorusExt.qkMk_g
attribute [local simp] GlobalTheory.TorusExt.qkMk_y
attribute [local simp] GlobalTheory.coe_modNEquivTorsion_mk
attribute [local simp] GlobalTheory.coe_symplecticGroupMap
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
attribute [local simp] GlobalTheory.restrictPoints_val
attribute [local simp] P2M_GlobalTheory_GtAn__y_apply_0bf7c0e9446a



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LetterBasis
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.FreeQuotientRank
open Formalism.L2.Pj Formalism.L2.PjFree Formalism.L2.Pj.QAt Formalism.L2.LamCM GlobalTheory GlobalTheory.ArcQ GlobalTheory.LamF GlobalTheory.ArcCM
open scoped LaurentSeries
open GlobalTheory.LieEigen
open ReciprocityTheory.ChartRestriction.G.Chart (prodPts)
namespace GlobalTheory.LetterBasis
theorem _root_.solution : Known → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (K₁ : Type) [Field K₁] [NumberField K₁] [Algebra c.F K₁] (a : ArcIn Dw l (RingHom.id c.F) K₁ (algebraMap c.F K₁)) (e : ∀ τ : E →+* ℂ, Fin (Dw.mult τ) → Out.GtPt a.D₀ (epsR K₁)) (th : a.D₀.P.L.Sec) (jj : ℤ) (n' : ℕ) (La c₁ : ℝ) (s : CMIn a e th jj n' La c₁) (O : Type) [CommRing O] (β : O →+* c.F) (Y : Model Xo c β) (χ : Sp (PowerSeries K₁) ⟶ Y.X) (W : Wit Y (a.restrict β) χ), ArcLieBasis W e := by
  intro hK E _ _ _ H Dw l Xo c K₁ _ _ _ a e th jj n' La c₁ s O _ β Y χ W
  letI := H.starRing
  have hG := hK.laws.globalFns
  obtain ⟨pl, pa, pt, -, -⟩ := pairE_properties E a.D₀.X s.ξ
  have hn : (n' : K₁) ≠ 0 := Nat.cast_ne_zero.2 s.n_pos.ne'
  refine arcLieBasis_of_indep W hG e s.tan (fun τ k v hv x => ?_) fun τ => ?_
  · cases hk : s.kind τ k with
    | none =>
      refine TorusType.main hG E H Dw l Xo c O β Y K₁ _ (a.restrict β) χ W
        (AddMonoidHom.mk' (fun y => labK c K₁ τ (cc (pairE s.ξ y))) fun y y' => ?_)
        ((algebraMap c.F K₁).comp (embK c τ)) (e τ k) v (fun x y => ?_) (s.tan τ k) (s.xi τ k hk).1 (s.xi τ k hk).2 hv x
      · refine (congrArg (fun q => labK c K₁ τ (cc q)) (pa y y')).trans ?_
        rw [cc, map_add, map_add]; rfl
      · refine (congrArg (fun q => labK c K₁ τ (cc q)) (pl (H.bar x) y)).trans ?_
        rw [H.bar_eq, cc, map_mul, map_mul, IsCMField.complexConj_apply_apply]; rfl
    | some m =>
      obtain ⟨w, hw, hp⟩ := s.eta τ k m hk
      have hm := ((s.full τ).2.2 m).1 ⟨k, hk⟩
      obtain ⟨w', h₁, h₂⟩ := LetterEigen.letter_eigen E H l c _ _ _ _ La s.good s.L s.L_good (s.L.e.symm m).1
        (s.L.e.symm m).2 w (by rw [Sigma.eta, Equiv.apply_symm_apply]; exact hw) x
      rw [hm] at h₁
      refine eig_of_isPull W hG hv x _ (isPull_smulPt_split hG a.oa s.split x _ _ ?_ hp)
      obtain ⟨u, hu, rfl⟩ := h₁
      refine Over.OverMorphism.ext (s.good.2.2.2.1.1.1.hom_ext ?_ ((Over.w _).trans (Over.w _).symm))
      refine Eq.trans ?_ (h₂.trans (congrArg (· ≫ s.φB) ?_))
      · exact (Category.assoc _ _ _).trans (congrArg (w.left ≫ ·) (s.act x))
      · rw [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, _root_.mul_one]
        exact hu 0
  · obtain ⟨hinj, ⟨k₀, hk₀⟩, -⟩ := s.full τ
    refine ⟨k₀, fun hz => s.ξ_ne (LinearMap.ext fun y => ?_), fun cf h k hk => ?_⟩
    · have h₀ := dlog_eq_zero (s.tan τ k₀) hz (s.xi τ k₀ hk₀).2 y
      rw [map_eq_zero, cc, map_eq_zero] at h₀
      have := pt y
      rw [h₀, map_zero] at this
      exact_mod_cast this.symm
    · have p0 : prodPts 0 s.v = 1 := by
        simpa [prodPts] using (prodPts_prodPts s.basis.1 (m := 0) Fin.elim0 Fin.elim0).symm
      let U : Matrix (Fin a.D₀.P.g) (Fin a.D₀.P.g) K₁ := s.L.U
      have hb : ∀ k, (e τ k).b = prodPts ((s.kind τ k).elim 0 U) s.v := fun k => by
        cases hk : s.kind τ k with
        | none => exact (s.xi τ k hk).1.trans p0.symm
        | some m =>
          obtain ⟨w, hw, hp⟩ := s.eta τ k m hk
          have e₁ : w = prodPts (U m) s.v := letter_eq s.good s.L_good hw
          have e₂ : (e τ k).b = GrpTangent.epsScale (n' : K₁)⁻¹ ≫ (s.sB _ w).b := Over.OverMorphism.ext hp.1
          rw [e₂, s.split.1, GrpTangent.pow_eq_epsScale_comp (e₁ ▸ isTangent_prodPts s.basis.1 _),
            GrpTangent.epsScale_mul_assoc, inv_mul_cancel₀ hn, GrpTangent.epsScale_one, Category.id_comp]
          exact e₁
      rw [funext hb, prodPts_prodPts s.basis.1, ← p0] at h
      have h₁ : ∑ k, cf k • (s.kind τ k).elim 0 U = 0 := prodPts_injective s.basis h
      have hU : LinearIndependent K₁ U.row := Matrix.linearIndependent_rows_of_det_ne_zero
        (Ind.lamInd E H l c (fun _ => rfl) _ _ _ _ La s.good s.L s.L_good)
      have ne : ∀ k : {k // k ≠ k₀}, ∃ m, s.kind τ k = some m := fun k =>
        Option.ne_none_iff_exists'.1 fun h => k.2 (hinj (h.trans hk₀.symm))
      choose m hm using ne
      have hi := hU.comp m fun k k' h => Subtype.ext (hinj ((hm k).trans (h ▸ (hm k').symm)))
      refine Fintype.linearIndependent_iff.1 hi (fun k => cf k) ?_ ⟨k, hk⟩
      have z : cf k₀ • (s.kind τ k₀).elim 0 U = 0 := by rw [hk₀]; exact smul_zero _
      rw [Fintype.sum_eq_add_sum_subtype_ne _ k₀, z, zero_add] at h₁
      refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_) h₁
      rw [hm]; rfl
end GlobalTheory.LetterBasis
