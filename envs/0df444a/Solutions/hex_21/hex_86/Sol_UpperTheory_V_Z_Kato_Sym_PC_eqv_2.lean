-- Prove2me | solution 2 for UpperTheory.V.Z.Kato.Sym.PC.eqv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:49:36.567581+00:00
-- url     : https://prove2.me/submissions/07f9349a-6239-471f-a329-cb039975ebd5

import Definitions.hex_ff.hex_df.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_SymmetricPowerSymbols_SymExOf
import Definitions.hex_ae.hex_18.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_SymmetricPowerSymbols_CycSpec
import Definitions.hex_c7.hex_7c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_SymmetricPowerSymbols_ExistsAlgebraicClosureLift
import Definitions.hex_03.hex_f9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_SymmetricPowerSymbols_MvEx
import Definitions.hex_6d.hex_ae.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_SymmetricPowerSymbols_MvComp
import Definitions.hex_4b.hex_ca.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_SymmetricPowerSymbols_MvNear
import Definitions.hex_60.hex_44.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_SymmetricPowerSymbols_Recip
import Definitions.hex_52.hex_21.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_SymmetricPowerSymbols_SiegelAdmissibleToRat
import Definitions.hex_aa.hex_60.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_SymmetricPowerSymbols_CycSpecAlt
import Definitions.hex_00.hex_cf.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_SymmetricPowerSymbols_ExponentialInjectivity_ImportsAlt
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_ef.hex_d3.Thm_GlobalTheory_AbLaw_ExtProd_secMulHom_tmul
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_a3.hex_71.Thm_GlobalTheory_FiniteFlatKilled_postcomp_apply
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_ba.hex_83.Thm_GlobalTheory_HopfQuot_ev_tmul
import Theorems.hex_15.hex_fc.Thm_GlobalTheory_KZ_Betti_mem_potSub
import Theorems.hex_32.hex_3e.Thm_GlobalTheory_KZ_Betti_mem_trivSub
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_74.hex_24.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineX
import Theorems.hex_0a.hex_35.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineY
import Theorems.hex_98.hex_04.Thm_GlobalTheory_WeierstrassCurve_affineMap_algebraMap
import Theorems.hex_dc.hex_75.Thm_GlobalTheory_WeierstrassCurve_affinePointEquiv_apply
import Theorems.hex_e2.hex_74.Thm_GlobalTheory_WeierstrassCurve_affinePointEquiv_symm_zeroOver
import Theorems.hex_4f.hex_1f.Thm_GlobalTheory_WeierstrassCurve_ofAffinePoint_some
import Theorems.hex_cf.hex_a0.Thm_GlobalTheory_WeierstrassCurve_ofAffinePoint_toAffineLift
import Theorems.hex_68.hex_1c.Thm_GlobalTheory_WeierstrassCurve_ofAffinePoint_zero
import Theorems.hex_24.hex_29.Thm_GlobalTheory_WeierstrassCurve_originMap_algebraMap
import Theorems.hex_91.hex_17.Thm_GlobalTheory_WeierstrassCurve_originMap_originW
import Theorems.hex_f1.hex_d7.Thm_GlobalTheory_WeierstrassCurve_originMap_originZ
import Theorems.hex_75.hex_29.Thm_GlobalTheory_WeierstrassCurve_projectivePointEquiv_apply
import Theorems.hex_cc.hex_23.Thm_GlobalTheory_WeierstrassCurve_projectivePointEquiv_symm_zeroOver
import Theorems.hex_e8.hex_aa.Thm_GlobalTheory_WeilDeligne_WD_lpChar_mk
import Theorems.hex_39.hex_25.Thm_GlobalTheory_WeilDeligne_WD_lpDim_lpSp
import Theorems.hex_4c.hex_20.Thm_GlobalTheory_WeilDeligne_WD_lpDim_mk
import Theorems.hex_3c.hex_d9.Thm_GlobalTheory_WeilDeligne_WD_lpDual_mk
import Theorems.hex_e5.hex_23.Thm_GlobalTheory_WeilDeligne_WD_lpSum_mk
import Theorems.hex_4e.hex_e9.Thm_GlobalTheory_WeilDeligne_WD_unr_mk
import Theorems.hex_d3.hex_52.Thm_GlobalTheory_WeilDeligne_coe_qPow
import Theorems.hex_35.hex_23.Thm_GlobalTheory_WeilDeligne_deg_ineIncl
import Theorems.hex_d8.hex_27.Thm_GlobalTheory_WeilDeligne_qPow_zero
import Theorems.hex_c7.hex_c3.Thm_GlobalTheory_WeilDeligne_unrChar_apply
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_f3.hex_80.Thm_GlobalTheory_coe_symplecticGroupMap
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one
import Theorems.hex_4a.hex_3d.Thm_ReciprocityTheory_PGsh_IsPtDer_map_one
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3
import Theorems.hex_fc.hex_3a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_succ_alt
import Theorems.hex_84.hex_ad.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_zero_alt
import Theorems.hex_21.hex_1a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_succ_alt
import Theorems.hex_9a.hex_bf.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_zero_alt
import Theorems.hex_06.hex_18.Thm_ReciprocityTheory_PGsh_a1
import Theorems.hex_9c.hex_95.Thm_UpperTheory_V_Z_Kato_Sym_admB
import Theorems.hex_53.hex_fd.Thm_UpperTheory_V_Z_Kato_Sym_lgB
import Theorems.hex_28.hex_35.Thm_UpperTheory_V_Z_Kato_Sym_mvComp
import Theorems.hex_99.hex_d1.Thm_UpperTheory_V_Z_Kato_Sym_mvEx
import Theorems.hex_6e.hex_21.Thm_UpperTheory_V_Z_Kato_Sym_mvNear
import Theorems.hex_e1.hex_1b.Thm_UpperTheory_V_Z_Kato_Sym_recip
import Theorems.hex_43.hex_73.Thm_UpperTheory_V_Z_Kato_Sym_rowB
import Theorems.hex_57.hex_b9.Thm_UpperTheory_V_Z_Kato_Sym_sgB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AbLaw.CechOne.kerEquiv_val
attribute [local simp] GlobalTheory.AbLaw.ExtProd.secMulHom_tmul
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.FiniteFlatKilled.postcomp_apply
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.HopfQuot.ev_tmul
attribute [local simp] GlobalTheory.KZ.Betti.mem_potSub
attribute [local simp] GlobalTheory.KZ.Betti.mem_trivSub
attribute [local simp] GlobalTheory.KuennethOne.appLE_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_appLE
attribute [local simp] GlobalTheory.KuennethOne.rs_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_self
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.PDiv.digit_zero
attribute [local simp] GlobalTheory.PDiv.muChar_muT
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.UU.mem_kSubgroup
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineX
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineY
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.affinePointEquiv_apply
attribute [local simp] GlobalTheory.WeierstrassCurve.affinePointEquiv_symm_zeroOver
attribute [local simp] GlobalTheory.WeierstrassCurve.ofAffinePoint_some
attribute [local simp] GlobalTheory.WeierstrassCurve.ofAffinePoint_toAffineLift
attribute [local simp] GlobalTheory.WeierstrassCurve.ofAffinePoint_zero
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originW
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originZ
attribute [local simp] GlobalTheory.WeierstrassCurve.projectivePointEquiv_apply
attribute [local simp] GlobalTheory.WeierstrassCurve.projectivePointEquiv_symm_zeroOver
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpChar_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDim_lpSp
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDim_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDual_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpSum_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.unr_mk
attribute [local simp] GlobalTheory.WeilDeligne.coe_qPow
attribute [local simp] GlobalTheory.WeilDeligne.deg_ineIncl
attribute [local simp] GlobalTheory.WeilDeligne.qPow_zero
attribute [local simp] GlobalTheory.WeilDeligne.unrChar_apply
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.coe_symplecticGroupMap
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.restrictPoints_val
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_zero_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_zero_alt



set_option autoImplicit false
open scoped MatrixGroups Matrix
open GlobalTheory.KZ GlobalTheory.K4 UpperTheory.V.Z.Kato.Sym
namespace UpperTheory.V.Z.Kato.Sym.PC
theorem _root_.solution :
    ∀ (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (ε : Ω →+* ℂ) (X : Tower Ω ε) (m c d M : ℕ), 0 < m → 1 < c → 1 < d → Nat.Coprime c 6 → Nat.Coprime d 6 → Lv c d M → ∀ t w, IsSec X m t → IsSymb X m c d M t w → ∀ s, Eqv X m M (w s) := by
  classical
  intro Ω _ _ _ ε X m c d M hm hc hd hc6 hd6 hL t w hT hW s x y hxy
  refine ⟨(hW s x y hxy).1, fun γ => ?_⟩
  have hR := rowB Ω M hL.1
  have hSg := sgB Ω ε X
  have hAd := admB Ω ε X
  have hUτ : ∀ (τ : X.K ≃+* X.K) (s' : Gal(Ω/ℚ)), admitted X τ s' → ∀ a, IsU X a → IsU X (τ a) :=
    fun τ s' h => (hAd.2.2.2.2.2.1 τ s' h).1
  have hgr : ∀ z : Row M, gr M s (gr M s⁻¹ z) = z := by
    intro z
    rw [← (hR.1 s s⁻¹ z).1, mul_inv_cancel, (hR.1 1 1 z).2]
  have hok0 : Ok (gr M s⁻¹ x) (gr M s⁻¹ y) := (hR.2.1 x y hxy).2.2.1 s⁻¹
  have hokγ : Ok (rt x γ) (rt y γ) := (hR.2.1 x y hxy).2.2.2 γ
  have hok1 : Ok (gr M s⁻¹ (rt x γ)) (gr M s⁻¹ (rt y γ)) := (hR.2.1 _ _ hokγ).2.2.1 s⁻¹
  have sx0 := hSg c M hc hc6 hL.1 hL.2.1 _ (hR.2.1 _ _ hok0).1
  have sy0 := hSg d M hd hd6 hL.1 hL.2.2 _ (hR.2.1 _ _ hok0).2.1
  have sx := hSg c M hc hc6 hL.1 hL.2.1 _ (hR.2.1 _ _ hxy).1
  have sy := hSg d M hd hd6 hL.1 hL.2.2 _ (hR.2.1 _ _ hxy).2.1
  have sxγ := hSg c M hc hc6 hL.1 hL.2.1 _ (hR.2.1 _ _ hokγ).1
  have syγ := hSg d M hd hd6 hL.1 hL.2.2 _ (hR.2.1 _ _ hokγ).2.1
  have sx1 := hSg c M hc hc6 hL.1 hL.2.1 _ (hR.2.1 _ _ hok1).1
  have sy1 := hSg d M hd hd6 hL.1 hL.2.2 _ (hR.2.1 _ _ hok1).2.1
  have ga_u : X.gal s (sg X c M (gr M s⁻¹ x)) = sg X c M x := by rw [sx0.2.2.1 s, hgr]
  have ga_v : X.gal s (sg X d M (gr M s⁻¹ y)) = sg X d M y := by rw [sy0.2.2.1 s, hgr]
  have hP := (hT _ _ sx0.1 sy0.1).1
  obtain ⟨S, hSn⟩ := mvNear Ω ε X m hm _ _ _ hP
  obtain ⟨γ', hγ'⟩ := recip Ω ε X s γ
    (insert (sg X c M (gr M s⁻¹ x)) (insert (sg X d M (gr M s⁻¹ y)) S))
  have hB : IsPt X m (sg X c M (rt x γ)) (sg X d M (rt y γ))
      (t (sg X c M (rt x γ)) (sg X d M (rt y γ))) := (hT _ _ sxγ.1 syγ.1).1
  have h2 := (hT _ _ sx.1 sy.1).2 γ
  rw [sx.2.1 γ, sy.2.1 γ] at h2
  have p1 := mvComp Ω ε X m hm (X.gal s) (slR X (ofSL γ)) s 1 (hAd.2.1 s) (hAd.1 _) _ _ _ _ _ hP
    (by rw [ga_u, ga_v]; exact (hT _ _ sx.1 sy.1).1)
    (by
      change IsPt X m (X.sl (ofSL γ) (X.gal s _)) (X.sl (ofSL γ) (X.gal s _)) _
      rw [ga_u, ga_v, sx.2.1 γ, sy.2.1 γ]
      exact hB) _ _ (hW s x y hxy).2 h2
  have a1 := hAd.2.2.2.1 _ _ _ _ (hAd.2.1 s) (hAd.1 (ofSL γ))
  rw [one_mul] at a1 p1
  have e_u : X.sl (ofSL γ') (sg X c M (gr M s⁻¹ x)) = sg X c M (gr M s⁻¹ (rt x γ)) := by
    apply (X.gal s).injective
    rw [← hγ' _ (by simp), ga_u, sx.2.1 γ, sx1.2.2.1 s, hgr]
  have e_v : X.sl (ofSL γ') (sg X d M (gr M s⁻¹ y)) = sg X d M (gr M s⁻¹ (rt y γ)) := by
    apply (X.gal s).injective
    rw [← hγ' _ (by simp), ga_v, sy.2.1 γ, sy1.2.2.1 s, hgr]
  have h3 := (hT _ _ sx0.1 sy0.1).2 γ'
  rw [e_u, e_v] at h3
  have p2 := mvComp Ω ε X m hm (slR X (ofSL γ')) (X.gal s) 1 s (hAd.1 _) (hAd.2.1 s) _ _ _ _ _ hP
    (by
      change IsPt X m (X.sl (ofSL γ') _) (X.sl (ofSL γ') _) _
      rw [e_u, e_v]
      exact (hT _ _ sx1.1 sy1.1).1)
    (by
      change IsPt X m (X.gal s (X.sl (ofSL γ') _)) (X.gal s (X.sl (ofSL γ') _)) _
      rw [e_u, e_v, sx1.2.2.1 s, sy1.2.2.1 s, hgr, hgr]
      exact hB) _ _ h3 (hW s (rt x γ) (rt y γ) hokγ).2
  have a2 := hAd.2.2.2.1 _ _ _ _ (hAd.1 (ofSL γ')) (hAd.2.1 s)
  rw [mul_one] at a2 p2
  rw [map_one, one_pow, one_mul] at p2
  have hfix : ∀ f ∈ insert (sg X c M (gr M s⁻¹ x)) (insert (sg X d M (gr M s⁻¹ y)) S),
      (((X.gal s).trans (slR X (ofSL γ))).trans ((slR X (ofSL γ')).trans (X.gal s)).symm) f = f := by
    intro f hf
    rw [RingEquiv.trans_apply]
    have k : ((X.gal s).trans (slR X (ofSL γ))) f = ((slR X (ofSL γ')).trans (X.gal s)) f := hγ' f hf
    rw [k, RingEquiv.symm_apply_apply]
  have aρ := hAd.2.2.2.1 _ _ _ _ a1 (hAd.2.2.2.2.1 _ _ a2)
  rw [inv_mul_cancel] at aρ
  have near := hSn _ 1 aρ (fun f hf => hfix f (by simp [hf]))
  have p3 := mvComp Ω ε X m hm _ ((slR X (ofSL γ')).trans (X.gal s)) 1 s aρ a2 _ _ _ _ _ hP
    (by rw [hfix _ (by simp), hfix _ (by simp)]; exact hP)
    (by
      rw [hfix _ (by simp), hfix _ (by simp)]
      change IsPt X m (X.gal s (X.sl (ofSL γ') _)) (X.gal s (X.sl (ofSL γ') _)) _
      rw [e_u, e_v, sx1.2.2.1 s, sy1.2.2.1 s, hgr, hgr]
      exact hB) _ _ near p2
  rw [map_one, one_pow, one_mul, mul_one] at p3
  have htr : ((((X.gal s).trans (slR X (ofSL γ))).trans
      ((slR X (ofSL γ')).trans (X.gal s)).symm).trans ((slR X (ofSL γ')).trans (X.gal s)))
      = (X.gal s).trans (slR X (ofSL γ)) := by
    ext f
    simp only [RingEquiv.trans_apply, RingEquiv.apply_symm_apply]
  rw [htr] at p3
  have hC := ((mvEx Ω ε X m hm _ s a1 _ _ _ hP).2.2.2 _
    (by
      change IsPt X m (X.sl (ofSL γ) (X.gal s _)) (X.sl (ofSL γ) (X.gal s _)) _
      rw [ga_u, ga_v, sx.2.1 γ, sy.2.1 γ]
      exact hB) _ _ p3).mp p1
  rw [mul_one] at hC
  have hu : (unU X (slR X (ofSL γ))) (w s x y) = slU X (ofSL γ) (w s x y) := Units.ext rfl
  rw [hu] at hC
  rcases Nat.lt_or_ge 1 m with h1m | h1m
  · haveI : Fact (1 < m) := ⟨h1m⟩
    have hcyc := ((lgB Ω ε X m hm).2.2.2.2.2.2 1 1).2.1
    rw [hcyc, ZMod.val_one, pow_one] at hC
    exact hC
  · obtain rfl : m = 1 := by omega
    exact ⟨(w s (rt x γ) (rt y γ))⁻¹ * slU X (ofSL γ) (w s x y), by group⟩
end UpperTheory.V.Z.Kato.Sym.PC
