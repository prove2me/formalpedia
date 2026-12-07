-- Prove2me | solution 2 for GlobalTheory.UT.nuGe_zero_iff_span_translates
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-07T21:03:36.398374+00:00
-- url     : https://prove2.me/submissions/edea58d9-7d73-41a9-9c8d-7963799919b8

import Mathlib
import Definitions.hex_ef.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsZeroGt
import Definitions.hex_3d.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DataRigidSt
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_e7.hex_30.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ThetaVV
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_5e.hex_b4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_VRatioGtStatement
import Definitions.hex_0c.hex_1a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ValuationMultiplicationInvariance
import Definitions.hex_5e.hex_7e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PeriodicValuation
import Definitions.hex_17.hex_14.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBC
import Definitions.hex_9c.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_TXFrame
import Definitions.hex_ae.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_AllDV
import Definitions.hex_2e.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsFrameRatio
import Definitions.hex_42.hex_42.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsProjectiveRep
import Definitions.hex_09.hex_88.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExpBijFAndExpandsFLin
import Definitions.hex_85.hex_22.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_DimEqRankAddDim
import Definitions.hex_ce.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_NuGeIffOfIsActOfOfQkToAkU
import Definitions.hex_ad.hex_53.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsGenOfTop
import Definitions.hex_7f.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UniformisationTorsionIdentificationWithPairing
import Definitions.hex_48.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUniqueThetaConst
import Definitions.hex_30.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_PrimitiveExpansionThetaPullbackHeisenbergTranslaStatement
import Definitions.hex_7e.hex_de.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ValuationNonnegIffSpanMultiplicationTranslates
import Theorems.hex_8a.hex_13.Thm_GlobalTheory_ThetaSpan_eq_sum_translates
import Theorems.hex_7a.hex_53.Thm_GlobalTheory_ThetaSpan_exists_pos_le
import Theorems.hex_2f.hex_83.Thm_GlobalTheory_ThetaSpan_exists_value
import Theorems.hex_1d.hex_bc.Thm_GlobalTheory_ThetaSpan_exists_comm
import Theorems.hex_ce.hex_08.Thm_GlobalTheory_ThetaSpan_exists_operators
import Theorems.hex_89.hex_1a.Thm_GlobalTheory_AbLaw_CechOne_IsCocycle_swap
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_d9.hex_ec.Thm_GlobalTheory_AmpleLocal_IsLoc_unit
import Theorems.hex_83.hex_1b.Thm_GlobalTheory_AmpleSpan_IsRatio_unique
import Theorems.hex_74.hex_c7.Thm_GlobalTheory_Cartier_SecMaps_unique
import Theorems.hex_07.hex_e2.Thm_GlobalTheory_ConstFam_SecThrough_unique
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_cf.hex_cc.Thm_GlobalTheory_ExpansionValueZero_exists_value
import Theorems.hex_0b.hex_6f.Thm_GlobalTheory_GermJets_nuGe_sum
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_65.hex_fc.Thm_GlobalTheory_IntegralJets_one_le_pow
import Theorems.hex_29.hex_46.Thm_GlobalTheory_IsHilbertPoly_unique
import Theorems.hex_52.hex_3f.Thm_GlobalTheory_IsSiegel_smul
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_e4.hex_0c.Thm_GlobalTheory_NormTheta_exists_value
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_13.hex_a5.Thm_GlobalTheory_SecRingIso_Corresp_unique
import Theorems.hex_74.hex_bd.Thm_GlobalTheory_SecRingIso_FnCorresp_unique
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_a0.hex_f7.Thm_GlobalTheory_SymFrame_HasGen_unique
import Theorems.hex_12.hex_90.Thm_GlobalTheory_T_primitive_expansion_thetaPullback_heisenbergTranslates
import Theorems.hex_65.hex_2d.Thm_GlobalTheory_ThetaRep_finrank_secM
import Theorems.hex_25.hex_f4.Thm_GlobalTheory_TorsionIso_torsion_eq
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_TorusExt_qkMk_g
import Theorems.hex_c7.hex_2c.Thm_GlobalTheory_TorusExt_qkMk_y
import Theorems.hex_9e.hex_c5.Thm_GlobalTheory_TorusUnit_IsCharNear_unique
import Theorems.hex_a7.hex_ad.Thm_GlobalTheory_TwistZero_Triv_congr
import Theorems.hex_00.hex_f2.Thm_GlobalTheory_UT_CoefBasic_pt_eq
import Theorems.hex_92.hex_2d.Thm_GlobalTheory_UT_CoefVal_HV_congr
import Theorems.hex_1b.hex_25.Thm_GlobalTheory_UT_CoefVal_HV_smul
import Theorems.hex_d8.hex_30.Thm_GlobalTheory_UT_SymFrame_GRep_congr
import Theorems.hex_a2.hex_66.Thm_GlobalTheory_UT_dim_eq_rank_add_dim
import Theorems.hex_65.hex_c4.Thm_GlobalTheory_UT_expBijF_and_expandsF_lin
import Theorems.hex_66.hex_da.Thm_GlobalTheory_UU_CubWeil_unique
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
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_68.hex_7e.Thm_GlobalTheory_existsUnique_thetaConst
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_7e.hex_b9.Thm_GlobalTheory_nuGe_iff_of_isActOf_of_qkToAkU
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_da.hex_97.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_smul
import Theorems.hex_86.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_smul
import Theorems.hex_1c.hex_d1.Thm_ReciprocityTheory_ChartRestriction_G_DVR_exists_value
import Theorems.hex_72.hex_0c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_isSmul_iff
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_e8.hex_0e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pt_eq
import Theorems.hex_e6.hex_4e.Thm_ReciprocityTheory_ChartRestriction_G_H1_JetApproximation_one_le_pow
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AbLaw.CechOne.kerEquiv_val
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.TorusExt.qkMk_g
attribute [local simp] GlobalTheory.TorusExt.qkMk_y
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
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT
open GlobalTheory GlobalTheory.UT
open GlobalTheory.ThetaSpan
namespace GlobalTheory.UT
theorem _root_.solution : LL → TwistBCSpanStatement → TWM.VRatioGtStatement → TWStatement → UUStatement → AllUV fun {V} _ _ _ {ϖ} hϖ {D} Q {F} _ _ {v} hv {A} {G} _ _ U => ∀ w₀ ρ, NormW U.toUnifPre w₀ ρ → ∀ (th : SecA A F 1) (ϑ : Fam D.toPre F 1), U.ExpandsF F 1 w₀ th ϑ → Prim D Q v ϑ → ∀ (m : ℕ), Odd m → IsUnit (m : V) → 3 ≤ m → ∀ s : Fam D.toPre F (m ^ 2), NuGe D Q F v (m ^ 2) s 0 ↔ ∃ (n : ℕ) (a : Fin n → F) (x : Fin n → (TFK (R := V) F ⟶ A.A)) (t : Fin n → SecA A F (m ^ 2)) (c : Fin n → F) (r : Fin n → Fam D.toPre F (m ^ 2)), (∀ i, 0 ≤ v (a i) ∧ x i ^ (m ^ 2) = 1 ∧ ThC A ρ m th (x i) (t i) (c i) ∧ U.ExpandsF F (m ^ 2) w₀ (t i) (r i)) ∧ s = ∑ i, a i • r i := by
  intro hLL hBC hVR hTW hUU V _ _ _ _ hc ϖ hϖ D Q hQ F _ _ _ v hv A G _ _ hG U w₀ ρ hN th ϑ hth hprim m hm hmu _ s
  have hL := hLL.1
  have hP := GlobalTheory.T.primitive_expansion_thetaPullback_heisenbergTranslates hLL hBC hVR hTW hUU V hc ϖ hϖ D Q hQ F v hv A G hG U w₀ ρ hN th ϑ hth hprim m hm hmu
  constructor
  swap
  · rintro ⟨n, a, x, t, c, r, h, rfl⟩
    refine GlobalTheory.GermJets.nuGe_sum _ _ _ fun i _ => ?_
    obtain ⟨h₁, h₂, h₃, h₄⟩ := h i
    have := NuGe.smul Q (q := 0) h₁ ((isSmul_iff _ _ _).2 rfl) (hP _ _ _ _ h₂ h₃ h₄).1
    rwa [add_zero] at this
  intro hs
  have hA : AdmBase V (maximalIdeal V) := ⟨inferInstance, inferInstance, inferInstance, hc⟩
  have hN1 : 1 ≤ m ^ 2 := Nat.one_le_pow _ _ hm.pos
  have hvm : v (m : F) = 0 := by
    have := hv (algebraMap V (FractionRing V) m) 0 ⟨hmu.unit, by simp⟩
    rwa [map_natCast, map_natCast] at this
  have hm0 : (m : F) ≠ 0 := fun h => by
    rw [h, AddValuation.map_zero] at hvm
    exact WithTop.top_ne_zero hvm
  have hN0 : ((m ^ 2 : ℕ) : F) ≠ 0 := by rw [Nat.cast_pow]; exact pow_ne_zero _ hm0
  obtain ⟨hB, hlin⟩ := expBijF_and_expandsF_lin hLL V _ hA D A G hG U
  have hdim : A.g = D.toPre.rank + D.toPre.P.g := dim_eq_rank_add_dim hLL V _ hA D A G hG U
  obtain ⟨f, hf₁, hf₂, -⟩ := GlobalTheory.TorsionIso.torsion_eq hLL V _ hA D A G hG U F (m ^ 2) hN1
  have hT := GlobalTheory.existsUnique_thetaConst hLL V A F ρ hN.2.1 m hm th
  obtain ⟨b, hbi, hb0, hb⟩ := hUU V ϖ hϖ D Q hQ F v hv (Or.inl inferInstance) (m ^ 2) hN1
  obtain ⟨hB₁, hB₂⟩ := hB F (m ^ 2) hN1 w₀ hN.1

  choose E hE hEu using hB₁
  let κ : F ≃+* Γ((TFK (R := V) F).left, ⊤) := (Scheme.ΓSpecIso (CommRingCat.of F)).symm.commRingCatIsoToRingEquiv
  have hEb : Function.Bijective E := by
    refine ⟨fun a a' h => (hB₂ (E a)).unique (hE _) (h ▸ hE a'), fun r => ?_⟩
    obtain ⟨t, ht, -⟩ := hB₂ r
    exact ⟨t, (hEu t r ht).symm⟩
  obtain ⟨hrk, T₀, hact, hcomm⟩ := exists_operators hL.globalFns A ((m ^ 2 : ℕ) : ℤ) (TFK (R := V) F) κ E hEb
    fun c t t' t'' h => (hEu _ _ (hlin F (m ^ 2) w₀ t t' t'' _ _ c (hE _) (hE _) h)).symm
  replace hrk : Module.finrank F (Fam D.toPre F (m ^ 2)) = (m ^ 2) ^ A.g :=
    hrk.trans (ThetaRep.finrank_secM hL.secBaseChange A hN1 (jFK (R := V) F))
  haveI : Module.Finite F (Fam D.toPre F (m ^ 2)) := Module.finite_of_finrank_pos (by rw [hrk]; positivity)
  let B := basisOfLinearIndependentOfCardEqFinrank' b hbi (by rw [Fintype.card_fin, hrk, hdim])
  have hBb : ∀ i, B i = b i := fun i => congrFun (coe_basisOfLinearIndependentOfCardEqFinrank' _ _ _) i
  have hint : ∀ r, NuGe D Q F v (m ^ 2) r 0 → ∀ i, 0 ≤ v (B.repr r i) := fun r hr i => by
    obtain ⟨c, h₁, rfl⟩ := (hb r).1 hr
    simp only [← hBb]
    rw [B.repr_sum_self]
    exact h₁ i

  have hcard : Nat.card {x : TFK (R := V) F ⟶ A.A // x ^ (m ^ 2) = 1} = (m ^ 2) ^ (2 * A.g) :=
    (hL.mulN _ A (m ^ 2) hN1).2.2.2.2 F (jFK (R := V) F) hN0
  haveI : Finite {x : TFK (R := V) F ⟶ A.A // x ^ (m ^ 2) = 1} :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; positivity)
  letI := Fintype.ofFinite {x : TFK (R := V) F ⟶ A.A // x ^ (m ^ 2) = 1}
  have hθ : ∀ x : {x : TFK (R := V) F ⟶ A.A // x ^ (m ^ 2) = 1},
      ∃ θ, SymLift A.A A.L ((m ^ 2 : ℕ) : ℤ) (m ^ 2) x.1 θ := fun x => by
    obtain ⟨_, ⟨_, _, θ, -, -, -, h, -⟩, -⟩ := hT x.1 x.2
    exact ⟨θ, h⟩
  choose θ hθ using hθ
  obtain ⟨e, he, hsep⟩ := exists_comm hL A (jFK (R := V) F) hN0 θ fun a => (hθ a).pt_eq
  let T := fun x => T₀ (θ x)
  choose act hact hTa using hact
  have hnu : ∀ x r q, NuGe D Q F v (m ^ 2) r q ↔ NuGe D Q F v (m ^ 2) (T x r) q := fun x r q => by
    obtain ⟨a, rfl⟩ := hEb.2 r
    obtain ⟨p, hp⟩ := hf₂ x.1 x.2
    rw [← hTa]
    exact nuGe_iff_of_isActOf_of_qkToAkU hL hTW V ϖ hϖ D A G U hB Q hQ F v hv (m ^ 2) hN1 w₀ hN.1 (θ x) p
      ((hf₁ p _).2 ((hθ x).pt_eq.trans hp.symm)) (m ^ 2) hN1 (by rw [(hθ x).pt_eq]; exact x.2) (hθ x).pow_eq
      _ _ _ _ (hE _) (hE _) (hact _ _) q

  obtain ⟨_, ⟨α, s₁, -, a₁, a₂, a₃, -⟩, -⟩ := hT 1 (one_pow _)
  choose c hcv using fun x => exists_value A hN.2.1 (k := m ^ 2) (act (θ x) s₁)
  have hC : ∀ x, ThC A ρ m th x.1 (act (θ x) s₁) (c x) := fun x =>
    ⟨α, s₁, θ x, a₁, a₂, a₃, hθ x, hact _ _, hcv x⟩
  set s₀ := E s₁ with hs₀
  have hEx : ∀ x, U.ExpandsF F (m ^ 2) w₀ (act (θ x) s₁) (T x s₀) := fun x => by
    rw [hs₀, ← hTa]; exact hE _
  obtain ⟨p₁, p₂⟩ := hP _ _ _ _ (one_pow _) (hC ⟨1, one_pow _⟩) (hEx _)
  rw [← hnu] at p₁
  simp only [← hnu] at p₂
  obtain ⟨i, hi⟩ : ∃ i, v (B.repr s₀ i) = 0 := by
    by_contra h
    push Not at h
    obtain ⟨r, hr, hr'⟩ := exists_pos_le (fun i => v (B.repr s₀ i)) fun i => lt_of_le_of_ne (hint _ p₁ i) (h i).symm
    refine p₂ r hr ?_
    rw [← B.sum_repr s₀]
    refine GlobalTheory.GermJets.nuGe_sum _ _ _ fun i _ => ?_
    have := NuGe.smul Q (hr' i) ((isSmul_iff _ _ _).2 rfl) (hb0 i)
    rwa [zero_add, ← hBb] at this
  have hi0 : B.coord i s₀ ≠ 0 := fun h => by
    rw [show B.repr s₀ i = 0 from h, AddValuation.map_zero] at hi
    exact WithTop.top_ne_zero hi
  have key := eq_sum_translates T (fun x y => κ.symm (e x y).val) (fun x y => hcomm _ _ _ (he x y))
    (fun x y h => by
      obtain ⟨z, hz⟩ := hsep x y h
      exact ⟨z, fun h' => hz (Units.ext (κ.symm.injective h'))⟩)
    (by rw [← Nat.card_eq_fintype_card, hcard, hrk, ← pow_mul, ← pow_mul, ← pow_mul]; congr 1; ring)
    (by rw [hrk, Nat.cast_pow]; exact pow_ne_zero _ hN0) (B.coord i) s₀ hi0 s
  let j := (Fintype.equivFin {x : TFK (R := V) F ⟶ A.A // x ^ (m ^ 2) = 1}).symm
  refine ⟨_, _, fun k => (j k).1, _, fun k => c (j k), fun k => T (j k) s₀,
    fun k => ⟨?_, (j k).2, hC _, hEx _⟩, key.trans (Equiv.sum_comp j _).symm⟩
  have h₁ := hint ((T (j k)).symm s) ((hnu (j k) _ _).2 (by rwa [LinearEquiv.apply_symm_apply])) i
  have h₂ : v ((Module.finrank F (Fam D.toPre F (m ^ 2)) : F) * B.coord i s₀) = 0 := by
    rw [AddValuation.map_mul, hrk, Nat.cast_pow, Nat.cast_pow, AddValuation.map_pow, AddValuation.map_pow, hvm,
      smul_zero, smul_zero, zero_add]
    exact hi
  have h₃ : (Module.finrank F (Fam D.toPre F (m ^ 2)) : F) * B.coord i s₀ ≠ 0 := fun h => by
    rw [h, AddValuation.map_zero] at h₂
    exact WithTop.top_ne_zero h₂
  have h₄ := AddValuation.map_mul v (B.coord i ((T (j k)).symm s) /
    ((Module.finrank F (Fam D.toPre F (m ^ 2)) : F) * B.coord i s₀))
    ((Module.finrank F (Fam D.toPre F (m ^ 2)) : F) * B.coord i s₀)
  rw [div_mul_cancel₀ _ h₃, h₂, add_zero] at h₄
  exact h₄ ▸ h₁
end GlobalTheory.UT
