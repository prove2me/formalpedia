-- Prove2me | solution 1 for GlobalTheory.ToricRank.exists_matrix_level
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T23:03:00.746481+00:00
-- url     : https://prove2.me/submissions/3b61a037-b9bb-4ec3-ba62-d30d1dcd822f

import Mathlib
import Definitions.hex_47.hex_8b.Def_Formalism_LocalToGlobal_ProjectiveLattices_BetaAtSymm
import Definitions.hex_41.hex_aa.Def_Formalism_LocalToGlobal_ProjectiveLattices_OneLtAbsNormReal
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_fd.hex_e9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_UniversalCharts_ChartLawPf
import Definitions.hex_35.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsConstantEigenbasisTangentArc
import Definitions.hex_9f.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsCoprimeTwoSubRtTwoAddRt
import Definitions.hex_c2.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsMulEqSmulOne
import Theorems.hex_ce.hex_59.Thm_GlobalTheory_ToricRank_exists_mul_eq_one
import Theorems.hex_d5.hex_90.Thm_GlobalTheory_ToricRank_exists_action_pullback
import Theorems.hex_bc.hex_77.Thm_GlobalTheory_ToricRank_exists_matrix_torus
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_9c.hex_20.Thm_GlobalTheory_ConstBasis_eq_diagMap
import Theorems.hex_82.hex_c7.Thm_GlobalTheory_ConstTan_fst_dualMapR
import Theorems.hex_cc.hex_d6.Thm_GlobalTheory_ConstTan_fst_jet
import Theorems.hex_65.hex_c6.Thm_GlobalTheory_ConstTan_snd_dualMapR
import Theorems.hex_a2.hex_36.Thm_GlobalTheory_ConstTan_snd_jet
import Theorems.hex_62.hex_b0.Thm_GlobalTheory_Conv_coe_expandConv
import Theorems.hex_8f.hex_6f.Thm_GlobalTheory_Conv_coe_expandConvLaurent
import Theorems.hex_23.hex_c0.Thm_GlobalTheory_Conv_evLoc_algebraMap
import Theorems.hex_0f.hex_09.Thm_GlobalTheory_Conv_expandConv_u
import Theorems.hex_7d.hex_16.Thm_GlobalTheory_Diag_dualBasis_apply
import Theorems.hex_fb.hex_8a.Thm_GlobalTheory_Diag_lieVec_comp_diagMap
import Theorems.hex_a4.hex_9b.Thm_GlobalTheory_Diag_lieVec_injective
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_aa.hex_01.Thm_GlobalTheory_FunDescent_hom_ext
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_79.hex_9d.Thm_GlobalTheory_LieEigen_prodPts_injective
import Theorems.hex_00.hex_fc.Thm_GlobalTheory_Retract_smooth
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_TorusExt_qkMk_g
import Theorems.hex_c7.hex_2c.Thm_GlobalTheory_TorusExt_qkMk_y
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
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
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.TorusExt.qkMk_g
attribute [local simp] GlobalTheory.TorusExt.qkMk_y
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ToricRank
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Serre GlobalTheory.EigenSplit GlobalTheory.LieEigen Matrix
open ReciprocityTheory.ChartRestriction.G.Chart (prodPts)
open scoped CategoryTheory.Obj
open IsLocalRing ReciprocityTheory.ChartRestriction.G.Out
namespace GlobalTheory.ToricRank
theorem _root_.solution {R : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {D : DegData R (maximalIdeal R)} {P : PolAV (Sp (FractionRing R))} {G : Over (Sp R)} [GrpObj G] [IsCommMonObj G]
    (U : UnifPre (maximalIdeal R) D P G) {O : Type} [CommRing O] [StarRing O] [Module O D.toPre.X] {oD : D.OAct O}
    {oP : P.OAct O} {aG : OAct O G} (hl : U.OLinear O oD oP aG.toRingAct)
    {g r : ℕ} {v : Fin g → (epsR R ⟶ G)} (hv : IsLieBasis v)
    {ρ : O →+* Module.End R (Fin g → R)} (hρ : ∀ a c, prodPts (ρ a c) v = prodPts c v ≫ aG.act a)
    (b : Module.Basis (Fin r) ℤ D.toPre.X) (e : ℕ) :
    ∃ (C : Matrix (Fin r) (Fin g) R) (D' : Matrix (Fin g) (Fin r) R), C * D' = 1 ∧ ∀ a k j,
      (C * (LinearMap.toMatrix' (ρ a))ᵀ - (Matrix.of fun k j => (b.repr (star a • b j) k : R)) * C) k j ∈
        maximalIdeal R ^ (e + 1) := by
  have := U.smooth
  let f := Ideal.Quotient.mk (maximalIdeal R ^ (e + 1))
  obtain ⟨v', ρ', hv', hρ', hM⟩ := exists_action_pullback hv hρ f
  let gc := U.gt e
  have := gc.i_hom
  obtain ⟨C₀, hC₀⟩ := exists_matrix_torus hv' b gc.i
  choose C hC using fun i j => Ideal.Quotient.mk_surjective (C₀ i j)
  have hC' : (Matrix.of C).map f = C₀ := Matrix.ext hC
  obtain ⟨D', hD'⟩ := exists_mul_eq_one e (Matrix.of C) fun u hu => by
    let c := (Diag.dualBasis _ b).equivFun.symm u
    have hc : (fun k => c (b k)) = u := (Diag.dualBasis _ b).equivFun.apply_symm_apply u
    have h₁ : Diag.lieVec c ≫ gc.i = Diag.lieVec 0 ≫ gc.i := by
      rw [hC₀, hC₀, hc, ← hC', hu]
      exact congrArg (prodPts · v') (Matrix.zero_vecMul _).symm
    have h₂ := Diag.lieVec_injective (gc.isKernel.hom_ext h₁ (toUnit_unique _ _))
    rw [← hc, h₂]
    rfl
  refine ⟨Matrix.of C, D', hD', fun a k j => ?_⟩
  obtain ⟨t, ht, hi⟩ := hl.i_lin e a
  obtain rfl := ConstBasis.eq_diagMap (DistribSMul.toAddMonoidHom D.toPre.X (star a)) ht
  have h₁ := congrArg (Diag.lieVec (Diag.dualBasis _ b k) ≫ ·) hi
  rw [← Category.assoc, ← Category.assoc, Diag.lieVec_comp_diagMap, hC₀, hC₀] at h₁
  have h₂ := congrFun (prodPts_injective hv' ((hρ' a _).trans h₁)) j
  rw [hM, vecMul_vecMul] at h₂
  have e₁ : (fun k' => Diag.dualBasis (R ⧸ maximalIdeal R ^ (e + 1)) b k (b k')) = Pi.single k 1 := by
    ext k'
    simp [Diag.dualBasis_apply, Finsupp.single_apply, Pi.single_apply]
  rw [e₁, Matrix.single_one_vecMul] at h₂
  rw [Matrix.sub_apply, ← Ideal.Quotient.eq]
  change (Matrix.map _ f) k j = (Matrix.map _ f) k j
  rw [Matrix.map_mul, Matrix.map_mul, hC']
  refine h₂.trans ?_
  simp [Matrix.mul_apply, vecMul, dotProduct, Diag.dualBasis_apply]
end GlobalTheory.ToricRank
