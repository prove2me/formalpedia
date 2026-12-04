-- Prove2me | Definitions.hex_8a.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_NonemptyFamilyUnifIffUnifAt
-- name    : Development_AbelianVarietyTheory_Proofs_ModuliProofs_NonemptyFamilyUnifIffUnifAt
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T16:33:59.369656+00:00
-- url     : https://prove2.me/theorems/8af9bc9d-77e4-5622-adc4-b4e705f6212e
-- title:
--   Nonempty Family Unif Iff Unif At
-- statement:
--   Definitions and structural lemmas for Nonempty Family Unif Iff Unif At, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/NonemptyFamilyUnifIffUnifAt.lean

import Mathlib
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_48.hex_c2.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_SymplecticBasisLevel
import Definitions.hex_72.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsIsDerivAt0NotIsDerivAlong
import Definitions.hex_f4.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_VerticalDerivativeInCoordinates
import Definitions.hex_40.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ExistsEquivOfSumEq
import Definitions.hex_e2.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_IsPreconnectedBlockUnits
import Definitions.hex_c4.hex_85.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_DifferentiableOnLeftInverse
import Definitions.hex_ba.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_TateIsoExistsLiftOfTwoData
import Definitions.hex_9a.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_DerivativeAlongTangentCombinationModuli
import Definitions.hex_6c.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsPointOfIsPeriod
import Definitions.hex_2b.hex_98.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaUniformisationComplexAbelianVarieties
import Definitions.hex_c4.hex_39.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_FamilyUnifOfParts
import Definitions.hex_91.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsFormEqOne
import Definitions.hex_1b.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ModNOfDvdModulus
import Definitions.hex_40.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSimTrivialOfMult
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_02.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_TypeFnPeriodExistModuliNonempty
import Theorems.hex_c0.hex_d9.Thm_Formalism_L2_Pj_ex_add
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_ef.hex_d3.Thm_GlobalTheory_AbLaw_ExtProd_secMulHom_tmul
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_dc.hex_a4.Thm_GlobalTheory_CMLattice_embAll_apply
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_comp
import Theorems.hex_e1.hex_ea.Thm_GlobalTheory_ComplexPoints_top_le_preimage_iff
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_38.hex_b7.Thm_GlobalTheory_FibreDeriv_isDerivAt0_iff
import Theorems.hex_a3.hex_71.Thm_GlobalTheory_FiniteFlatKilled_postcomp_apply
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_ba.hex_83.Thm_GlobalTheory_HopfQuot_ev_tmul
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_0e.hex_f5.Thm_GlobalTheory_IndefiniteRowSideFullHecke_PeriodMapPresentation_IsPeriodMap_map_smul
import Theorems.hex_b0.hex_f3.Thm_GlobalTheory_IndefiniteRowSideFullHecke_SymplecticBasisLevel_SamePoint_refl
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_ac.hex_ab.Thm_GlobalTheory_IsGradedMap_neg
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_80.hex_28.Thm_GlobalTheory_JetSer_Related_refl
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_7e.hex_56.Thm_GlobalTheory_PairingLevels_Rep_theta
import Theorems.hex_88.hex_3a.Thm_GlobalTheory_PeriodCompare_isDerivAt0_iff
import Theorems.hex_38.hex_ce.Thm_GlobalTheory_PeriodCompare_isHolPeriods_iff
import Theorems.hex_06.hex_42.Thm_GlobalTheory_PeriodCompare_isHolTo_iff
import Theorems.hex_f7.hex_db.Thm_GlobalTheory_PeriodCompare_isHolTo_iff_of_isOpen
import Theorems.hex_9c.hex_70.Thm_GlobalTheory_PeriodCompare_isPeriod_iff
import Theorems.hex_8c.hex_7e.Thm_GlobalTheory_PeriodCompare_isThetaFamily_iff
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_53.hex_98.Thm_GlobalTheory_RiemannRel_cols_iff
import Theorems.hex_cb.hex_7a.Thm_GlobalTheory_RiemannRel_riemann_relations
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_7e.hex_62.Thm_GlobalTheory_SecRingIso_FnCorresp_exists
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_85.hex_dc.Thm_GlobalTheory_TanMod_smT_zero_of
import Theorems.hex_20.hex_f6.Thm_GlobalTheory_TanMod_unit_of_smT_zero
import Theorems.hex_6c.hex_76.Thm_GlobalTheory_TangentOrigin_top_le_preimage_iff
import Theorems.hex_eb.hex_04.Thm_GlobalTheory_ThetaBundleSym_HasFactor_neg
import Theorems.hex_da.hex_bf.Thm_GlobalTheory_ThetaModelGroup_IsLevel_neg
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_e7.hex_49.Thm_GlobalTheory_VerticalDeriv_isDerivAt0_unique
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_4d.hex_6a.Thm_GlobalTheory_evalPair_C
import Theorems.hex_ac.hex_16.Thm_GlobalTheory_evalPair_X
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_10.hex_f8.Thm_GlobalTheory_thetaLevelBasis_apply
import Theorems.hex_f7.hex_04.Thm_GlobalTheory_thetaLevelCharBasis_apply
import Theorems.hex_0f.hex_ab.Thm_P2M_GlobalTheory_TanMod_spMap_comp__ec2060aa7fa9
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_61.hex_6d.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_neg
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_c1.hex_30.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimB_ex_add
import Theorems.hex_08.hex_61.Thm_ReciprocityTheory_ChartRestriction_G_Semi_Rosenlicht_toUnit_left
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
attribute [local simp] GlobalTheory.CMLattice.embAll_apply
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.FiniteFlatKilled.postcomp_apply
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.HopfQuot.ev_tmul
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.KuennethOne.appLE_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_appLE
attribute [local simp] GlobalTheory.KuennethOne.rs_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_self
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.UU.mem_kSubgroup
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.evalPair_C
attribute [local simp] GlobalTheory.evalPair_X
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.restrictPoints_val
attribute [local simp] GlobalTheory.thetaLevelBasis_apply
attribute [local simp] GlobalTheory.thetaLevelCharBasis_apply


set_option autoImplicit false
noncomputable section
namespace GlobalTheory.UnifCompare
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding IsTypeFn IsThetaFrame
open GlobalTheory.IndefiniteRowSideFullHecke.PeriodMapPresentation hiding IsTypeFn IsThetaFrame
open GlobalTheory.IndefiniteRowSideFullHecke.SymplecticBasisLevel GlobalTheory.PeriodCompare
open scoped Matrix
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
section Lattice
theorem fixes_iff (D' : Datum H) (l : Level H) (ψ : D'.La ≃ₗ[𝓞 E] D'.La) :
    (∀ x, ψ x - x ∈ l.Mb • (⊤ : Submodule (𝓞 E) D'.La)) ↔
      ∀ a ∈ l.Mb.map (H.bar : 𝓞 E →+* 𝓞 E) • (⊤ : Submodule (𝓞 E) D'.La), ∃ e, ψ a = a + l.M • e := by
  have hM : (l.M : 𝓞 E) ∈ l.Mb := by
    have : (l.M : 𝓞 E) ∈ l.Mb * l.Mb.map (H.bar : 𝓞 E →+* 𝓞 E) := by
      rw [l.prod]; exact Ideal.mem_span_singleton_self _
    exact Ideal.mul_le_left this
  constructor
  · intro h a ha
    have key : ψ a - a ∈ (l.Mb * l.Mb.map (H.bar : 𝓞 E →+* 𝓞 E)) • (⊤ : Submodule (𝓞 E) D'.La) := by
      rw [mul_comm, Submodule.mul_smul]
      refine Submodule.smul_induction_on ha (fun c hc x _ => ?_) fun x y hx hy => ?_
      · rw [map_smul, ← smul_sub]
        exact Submodule.smul_mem_smul hc (h x)
      · rw [map_add, add_sub_add_comm]
        exact add_mem hx hy
    rw [l.prod, Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists] at key
    obtain ⟨e, -, he⟩ := key
    exact ⟨e, by rw [← Nat.cast_smul_eq_nsmul (𝓞 E), he]; abel⟩
  · intro h x
    obtain ⟨p, hp, q, hq, hpq⟩ := Submodule.mem_sup.1 (l.coprime ▸ (Submodule.mem_top : (1 : 𝓞 E) ∈ ⊤))
    obtain ⟨e, he⟩ := h (q • x) (Submodule.smul_mem_smul hq trivial)
    have : ψ x - x = p • (ψ x - x) + (l.M : 𝓞 E) • e := by
      rw [Nat.cast_smul_eq_nsmul, ← sub_eq_iff_eq_add'.2 he, map_smul, ← smul_sub, ← add_smul, hpq, one_smul]
    rw [this]
    exact add_mem (Submodule.smul_mem_smul hp trivial) (Submodule.smul_mem_smul hM trivial)
theorem samePoint_iff (D' : Datum H) (l : Level H) {g : ℕ} (P P' : D'.La →+ (Fin g → ℂ)) :
    SamePoint D' l P P' ↔ ∃ (gam : D'.La ≃ₗ[𝓞 E] D'.La) (h : (Fin g → ℂ) ≃ₗ[ℂ] (Fin g → ℂ)),
      (∀ a b, D'.EF (gam a) (gam b) = D'.EF a b) ∧
      (∀ a ∈ l.Mb.map (H.bar : 𝓞 E →+* 𝓞 E) • (⊤ : Submodule (𝓞 E) D'.La), ∃ e, gam a = a + l.M • e) ∧
      (∀ a, ∃ e, gam a = a + l.A • e) ∧ ∀ a, P' (gam a) = h (P a) := by
  simp only [SamePoint, FixesLevel, fixes_iff, sub_eq_iff_eq_add', and_assoc]
variable {g : ℕ}
def swapHalves (g : ℕ) : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] (Fin g ⊕ Fin g → ℤ) :=
  LinearEquiv.funCongrLeft ℤ ℤ (Equiv.sumComm (Fin g) (Fin g))
theorem omegaStd_swap (u v : Fin g ⊕ Fin g → ℤ) : omegaStd (swapHalves g u) (swapHalves g v) = -omegaStd u v := by
  simp only [omegaStd, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by simp [swapHalves]
theorem swap_inl (k : Fin g) : swapHalves g (Pi.single (.inl k) 1) = Pi.single (.inr k) 1 := by
  funext s; rcases s with s | s <;> simp [swapHalves, Pi.single_apply]
theorem swap_inr (k : Fin g) : swapHalves g (Pi.single (.inr k) 1) = Pi.single (.inl k) 1 := by
  funext s; rcases s with s | s <;> simp [swapHalves, Pi.single_apply]
def negHalf (g : ℕ) : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] (Fin g ⊕ Fin g → ℤ) :=
  LinearEquiv.piCongrRight fun s => Sum.elim (fun _ => LinearEquiv.refl ℤ ℤ) (fun _ => LinearEquiv.neg ℤ) s
theorem omegaStd_neg (u v : Fin g ⊕ Fin g → ℤ) : omegaStd (negHalf g u) (negHalf g v) = -omegaStd u v := by
  simp only [omegaStd, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by simp [negHalf]; ring
theorem neg_inl (k : Fin g) : negHalf g (Pi.single (.inl k) 1) = Pi.single (.inl k) 1 := by
  funext s; rcases s with s | s <;> simp [negHalf, Pi.single_apply]
theorem neg_inr (k : Fin g) : negHalf g (Pi.single (.inr k) 1) = -Pi.single (.inr k) 1 := by
  funext s; rcases s with s | s <;> simp [negHalf, Pi.single_apply]
variable {D' : Datum H} {ty : Fin g → (E →+* ℂ)}
theorem cols_swap_iff (bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] D'.La) (P : D'.La →+ (Fin g → ℂ))
    (h τ : Matrix (Fin g) (Fin g) ℂ) :
    (∀ k, h *ᵥ P (((swapHalves g).trans bas) (Pi.single (.inl k) 1)) = Pi.single k 1 ∧
      h *ᵥ P (((swapHalves g).trans bas) (Pi.single (.inr k) 1)) = τ *ᵥ Pi.single k 1) ↔
      IsUnit (perF bas P).det ∧ h = (perF bas P)⁻¹ ∧ τ = perTau bas P := by
  simp only [LinearEquiv.trans_apply, swap_inl, swap_inr]
  rw [RiemannRel.cols_iff]
  change h * perF bas P = 1 ∧ τ = h * perE bas P ↔ _
  constructor
  · rintro ⟨h1, h2⟩
    obtain rfl := (Matrix.inv_eq_left_inv h1).symm
    exact ⟨Matrix.isUnit_det_of_left_inverse h1, rfl, h2⟩
  · rintro ⟨h1, rfl, h2⟩
    exact ⟨Matrix.nonsing_inv_mul _ h1, h2⟩
theorem EF_swap {bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] D'.La} (hb : IsSympBasis D' bas) (a b : Fin g ⊕ Fin g → ℤ) :
    D'.EF (((swapHalves g).trans bas) a) (((swapHalves g).trans bas) b) = -omegaStd a b :=
  (hb _ _).trans (omegaStd_swap a b)
theorem siegel {bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] D'.La} (hb : IsSympBasis D' bas) {P : D'.La →+ (Fin g → ℂ)}
    (hP : IsPeriod D' ty P) :
    IsUnit (perF bas P).det ∧ (perTau bas P).IsSymm ∧ ((perTau bas P).map Complex.im).PosDef := by
  obtain ⟨h, τ, hc, -, h1, h2, -⟩ := (RiemannRel.riemann_relations E H D' g ty _ (EF_swap hb)).1 P hP
  obtain ⟨h3, -, rfl⟩ := (cols_swap_iff bas P h τ).1 hc
  exact ⟨h3, h1, h2⟩
theorem EF_eq_neg {bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] D'.La} {sgn : ℤˣ}
    (hb : ∀ a b, D'.EF (bas a) (bas b) = sgn * omegaStd a b) {P : D'.La →+ (Fin g → ℂ)} (hP : IsPeriod D' ty P)
    {h τ : Matrix (Fin g) (Fin g) ℂ} (hτ : (τ.map Complex.im).PosDef)
    (hc : ∀ k, h *ᵥ P (bas (Pi.single (.inl k) 1)) = Pi.single k 1 ∧
      h *ᵥ P (bas (Pi.single (.inr k) 1)) = τ *ᵥ Pi.single k 1) (a b : Fin g ⊕ Fin g → ℤ) :
    D'.EF (bas a) (bas b) = -omegaStd a b := by
  rcases Int.units_eq_one_or sgn with rfl | rfl
  · obtain ⟨h', τ', -, -, -, h2, hu⟩ := (RiemannRel.riemann_relations E H D' g ty ((negHalf g).trans bas)
      fun a b => by simpa [omegaStd_neg] using hb (negHalf g a) (negHalf g b)).1 P hP
    obtain ⟨-, rfl⟩ := hu h (-τ) fun k => by
      simp only [LinearEquiv.trans_apply, neg_inl, neg_inr, map_neg, Matrix.mulVec_neg, Matrix.neg_mulVec, hc k,
        and_self]
    haveI : IsEmpty (Fin g) := ⟨fun k => by
      have h3 := h2.diag_pos (i := k)
      have h4 := hτ.diag_pos (i := k)
      simp at h3 h4
      linarith⟩
    simp [hb, omegaStd]
  · simpa using hb a b
end Lattice
section Deriv
variable {X S : Scheme.{0}} {g : ℕ}
theorem isDerivAt0_smul {F : (Fin g → ℂ) → (Sp ℂ ⟶ X)} {w : Fin g → ℂ} {v : Sp (DualNumber ℂ) ⟶ X}
    (hv : IsDerivAt0 F w v) (c : ℂ) : IsDerivAt0 F (c • w) (spMap (epsScale c) ≫ v) := by
  have h0 : spMap TangentOrigin.fstC ≫ spMap (epsScale c) ≫ v = spMap TangentOrigin.fstC ≫ v := by
    rw [← Category.assoc, TanMod.spMap_comp']
    congr 2
    exact RingHom.ext fun x => by simp [epsScale]
  refine ⟨h0.trans hv.1, fun U h f => ?_⟩
  have h' : ⊤ ≤ v ⁻¹ᵁ U := by
    rw [TangentOrigin.top_le_preimage_iff] at h ⊢
    exact h0 ▸ h
  refine (congrArg TrivSqZeroExt.snd (TangentOrigin.evalPt_spMap_comp (epsScale c) v U h' h f)).trans ?_
  rw [map_smul, ← hv.2 U h' f]
  exact TrivSqZeroExt.snd_map _ _
theorem isDerivAt0_mul {G : Over S} [GrpObj G] {y : Sp ℂ ⟶ S} {F : (Fin g → ℂ) → (Sp ℂ ⟶ G.left)}
    (h0 : F 0 = (1 : Over.mk y ⟶ G).left) {w w' : Fin g → ℂ} {v v' : epsPt y ⟶ G}
    (hv : IsDerivAt0 F w v.left) (hv' : IsDerivAt0 F w' v'.left) : IsDerivAt0 F (w + w') (v * v').left := by
  have t := TanMod.smT_zero_of y v (hv.1.trans h0)
  have t' := TanMod.smT_zero_of y v' (hv'.1.trans h0)
  have t'' : spMap TangentOrigin.fstC ≫ (v * v').left = F 0 :=
    (TanMod.unit_of_smT_zero y (v * v') (by rw [TanMod.smT_mul, t, t', _root_.mul_one])).trans h0.symm
  refine ⟨t'', fun U h f => ?_⟩
  have hF : ⊤ ≤ F 0 ⁻¹ᵁ U := t'' ▸ (TangentOrigin.top_le_preimage_iff _ U).1 h
  have h1 := (TangentOrigin.top_le_preimage_iff v.left U).2 (hv.1.symm ▸ hF)
  have h2 := (TangentOrigin.top_le_preimage_iff v'.left U).2 (hv'.1.symm ▸ hF)
  rw [map_add, ← hv.2 U h1 f, ← hv'.2 U h2 f]
  exact TanDeriv.snd_evAt_mul v v' t t' U h1 h2 h f
theorem isExpDeriv_iff {D : Datum H} {l : Level H} (Xo : Moduli D l) {y : Sp ℂ ⟶ Xo.X}
    {e : (Fin g → ℂ) → (Over.mk y ⟶ univG Xo)} (hol : IsHolTo Set.univ fun z => (e z).left) (h0 : e 0 = 1) :
    IsExpDeriv Xo y e ↔
      (∀ w, ∃! v : epsPt y ⟶ Xo.univ.t.G, IsDerivAt0 (fun z => (e z).left) w v.left) ∧
      ∀ v : epsPt y ⟶ Xo.univ.t.G, spMap (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom ≫ v.left = (e 0).left →
        ∃! w, IsDerivAt0 (fun z => (e z).left) w v.left := by
  have hd := isDerivAt0_iff Filter.univ_mem ((isHolTo_iff _ _).1 hol).2
  have key : ∀ d : (Fin g → ℂ) → (epsPt y ⟶ univG Xo), (∀ w, IsDerivAt0 (fun z => (e z).left) w (d w).left) →
      ∀ w (v : epsPt y ⟶ univG Xo), IsDerivAt0 (fun z => (e z).left) w v.left ↔ d w = v := fun d h w v =>
    ⟨fun hv => Over.OverMorphism.ext (VerticalDeriv.isDerivAt0_unique (h w) hv), fun hv => hv ▸ h w⟩
  constructor
  · rintro ⟨d, h1, -, -, h4⟩
    simp only [key d fun w => (hd _ _).2 (h1 w)]
    exact ⟨fun w => existsUnique_eq', fun v hv => h4 v (h0 ▸ hv)⟩
  · rintro ⟨h1, h2⟩
    choose d h using fun w => (h1 w).exists
    refine ⟨d, fun w => (hd _ _).1 (h w), fun w w' => (key d h _ _).1 ?_,
      fun c w => VerticalDeriv.isDerivAt0_unique (h _) (isDerivAt0_smul (h w) c), fun v hv => ?_⟩
    · exact isDerivAt0_mul (congrArg (·.left) h0) (h w) (h w')
    · simpa only [key d h] using h2 v (h0 ▸ hv)
end Deriv
section Piece
variable {D : Datum H} {l : Level H} (Xo : Moduli D l) {g : ℕ} (ty : Fin g → (E →+* ℂ))
  (D' : Datum H) (u : (D'.La →+ (Fin g → ℂ)) → (Sp ℂ ⟶ Xo.X))
  (ex : ∀ P : D'.La →+ (Fin g → ℂ), (Fin g → ℂ) → (Over.mk (u P) ⟶ univG Xo))
theorem holInFamilies_iff : HolInFamilies Xo ty D' u ex ↔
    ∀ (m : ℕ) (B : Set (Fin m → ℂ)) (P : (Fin m → ℂ) → (D'.La →+ (Fin g → ℂ))), IsOpen B → IsHolPeriods D' ty B P →
      IsHolTo B (fun b => u (P b)) ∧
        IsHolTo (B ×ˢ Set.univ) (fun bz : (Fin m → ℂ) × (Fin g → ℂ) => (ex (P bz.1) bz.2).left) := by
  refine forall₄_congr fun m B P hB => ?_
  rw [isHolPeriods_iff, isHolTo_iff_of_isOpen hB, isHolTo_iff_of_isOpen (hB.prod isOpen_univ)]
variable {Xo ty D' u ex}
theorem isHolTo_ex (hol : HolInFamilies Xo ty D' u ex) {P : D'.La →+ (Fin g → ℂ)} (hP : IsPeriod D' ty P) :
    IsHolTo Set.univ fun z => (ex P z).left := by
  have h := ((holInFamilies_iff ..).1 hol 0 Set.univ (fun _ => P) isOpen_univ
    ⟨fun _ _ => hP, fun _ => differentiableOn_const _⟩).2
  refine fun U f => ⟨?_, ?_⟩
  · simpa using (h U f).1.preimage (f := fun z : Fin g → ℂ => ((0 : Fin 0 → ℂ), z)) (by fun_prop)
  · exact (h U f).2.comp (f := fun z : Fin g → ℂ => ((0 : Fin 0 → ℂ), z)) (by fun_prop)
      fun z hz => ⟨⟨trivial, trivial⟩, hz.2⟩
theorem isThetaFrame_congr {m : ℕ} {S : Scheme.{0}} {G : Over S} [GrpObj G] {L : RigLB G} {B : Set (Fin m → ℂ)}
    {y : (Fin m → ℂ) → (Sp ℂ ⟶ S)} {e : (Fin m → ℂ) → (Fin g → ℂ) → (Sp ℂ ⟶ G.left)}
    {θ θ' : (Fin m → ℂ) → (Fin g → ℂ) → ℂ} (h : ∀ b ∈ B, θ b = θ' b) (hθ : Tor.IsThetaFrame L B y e θ) :
    Tor.IsThetaFrame L B y e θ' := by
  obtain ⟨fr, h1, h2, h3, h4, h5⟩ := hθ
  exact ⟨fr, h1, h2, h3, h4, fun b hb => h b hb ▸ h5 b hb⟩
theorem thetaInFamilies_iff (hol : HolInFamilies Xo ty D' u ex) (h0 : ∀ P, IsPeriod D' ty P → ex P 0 = 1) :
    ThetaInFamilies Xo ty D' u ex ↔
    ∀ (m : ℕ) (B : Set (Fin m → ℂ)) (P : (Fin m → ℂ) → (D'.La →+ (Fin g → ℂ)))
      (bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] D'.La) (sgn : ℤˣ) (h τ : (Fin m → ℂ) → Matrix (Fin g) (Fin g) ℂ),
      IsOpen B → IsPreconnected B → IsHolPeriods D' ty B P →
      (∀ a b, D'.EF (bas a) (bas b) = sgn * omegaStd a b) →
      (∀ b ∈ B, ((τ b).map Complex.im).PosDef ∧ ∀ k,
        (h b).mulVec (P b (bas (Pi.single (.inl k) 1))) = Pi.single k 1 ∧
        (h b).mulVec (P b (bas (Pi.single (.inr k) 1))) = (τ b).mulVec (Pi.single k 1)) →
      ∃ c₁ c₂ : Fin g → ℂ, (∀ k, c₁ k = 0 ∨ c₁ k = 1 / 2) ∧ (∀ k, c₂ k = 0 ∨ c₂ k = 1 / 2) ∧
        Tor.IsThetaFrame Xo.univ.t.PP B (fun b => u (P b)) (fun b z => (ex (P b) z).left)
          (fun b z => thetaChar (τ b) c₁ c₂ ((h b).mulVec z)) := by
  constructor
  · intro hθ m B P bas sgn h τ hB hc hP hbas hτ
    rcases B.eq_empty_or_nonempty with rfl | ⟨b₀, hb₀⟩
    · exact ⟨0, 0, fun _ => .inl rfl, fun _ => .inl rfl, fun _ _ => 0, fun _ => differentiableOn_const _,
        fun _ _ _ h => h.elim, fun _ _ _ _ h => h.elim, fun _ _ h => h.elim, fun _ h => h.elim⟩
    have hs : IsSympBasis D' ((swapHalves g).trans bas) := fun a b =>
      (EF_eq_neg hbas (hP.1 b₀ hb₀) (hτ b₀ hb₀).1 (hτ b₀ hb₀).2 _ _).trans (neg_eq_iff_eq_neg.2 (omegaStd_swap a b))
    obtain ⟨a, c, ha, hc', H'⟩ := (hθ _ hs).2 m B P hB hc ((isHolPeriods_iff ..).1 hP)
    refine ⟨a, c, ha, hc', isThetaFrame_congr (fun b hb => ?_) ((isThetaFamily_iff ..).1 H').2.2⟩
    obtain ⟨-, e1, e2⟩ := (cols_swap_iff ((swapHalves g).trans bas) (P b) (h b) (τ b)).1 fun k => by
      simpa only [LinearEquiv.trans_apply, swap_inl, swap_inr] using (hτ b hb).2 k
    rw [e1, e2]
  · intro hθ bas hs
    refine ⟨fun P hP => siegel hs ((isPeriod_iff ..).2 hP), fun m B P hB hc hP => ?_⟩
    have hP' := (isHolPeriods_iff ..).2 hP
    obtain ⟨a, c, ha, hc', H'⟩ := hθ m B P ((swapHalves g).trans bas) (-1) (fun b => (perF bas (P b))⁻¹)
      (fun b => perTau bas (P b)) hB hc hP' (fun a b => by simpa using EF_swap hs a b) fun b hb =>
        ⟨(siegel hs (hP'.1 b hb)).2.2, (cols_swap_iff ..).2 ⟨(siegel hs (hP'.1 b hb)).1, rfl, rfl⟩⟩
    refine ⟨a, c, ha, hc', (isThetaFamily_iff ..).2 ⟨(hol m B P hB hP).2, fun b hb => ?_, H'⟩⟩
    rw [h0 _ (hP'.1 b hb), Hom.one_def, Over.comp_left, Over.toUnit_left]
    rfl
end Piece
section Main
variable {D : Datum H} {l : Level H} {Xo : Moduli D l} {σ : KA l →+* ℂ} {g : ℕ} {ty : Fin g → (E →+* ℂ)}
def familyUnifOfPieces {n : ℕ} (hn : 0 < n) {Di : Fin n → Datum H} {mk : ∀ i, D.La →ₗ[𝓞 E] (Di i).La}
    {u : ∀ i, ((Di i).La →+ (Fin g → ℂ)) → (Sp ℂ ⟶ Xo.X)}
    {ex : ∀ (i) (P : (Di i).La →+ (Fin g → ℂ)), (Fin g → ℂ) → (Over.mk (u i P) ⟶ univG Xo)}
    (hp : ∀ i, IsPiece Xo σ ty (Di i) (u i) (ex i) (mk i))
    (hd : ∀ i j P P', IsPeriodMap (Di i) ty P → IsPeriodMap (Di j) ty P' → u i P = u j P' → i = j)
    (ho : ∀ y : Sp ℂ ⟶ Xo.X, y ≫ Xo.s = spMap σ → ∃ i P, IsPeriodMap (Di i) ty P ∧ u i P = y) :
    FamilyUnif Xo σ ty :=
  have hF := fun i P (hP : IsPeriod (Di i) ty P) => (hp i).2.2.2.1 P ((isPeriod_iff ..).1 hP)
  have h0 : ∀ i P, IsPeriod (Di i) ty P → ex i P 0 = 1 := fun i P hP =>
    ((hF i P hP).2.1.2.2.1 0).2 ⟨0, (map_zero P).symm⟩
  { n := n, n_pos := hn, Di := Di, sig := fun i => ⟨(hp i).1, (hp i).2.1⟩, t := mk
    t_inj := fun i => (hp i).2.2.1.1
    t_surj := fun i => (hp i).2.2.1.2.1
    u := u, ex := ex
    over_σ := fun i P hP => (hF i P hP).1
    ex_add := fun i P hP => (hF i P hP).2.1.1
    ex_onto := fun i P hP => (hF i P hP).2.1.2.1
    ex_ker := fun i P hP z => ((hF i P hP).2.1.2.2.1 z).trans (exists_congr fun _ => eq_comm)
    ex_lin := fun i P hP => (hF i P hP).2.1.2.2.2.1
    ex_weil := fun i P hP => (hF i P hP).2.1.2.2.2.2.1
    ex_eta := fun i P hP => (hF i P hP).2.1.2.2.2.2.2.2
    ex_etaA := fun i P hP => (hF i P hP).2.1.2.2.2.2.2.1
    onto := by simpa only [isPeriod_iff] using ho
    disj := by simpa only [isPeriod_iff] using hd
    fibre := fun i P P' hP hP' =>
      ((hp i).2.2.2.2.1 P P' ((isPeriod_iff ..).1 hP) ((isPeriod_iff ..).1 hP')).trans (samePoint_iff ..)
    hol := fun i => (holInFamilies_iff ..).1 (hp i).2.2.2.2.2.1
    ex_diff := fun i P hP => (isExpDeriv_iff Xo (isHolTo_ex (hp i).2.2.2.2.2.1 hP) (h0 i P hP)).1 (hF i P hP).2.2
    theta := fun i => (thetaInFamilies_iff (hp i).2.2.2.2.2.1 (h0 i)).1 (hp i).2.2.2.2.2.2.2
    lift := fun m B y hB hy hol b₀ hb₀ => by
      obtain ⟨i, P₀, hP₀, hu⟩ := ho (y b₀) (hy b₀ hb₀)
      obtain ⟨B', P, h1, h2, h3, h4, -, h5⟩ := (hp i).2.2.2.2.2.2.1 m B y hB
        ⟨hy, (isHolTo_iff_of_isOpen hB y).1 hol⟩ b₀ hb₀ P₀ hP₀ hu
      exact ⟨B', i, P, h1, h2, h3, (isHolPeriods_iff ..).2 h4, h5⟩ }
end Main
end GlobalTheory.UnifCompare


