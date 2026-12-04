-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.NForm.nform
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T13:33:38.908585+00:00
-- url     : https://prove2.me/submissions/0b27852a-653c-4a43-a687-226be483e729

import Mathlib
import Definitions.hex_8a.hex_fe.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsThetaMeanSquareNorm
import Definitions.hex_92.hex_de.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_ZhangDimensionPushDownGrassmannianHeightBounds
import Definitions.hex_f7.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_KernelsLattice
import Definitions.hex_45.hex_76.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_StatementsBundles
import Definitions.hex_5b.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_KernelsMatrix
import Definitions.hex_8e.hex_ad.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_AssemblyAnalytic
import Definitions.hex_84.hex_90.Def_GroundTheory_HeightsAndTheta_Heights_FactorialBounds_Assembly
import Definitions.hex_72.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_HasSumPolyDerivMulProdAddMatrix
import Definitions.hex_90.hex_12.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsFundamentalDomainMeanNormSqThetaChar
import Definitions.hex_b7.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_IsUnitOfLagrangian
import Definitions.hex_1e.hex_d2.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_CoordSiegel
import Definitions.hex_74.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsSymplecticBasisPrincipalPolarizationStatement
import Definitions.hex_c9.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HermitianFormPeriodMatrixNormalFormStatement
import Definitions.hex_c6.hex_94.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RealPartGramInSymplecticGroupStatement
import Definitions.hex_49.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SemicharacterThetaCharacteristicStatement
import Definitions.hex_d1.hex_da.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ThetaFunctionCanonicalMultiplierStatement
import Definitions.hex_90.hex_01.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ThetaFunctionCanonicalFormStatement
import Definitions.hex_a8.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ThetaNormInPeriodCoordinatesStatement
import Definitions.hex_93.hex_35.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ThetaZeroDivisorJetBoundStatement
import Definitions.hex_e3.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ThetaFunctionEvenBound
import Theorems.hex_05.hex_c1.Thm_GlobalTheory_CompanionTheory_Ar_NForm_periodMatrix_im
import Theorems.hex_ea.hex_18.Thm_GlobalTheory_CompanionTheory_Ar_NForm_periodMatrix_isSymm
import Theorems.hex_e4.hex_f4.Thm_GlobalTheory_CompanionTheory_Ar_NForm_exists_reduced
import Theorems.hex_02.hex_21.Thm_GlobalTheory_CanTh_canTh_ne_zero
import Theorems.hex_70.hex_57.Thm_GlobalTheory_CompanionTheory_Ar_CptOrigin_IsFibreWeight_congr
import Theorems.hex_cb.hex_de.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_IsGrNorm_pos
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_92.hex_9d.Thm_GlobalTheory_IsLatticeEmb_extend_apply
import Theorems.hex_31.hex_92.Thm_GlobalTheory_SkewModel_hypForm_apply
import Theorems.hex_c8.hex_62.Thm_GlobalTheory_T_semicharacter_theta_characteristic
import Theorems.hex_20.hex_2d.Thm_GlobalTheory_T_theta_function_canonical_form
import Theorems.hex_52.hex_92.Thm_GlobalTheory_T_theta_function_canonical_multiplier
import Theorems.hex_24.hex_6b.Thm_GlobalTheory_T_theta_norm_in_period_coordinates
import Theorems.hex_1e.hex_ad.Thm_GlobalTheory_T_theta_zero_divisor_jet_bound
import Theorems.hex_f4.hex_79.Thm_GlobalTheory_ThetaMean_periodMap_apply
import Theorems.hex_a5.hex_07.Thm_GlobalTheory_ThetaMean_periodMap_bijective
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_10.hex_f8.Thm_GlobalTheory_thetaLevelBasis_apply
import Theorems.hex_f7.hex_04.Thm_GlobalTheory_thetaLevelCharBasis_apply
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_4e.hex_66.Thm_GroundTheory_Global_gaussianSchwartz_apply
import Theorems.hex_35.hex_09.Thm_P2M_GroundTheory_Heights__Heights_BoundedHomogeneousZero_full_ef63a293944f
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_73.hex_cd.Thm_P2M_GroundTheory_Heights__Heights_GaussianSum_full_da70242a602d
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_3f.hex_c8.Thm_P2M_GroundTheory_Heights__Heights_MonomialNormLowerBound_full_cdcb0e9a3e5b
import Theorems.hex_3b.hex_3e.Thm_P2M_GroundTheory_Heights__Heights_PlueckerKernel_full_0e215ab8bdc7
import Theorems.hex_cf.hex_6d.Thm_P2M_GroundTheory_Heights__Heights_PlueckerNormSq_full_625fc931aa02
import Theorems.hex_32.hex_1b.Thm_P2M_GroundTheory_Heights__Heights_PlueckerUnitBound_full_219efb4e39c1
import Theorems.hex_db.hex_56.Thm_P2M_GroundTheory_Heights__Heights_RootsOfUnityDense_full_0509397123d1
import Theorems.hex_fe.hex_e6.Thm_P2M_GroundTheory_Heights__Heights_SlopeParameterChoice_full_e66365b0f0a4
import Theorems.hex_32.hex_69.Thm_P2M_GroundTheory_Heights__Heights_SupOfOrthonormalSum_full_452e380f2703
import Theorems.hex_7f.hex_05.Thm_P2M_GroundTheory_Heights__Heights_SymplBoxVolume_full_124a8834cd01
import Theorems.hex_fc.hex_a6.Thm_P2M_GroundTheory_Heights__Heights_SymplCons_full_24422ee7b88d
import Theorems.hex_88.hex_42.Thm_P2M_GroundTheory_Heights__Heights_SymplDetBound_full_90c2a3da827d
import Theorems.hex_b1.hex_1b.Thm_P2M_GroundTheory_Heights__Heights_SymplDetSchur_full_696d556fa325
import Theorems.hex_d7.hex_f4.Thm_P2M_GroundTheory_Heights__Heights_SymplExtMem_full_263f8d144087
import Theorems.hex_b1.hex_0a.Thm_P2M_GroundTheory_Heights__Heights_SymplExtVecMul_full_cff591dd7f94
import Theorems.hex_5b.hex_d1.Thm_P2M_GroundTheory_Heights__Heights_SymplFirstRow_full_3c1970a9afa2
import Theorems.hex_84.hex_4a.Thm_P2M_GroundTheory_Heights__Heights_SymplGcd_full_0e86f68fd859
import Theorems.hex_a5.hex_42.Thm_P2M_GroundTheory_Heights__Heights_SymplGramMem_full_933b3170e8b8
import Theorems.hex_52.hex_cf.Thm_P2M_GroundTheory_Heights__Heights_SymplMinBound_full_1ce05e53c6bb
import Theorems.hex_94.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_SymplMinExists_full_96dfb1987bd8
import Theorems.hex_23.hex_50.Thm_P2M_GroundTheory_Heights__Heights_SymplMinkowskiBox_full_6220b8e4ff58
import Theorems.hex_0f.hex_75.Thm_P2M_GroundTheory_Heights__Heights_SymplOmegaMem_full_f82f048ef7a1
import Theorems.hex_15.hex_9d.Thm_P2M_GroundTheory_Heights__Heights_SymplOrbit_full_f11e39a0004f
import Theorems.hex_17.hex_0a.Thm_P2M_GroundTheory_Heights__Heights_SymplQuadDiag_full_a047aaed7512
import Theorems.hex_03.hex_5c.Thm_P2M_GroundTheory_Heights__Heights_SymplReduceConj_full_21895c9cef51
import Theorems.hex_8d.hex_88.Thm_P2M_GroundTheory_Heights__Heights_SymplReduceMem_full_4312e29b3093
import Theorems.hex_fa.hex_66.Thm_P2M_GroundTheory_Heights__Heights_SymplReducePosDef_full_38d398850a51
import Theorems.hex_ae.hex_28.Thm_P2M_GroundTheory_Heights__Heights_SymplReduceStep_full_61d22dc2fddd
import Theorems.hex_35.hex_00.Thm_P2M_GroundTheory_Heights__Heights_SymplShortPrim_full_140321f45ec8
import Theorems.hex_f5.hex_ca.Thm_P2M_GroundTheory_Heights__Heights_SymplStep_full_ce4abf6141a5
import Theorems.hex_bb.hex_5f.Thm_P2M_GroundTheory_Heights__Heights_SymplTwoRow_full_8e580cd05bd7
import Theorems.hex_49.hex_a5.Thm_P2M_GroundTheory_Heights__Heights_SymplecticReduction_full_d854ccd98b08
import Theorems.hex_9b.hex_21.Thm_P2M_GroundTheory_Heights__Heights_ThetaBound_full_73403fc592fe
import Theorems.hex_44.hex_ac.Thm_P2M_GroundTheory_Heights__Heights_ThetaMean_full_421522b84ac5
import Theorems.hex_68.hex_61.Thm_P2M_GroundTheory_Heights__Heights_ThirdDifferenceConstant_full_f6296b5c1fce
import Theorems.hex_21.hex_9b.Thm_P2M_GroundTheory_Heights__Heights_TorsionEquidistribution_full_debeaa3e0da5
import Theorems.hex_6d.hex_36.Thm_P2M_ReciprocityTheory_L2DbarEstimates_Y_grow__0127ce8a0150
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_88.hex_6d.Thm_P2M_UpperTheory_Reformulated_B_DYla1_main__4c524b73bdcb
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_b4.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_I2_actE_apply
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_fb.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Y_fn_hom_zero
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
import Theorems.hex_c0.hex_69.Thm_ReciprocityTheory_MultiplicativeHeights_SemiDegIdx_consZero_succ
import Theorems.hex_18.hex_09.Thm_ReciprocityTheory_MultiplicativeHeights_SemiDegIdx_consZero_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.IsLatticeEmb.extend_apply
attribute [local simp] GlobalTheory.SkewModel.hypForm_apply
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
attribute [local simp] GlobalTheory.thetaLevelBasis_apply
attribute [local simp] GlobalTheory.thetaLevelCharBasis_apply
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] GroundTheory.Global.gaussianSchwartz_apply
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.I2.actE_apply
attribute [local simp] ReciprocityTheory.L2DbarEstimates.Y.fn_hom_zero
attribute [local simp] ReciprocityTheory.MultiplicativeHeights.SemiDegIdx.consZero_succ
attribute [local simp] ReciprocityTheory.MultiplicativeHeights.SemiDegIdx.consZero_zero



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights TensorProduct
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Sl
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.NForm
namespace GlobalTheory.CompanionTheory.Ar.NForm
theorem _root_.solution : ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ {S : Scheme.{0}} {G : Over S} [GrpObj G] [IsCommMonObj G] {P : RigLB G} {z : Sp ℂ ⟶ S} {g : ℕ} (a : ArchFrame P z g), 1 ≤ g → (∀ l l' : a.u.Λ, ∃ k : ℤ, (a.herm l l').im = k) → (∀ w : Fin g → ℂ, (∀ l : a.u.Λ, ∃ k : ℤ, (a.herm w l).im = k) → w ∈ a.u.Λ) → (∀ l l' : a.u.Λ, a.χ (l + l') = a.χ l * a.χ l' * Complex.exp (Real.pi * Complex.I * (a.herm l l').im)) → (∀ l : a.u.Λ, a.χ l ^ 2 = 1) → ∀ (θ : (Fin g → ℂ) → ℂ) (b : ℝ), a.IsTheta 1 θ → a.IsThetaMeanSquareNorm θ b → ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ √(2 * g) ∧ (∀ w, a.nrm 1 θ w ≤ b * Real.exp (g * Real.log (1 + 1 / ρ) + C₀ * g * Real.log (2 * g))) ∧ ∀ᶠ m : ℕ in Filter.atTop, ∀ (Ix : Type) [Fintype Ix] (r : Ix → Fin g → ℂ), (∀ i, (m : ℂ) • r i ∈ a.u.Λ ∧ θ (r i) ≠ 0) → (∀ w : Fin g → ℂ, (m : ℂ) • w ∈ a.u.Λ → θ w ≠ 0 → ∃! i, w - r i ∈ a.u.Λ) → Nonempty Ix ∧ (Fintype.card Ix : ℝ) * (Real.pi / 96 * (ρ ^ 2)⁻¹ - (g * Real.log (1 + 1 / ρ) + C₀ * g * Real.log (2 * g))) ≤ ∑ i, -Real.log (a.nrm 1 θ (r i) / b) := by
  obtain ⟨C, hC, hB⟩ := ThetaBound.full
  refine ⟨C, hC.le, ?_⟩
  intro S G _ _ P z g a hg hint hdual hsc hsq θ b hθ hL2
  haveI : NeZero g := ⟨by omega⟩
  obtain ⟨hH, hpos, hχn, -⟩ := a.ah
  obtain ⟨bs, h, X, Y, ρ, hh, hX, hY, hR, hHh, hcoord, him⟩ :=
    exists_reduced g a.u.Λ a.Hm a.u.discrete a.u.full hH hpos hint hdual
  have hτim : (periodMatrix X Y).map Complex.im = Y := periodMatrix_im X Y
  have hYs : Y.IsSymm := by
    have := hY.isHermitian
    rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at this
  have hτs : (periodMatrix X Y).IsSymm := periodMatrix_isSymm hX hYs
  have hτp : ((periodMatrix X Y).map Complex.im).PosDef := by rw [hτim]; exact hY
  have hhu : IsUnit h := (Matrix.isUnit_iff_isUnit_det h).2 hh
  have hhi : Function.Injective h.mulVec := Matrix.mulVec_injective_iff_isUnit.2 hhu
  have hxy : ∀ m n : Fin g → ℤ, ∃ x : a.u.Λ,
      h.mulVec (x : Fin g → ℂ) = (fun i => (m i : ℂ)) + (periodMatrix X Y).mulVec (fun i => (n i : ℂ)) ∧
      (∀ i, bs.repr x (Sum.inl i) = m i) ∧ (∀ i, bs.repr x (Sum.inr i) = n i) := by
    intro m n
    have hr : ∀ α, bs.repr (bs.equivFun.symm (Sum.elim m n)) α = Sum.elim m n α := fun α => by
      rw [← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply]
    refine ⟨bs.equivFun.symm (Sum.elim m n), ?_, fun i => hr _, fun i => hr _⟩
    rw [hcoord]
    simp only [hr, Sum.elim_inl, Sum.elim_inr]
  have hmem : ∀ lam, lam ∈ a.u.Λ ↔ ∃ m n : Fin g → ℤ,
      h.mulVec lam = (fun i => (m i : ℂ)) + (periodMatrix X Y).mulVec (fun i => (n i : ℂ)) := by
    intro lam
    constructor
    · intro hl
      exact ⟨_, _, hcoord ⟨lam, hl⟩⟩
    · rintro ⟨m, n, e⟩
      obtain ⟨x, hx, -, -⟩ := hxy m n
      have : lam = x := hhi (e.trans hx.symm)
      rw [this]
      exact x.2
  obtain ⟨a₀, c₀, ha₀, hc₀, hχ⟩ := GlobalTheory.T.semicharacter_theta_characteristic g a.u.Λ bs a.χ (fun l l' => by
    have := hsc l l'
    rw [show (a.herm l l').im = _ from him l l'] at this
    exact this) hsq
  obtain ⟨κ, hκ⟩ := GlobalTheory.T.theta_function_canonical_multiplier g (periodMatrix X Y) h a.Hm a₀ c₀ θ hτs hτp hh hHh hθ.1 (fun m n lam hlam w => by
    obtain ⟨x, hx, hxm, hxn⟩ := hxy m n
    obtain rfl : lam = x := hhi (hlam.trans hx.symm)
    have := hθ.2 x w
    rw [pow_one, hχ x] at this
    have e1 : (fun i => bs.repr x (Sum.inl i)) = m := funext hxm
    have e2 : (fun i => bs.repr x (Sum.inr i)) = n := funext hxn
    rw [e1, e2] at this
    exact this)
  have hb2 := GlobalTheory.T.theta_function_canonical_form g (periodMatrix X Y) h a.Hm a₀ c₀ a.u.Λ θ κ b hτs hτp hh ha₀ hc₀ hmem hHh hκ
    (fun l hl => ⟨a.χ ⟨l, hl⟩, hχn _, fun w => by
      have := hθ.2 ⟨l, hl⟩ w
      rw [pow_one] at this
      exact this⟩) hL2.1 hL2.2
  rw [hτim] at hb2
  have hbpos := hL2.1
  have hDpos : (0 : ℝ) < 2 ^ g * Y.det := mul_pos (by positivity) hY.det_pos
  set β : ℝ := ((2 : ℝ) ^ g * Y.det) ^ (-(1 / 4 : ℝ)) with hβ
  have hβpos : 0 < β := Real.rpow_pos_of_pos hDpos _
  have hβ2 : β ^ 2 = (Real.sqrt (2 ^ g * Y.det))⁻¹ := by
    rw [hβ, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hDpos.le, ← Real.rpow_neg hDpos.le]
    norm_num
  have hbκ : b = ‖κ‖ * β := by
    have : b ^ 2 = (‖κ‖ * β) ^ 2 := by rw [mul_pow, hβ2]; exact hb2
    exact (sq_eq_sq₀ hbpos.le (by positivity)).1 this
  have hκpos : 0 < ‖κ‖ := by
    rcases (norm_nonneg κ).eq_or_lt with h0 | h0
    · rw [← h0, zero_mul] at hbκ
      exact absurd hbκ hbpos.ne'
    · exact h0
  have hκ0 : κ ≠ 0 := norm_pos_iff.1 hκpos

  let Hq : (Fin g → ℂ) ≃ₗ[ℝ] (Fin g → ℂ) :=
    (Matrix.toLinearEquiv' h (Matrix.invertibleOfIsUnitDet h hh)).restrictScalars ℝ
  have hHq (w : Fin g → ℂ) : Hq w = h.mulVec w := rfl
  let L : (Fin g ⊕ Fin g → ℝ) ≃ₗ[ℝ] (Fin g → ℂ) :=
    (LinearEquiv.ofBijective (GlobalTheory.ThetaMean.periodMap (periodMatrix X Y))
      (GlobalTheory.ThetaMean.periodMap_bijective hτp)).trans Hq.symm
  have hLap (p) : h.mulVec (L p) = GlobalTheory.ThetaMean.periodMap (periodMatrix X Y) p := by
    rw [← hHq]
    exact Hq.apply_symm_apply _
  have hcoordL : ∀ w, h.mulVec w = (periodMatrix X Y).mulVec (fun i => (L.symm w (Sum.inr i) : ℂ)) +
      (fun i => (L.symm w (Sum.inl i) : ℂ)) := by
    intro w
    have := hLap (L.symm w)
    rw [L.apply_symm_apply, GlobalTheory.ThetaMean.periodMap_apply, add_comm] at this
    exact this
  have hE := GlobalTheory.T.theta_norm_in_period_coordinates g X Y a₀ c₀ h a.Hm θ κ hX hY hHh hκ
  set E : ℝ := g * Real.log (1 + 1 / ρ) + C * g * Real.log (2 * g) with hEdef
  have hhalf : ∀ (t : Fin g → ℝ), (∀ i, t i = 0 ∨ t i = 1 / 2) → ∀ i, ∃ m : ℤ, t i = m / 2 := by
    intro t ht i
    rcases ht i with e | e
    · exact ⟨0, by simp [e]⟩
    · exact ⟨1, by simp [e]⟩
  have hbd := (hB g X Y ρ a₀ c₀ hX hY hR (hhalf a₀ ha₀) (hhalf c₀ hc₀)).2
  let d : (Fin g → ℂ) → ℝ := fun w =>
    Metric.infDist (L.symm w (Sum.inr 0) + a₀ 0) (Set.range ((↑) : ℤ → ℝ))
  have hρ : 0 < ρ := hR.pos
  have hnb : ∀ w, a.nrm 1 θ w ≤ b * Real.exp (-(Real.pi / (2 * ρ ^ 2)) * d w ^ 2 + E) := by
    intro w
    have h1 := hE (fun i => L.symm w (Sum.inr i)) (fun i => L.symm w (Sum.inl i)) w (hcoordL w)
    have h2 := hbd (fun i => L.symm w (Sum.inr i)) (fun i => L.symm w (Sum.inl i))
    have h3 : a.nrm 1 θ w = ‖κ‖ * thetaNorm X Y a₀ c₀ (fun i => L.symm w (Sum.inr i))
        (fun i => L.symm w (Sum.inl i)) := h1
    rw [h3, hbκ, _root_.mul_assoc]
    exact mul_le_mul_of_nonneg_left h2 hκpos.le
  refine ⟨ρ, hρ, Real.le_sqrt_of_sq_le hR.sq_le, fun w => ?_, ?_⟩
  · refine (hnb w).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hbpos.le)
    have : 0 ≤ Real.pi / (2 * ρ ^ 2) * d w ^ 2 := by positivity
    linarith
  have hnz : ∃ w, θ w ≠ 0 := by
    obtain ⟨ζ, hζ⟩ := Function.ne_iff.1 (GlobalTheory.CanTh.canTh_ne_zero (a := a₀) (b := c₀) hτs hτp)
    obtain ⟨w, rfl⟩ := (Matrix.mulVec_surjective_iff_isUnit.2 hhu) ζ
    exact ⟨w, by rw [hκ]; exact mul_ne_zero hκ0 hζ⟩
  have hLint : ∀ p, L p ∈ a.u.Λ ↔ ∃ k : Fin g ⊕ Fin g → ℤ, p = fun α => (k α : ℝ) := by
    intro p
    rw [hmem, hLap]
    constructor
    · rintro ⟨m, n, e⟩
      refine ⟨Sum.elim m n, (GlobalTheory.ThetaMean.periodMap_bijective hτp).1 ?_⟩
      rw [e, GlobalTheory.ThetaMean.periodMap_apply]
      simp
    · rintro ⟨k, rfl⟩
      refine ⟨fun i => k (Sum.inl i), fun i => k (Sum.inr i), ?_⟩
      rw [GlobalTheory.ThetaMean.periodMap_apply]
      simp
  have hinv : ∀ l ∈ a.u.Λ, ∀ w, θ (w + l) = 0 ↔ θ w = 0 := by
    intro l hl w
    have := hθ.2 ⟨l, hl⟩ w
    rw [pow_one] at this
    have hne : a.χ ⟨l, hl⟩ ≠ 0 := fun e => by
      have := hχn ⟨l, hl⟩
      rw [e] at this
      simp at this
    change θ (w + l) = _ at this
    rw [this]
    simp [hne, Complex.exp_ne_zero]
  filter_upwards [GlobalTheory.T.theta_zero_divisor_jet_bound g a.u.Λ θ L (Sum.inr 0) (a₀ 0) hθ.1 hnz hLint hinv (hhalf a₀ ha₀ 0)] with m hm
  intro Ix _ r hr hu
  obtain ⟨hne, hcard⟩ := hm Ix r hr hu
  refine ⟨hne, ?_⟩
  classical
  have hper : ∀ i, Real.pi / (2 * ρ ^ 2) * d (r i) ^ 2 - E ≤ -Real.log (a.nrm 1 θ (r i) / b) := by
    intro i
    have hn0 : 0 < a.nrm 1 θ (r i) := by
      unfold ArchFrame.nrm
      exact mul_pos (norm_pos_iff.2 (hr i).2) (Real.exp_pos _)
    have h1 : a.nrm 1 θ (r i) / b ≤ Real.exp (-(Real.pi / (2 * ρ ^ 2)) * d (r i) ^ 2 + E) := by
      rw [div_le_iff₀ hbpos, mul_comm]
      exact hnb _
    have h2 := (Real.log_le_iff_le_exp (div_pos hn0 hbpos)).2 h1
    linarith
  let A : Finset Ix := Finset.univ.filter fun i => (1 / 4 : ℝ) ≤ d (r i)
  have hA : {i | (1 / 4 : ℝ) ≤ Metric.infDist (L.symm (r i) (Sum.inr 0) + a₀ 0) (Set.range ((↑) : ℤ → ℝ))}.ncard = A.card := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext i
    simp [A, d]
  rw [hA] at hcard
  have hsum : (A.card : ℝ) / 16 ≤ ∑ i, d (r i) ^ 2 := by
    calc (A.card : ℝ) / 16 = ∑ i ∈ A, (1 / 16 : ℝ) := by simp; ring
      _ ≤ ∑ i ∈ A, d (r i) ^ 2 := Finset.sum_le_sum fun i hi => by
          have : (1 / 4 : ℝ) ≤ d (r i) := (Finset.mem_filter.1 hi).2
          nlinarith
      _ ≤ ∑ i, d (r i) ^ 2 := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun i _ _ => sq_nonneg _
  have hcard' : (Fintype.card Ix : ℝ) ≤ 3 * A.card := by exact_mod_cast hcard
  have hq : 0 < Real.pi / (2 * ρ ^ 2) := by positivity
  calc (Fintype.card Ix : ℝ) * (Real.pi / 96 * (ρ ^ 2)⁻¹ - E)
      = Real.pi / (2 * ρ ^ 2) * ((Fintype.card Ix : ℝ) / 48) - Fintype.card Ix * E := by
        field_simp
        ring
    _ ≤ Real.pi / (2 * ρ ^ 2) * (∑ i, d (r i) ^ 2) - Fintype.card Ix * E := by
        have : (Fintype.card Ix : ℝ) / 48 ≤ ∑ i, d (r i) ^ 2 := by linarith
        nlinarith
    _ = ∑ i, (Real.pi / (2 * ρ ^ 2) * d (r i) ^ 2 - E) := by
        rw [Finset.sum_sub_distrib, Finset.mul_sum]
        simp
    _ ≤ ∑ i, -Real.log (a.nrm 1 θ (r i) / b) := Finset.sum_le_sum fun i _ => hper i
end GlobalTheory.CompanionTheory.Ar.NForm
