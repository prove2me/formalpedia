-- Prove2me | Definitions.hex_eb.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TotalEqCurve
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TotalEqCurve
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T06:40:55.286811+00:00
-- url     : https://prove2.me/theorems/ebda2bc7-c618-5d6a-9c9a-bffca1ffb2bc
-- title:
--   Total Eq Curve
-- statement:
--   Definitions and structural lemmas for Total Eq Curve, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TotalEqCurve.lean

import Mathlib
import Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsFlagBundleRankOne
import Definitions.hex_a5.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TotalEqOfNonneg
import Definitions.hex_92.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BcDensEqOfGram
import Definitions.hex_ab.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NontrivialIsomClassInt
import Definitions.hex_c4.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsBlockOrderedSumEquivTrueIndex
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_fb.hex_3b.Thm_Formalism_HermitianLattices_CumulantEstimateDefs_CumulantEstimates_total
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_dc.hex_a9.Thm_GlobalTheory_AdaptedPeriods_exists_adapted
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_a7.hex_5b.Thm_GlobalTheory_ArcPull_IsFibreIso_base
import Theorems.hex_3b.hex_c9.Thm_GlobalTheory_CurveDens_IsCosSq_symm
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_9f.hex_05.Thm_GlobalTheory_DivisibleUnits_target
import Theorems.hex_c1.hex_21.Thm_GlobalTheory_FibreFlat_FlatOver_source
import Theorems.hex_f9.hex_9d.Thm_GlobalTheory_FibreFlat_FlatOver_target
import Theorems.hex_a7.hex_fa.Thm_GlobalTheory_FinEt_IsSplitOfRank_succ
import Theorems.hex_a3.hex_21.Thm_GlobalTheory_FiniteCoh_pi
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt
import Theorems.hex_a3.hex_58.Thm_GlobalTheory_FormalPoint_HasCoords_succ
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_f2.hex_81.Thm_GlobalTheory_GradedPieces_Diag_symm
import Theorems.hex_98.hex_ed.Thm_GlobalTheory_IndefiniteRowSideFullHecke_FockOrthogonalDecomposition_KfinTied_some
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_db.hex_cb.Thm_GlobalTheory_IsSymplecticBasis_exists_adapted
import Theorems.hex_22.hex_14.Thm_GlobalTheory_KS_InvHom_pull
import Theorems.hex_f0.hex_e0.Thm_GlobalTheory_KerPow_HasGen_comb
import Theorems.hex_82.hex_66.Thm_GlobalTheory_KerPow_LocGen_comb
import Theorems.hex_ea.hex_20.Thm_GlobalTheory_KeyVia_Via_comb
import Theorems.hex_d3.hex_f3.Thm_GlobalTheory_LiftsToDetOne_adjugate
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_cc.hex_19.Thm_GlobalTheory_LocalQuad_HermClass_Congr_submatrix
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_c7.hex_b9.Thm_GlobalTheory_ModFam_IsLev_pull
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_cd.hex_43.Thm_GlobalTheory_NatMulMemUnitaryExistence_target
import Theorems.hex_7e.hex_56.Thm_GlobalTheory_PairingLevels_Rep_theta
import Theorems.hex_ea.hex_69.Thm_GlobalTheory_PointOfFrames_exists_adapted
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_72.hex_b1.Thm_GlobalTheory_RigidGeneric_Agr_comb
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_72.hex_70.Thm_GlobalTheory_RigidGeneric_Pulls_comb
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_bd.hex_1d.Thm_GlobalTheory_SS_FrobSub_Raises_pull
import Theorems.hex_ea.hex_39.Thm_GlobalTheory_SS_Smoothening_Cov_single
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_05.hex_23.Thm_GlobalTheory_ThetaTranslate_IsPhiTranslate_lin
import Theorems.hex_45.hex_d7.Thm_GlobalTheory_ThickIso_Rel_succ
import Theorems.hex_90.hex_26.Thm_GlobalTheory_TorsionLift_Im_pull
import Theorems.hex_e0.hex_ee.Thm_GlobalTheory_TorsionLift_Tp_pull
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_ec.hex_60.Thm_GlobalTheory_UT_CoefVal_HV_le
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
import Theorems.hex_d8.hex_58.Thm_GlobalTheory_UU_RedOnto_Coords_succ
import Theorems.hex_d4.hex_a1.Thm_GlobalTheory_VB_IsFrame_isVB
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_fe.hex_7d.Thm_GlobalTheory_ZH_GradedCharts_exists_adapted
import Theorems.hex_1a.hex_f9.Thm_GlobalTheory_ZJ_TestNorm_IsLift_base
import Theorems.hex_2b.hex_a4.Thm_GlobalTheory_ZJ_TestNorm_IsLift_theta
import Theorems.hex_4e.hex_c0.Thm_P2M_GlobalTheory_ShFam_Descent_Comparison__comb_d2b71234ad24
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_92.hex_2d.Thm_P2M_GlobalTheory_exists_baseChange_injective_of_dense__4624a04d1828
import Theorems.hex_84.hex_07.Thm_P2M_GlobalTheory_exists_baseChange_surjective_of_dense__a932f7bbd364
import Theorems.hex_ee.hex_18.Thm_P2M_GlobalTheory_exists_etale_lift_of_etale__a24e3223580a
import Theorems.hex_25.hex_b4.Thm_P2M_GlobalTheory_exists_etale_lift_of_isSeparable__dcb8f7dde308
import Theorems.hex_b7.hex_f0.Thm_P2M_GlobalTheory_exists_free_tensor_of_isUnit__5f2cbf569555
import Theorems.hex_64.hex_cf.Thm_P2M_GlobalTheory_exists_pow_smul_mem_range_of_surjective_baseChange__8fa7102229f8
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_53.hex_30.Thm_P2M_GlobalTheory_generic_freeness__a4725f454720
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_6d.hex_36.Thm_P2M_ReciprocityTheory_L2DbarEstimates_Y_grow__0127ce8a0150
import Theorems.hex_33.hex_45.Thm_P2M_UpperTheory_Reformulated_B_CommonMajorizingLattice_majLattice_common__06b6d465f20d
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_74.hex_a5.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux11__5b656cfe231c
import Theorems.hex_41.hex_2a.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux12__47cd1097fb73
import Theorems.hex_77.hex_58.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux1__46bcffb5dcdc
import Theorems.hex_d7.hex_9d.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux2__390a7bbeff16
import Theorems.hex_ef.hex_74.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux3__73b85d5b6fef
import Theorems.hex_5a.hex_a6.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_laurent_T_neg_one_mul_T_one__cb89f582ff5e
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_e1.hex_2e.Thm_ReciprocityTheory_ChartRestriction_G_T0_Data_fib
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re
import Theorems.hex_2e.hex_d4.Thm_ReciprocityTheory_L2DbarEstimates_F_dens
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_57.hex_6b.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_gram

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Set Filter Topology MeasureTheory Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Points GlobalTheory.CxPts GlobalTheory.VB GlobalTheory.HermFrame GlobalTheory.ArInt
open GlobalTheory.VBExt (AdaptedChart)
open GlobalTheory.FlagFibre (Low uni dens)
open ReciprocityTheory.L2DbarEstimates (V cHess)
open scoped ContDiff ComplexOrder
namespace GlobalTheory.MixDens
variable {k : Type} [CommRing k] {X : Scheme.{0}} {p : X ⟶ Sp k} {σ : k →+* ℂ} {D d : ℕ}
def part (ρ : AlgChart p σ D → CxPts p σ → ℝ) : Measure (CxPts p σ) :=
  ChartGlue.glueMeas (fun c : AlgChart p σ D => c.e) fun c y => ENNReal.ofReal (ρ c y)
def IsDens (ρ : AlgChart p σ D → CxPts p σ → ℝ) : Prop :=
  (∀ (c c' : AlgChart p σ D) (y : CxPts p σ), y ∈ c.e.source → y ∈ c'.e.source →
    ρ c y = ‖ChartGlue.transDet c.e c'.e y‖ ^ 2 * ρ c' y) ∧
  ∀ c : AlgChart p σ D, ContinuousOn (fun v => ρ c (c.e.symm v)) c.e.target
def total (ρ : AlgChart p σ D → CxPts p σ → ℝ) : ℝ :=
  (part ρ univ).toReal - (part (fun c y => -ρ c y) univ).toReal
variable {ρ ρ' : AlgChart p σ D → CxPts p σ → ℝ}
def transMat (c c' : AlgChart p σ D) (y : CxPts p σ) : Matrix (Fin D) (Fin D) ℂ :=
  Matrix.of fun a b => fderiv ℂ (c'.e ∘ c.e.symm) (c.e y) (EuclideanSpace.single b 1) a
def IsForm (M : AlgChart p σ D → CxPts p σ → Matrix (Fin D) (Fin D) ℂ) : Prop :=
  (∀ (c c' : AlgChart p σ D) (y : CxPts p σ), y ∈ c.e.source → y ∈ c'.e.source →
    M c y = chg (transMat c c' y) (M c' y)) ∧
  (∀ c : AlgChart p σ D, ContinuousOn (fun v => M c (c.e.symm v)) c.e.target) ∧
  ∀ c : AlgChart p σ D, ∀ y ∈ c.e.source, (M c y).IsHermitian
def formMat (α : V D → V D → ℂ) : Matrix (Fin D) (Fin D) ℂ :=
  Matrix.of fun j l => α (EuclideanSpace.single j 1) (EuclideanSpace.single l 1) / kappa
def mix (d : ℕ) (A M : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) : ℝ :=
  d.factorial / Real.pi ^ (d + 1) * (A.adjugate * M).trace.re
variable {A M M' J : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ}
def chernMat {B : LB X} (φ : Weight p σ B) (c : AlgChart p σ D) (y : CxPts p σ) : Matrix (Fin D) (Fin D) ℂ :=
  c.hess φ (pick φ.isLB y) y
def bcMat {S : ShortComplex X.Modules} {r s : ℕ} (h : Met p σ S.X₂ (r + s)) (hS : S.ShortExact)
    (h₁ : IsVB S.X₁ r) (h₃ : IsVB S.X₃ s) (c : AlgChart p σ D) (y : CxPts p σ) : Matrix (Fin D) (Fin D) ℂ :=
  formMat (h.bcForm (Met.exists_adapted hS h₁ h₃ y).choose c y)
section Flag
variable {E : X.Modules} {r : ℕ} (h : VMetric p E r) (fl : Vert.Flag E r)
def flagMat (σ : k →+* ℂ) (c : AlgChart p σ D) (y : CxPts p σ) : Matrix (Fin D) (Fin D) ℂ :=
  ∑ i, bcMat ((h.stepMet fl i).met σ) (VMetric.stepSeq_shortExact fl i) (fl.isVB i.castSucc) (fl.isVB_gr i) c y
def flagDens (N : HermLB p) (d : ℕ) (σ : k →+* ℂ) (c : AlgChart p σ (d + 1)) (y : CxPts p σ) : ℝ :=
  mix d (chernMat (N.φ σ) c y) (flagMat h fl σ c y)
def bcPair (N : HermLB p) (d : ℕ) : ℝ := ∑ᶠ σ, total (flagDens h fl N d σ)
end Flag
def Compare [IsIntegral X] {E : X.Modules} {r : ℕ} {h : VMetric p E r} (H : h.IsCInf) (d : ℕ) (fl fl' : Vert.Flag E r) :
    Prop :=
  ∀ (κ : Type) [Fintype κ] (L : κ → HermLB p) (Φ : MvPolynomial κ ℝ →ₗ[ℝ] ℝ), IsArFun L (d + 1) Φ →
    ∀ x x' : Fin r → κ, (∀ i, (L (x i)).Isometric (VMetric.grLB fl i H)) →
      (∀ i, (L (x' i)).Isometric (VMetric.grLB fl' i H)) → ∀ n : κ → ℤ,
        Φ ((∑ i, MvPolynomial.X (x i) ^ 2 - ∑ i, MvPolynomial.X (x' i) ^ 2) * lin (fun j => (n j : ℝ)) ^ d) =
          bcPair h fl (comb L n) d - bcPair h fl' (comb L n) d
section Cell
variable {ι : Type} [Fintype ι] {r : ι → ℕ} (e : Fin (d + 1) ≃ Option (Σ a, Low (r a)))
def base (v : V (d + 1)) : V 1 := EuclideanSpace.single 0 (v (e.symm none))
def fib (v : V (d + 1)) (a : ι) : Low (r a) → ℂ := fun s => v (e.symm (some ⟨a, s⟩))
def pt (z : V 1) (n : ∀ a, Low (r a) → ℂ) : V (d + 1) :=
  WithLp.toLp 2 fun j => (e j).elim (z 0) fun s => n s.1 s.2
def emb {m : ℕ} (i : Fin m) : Fin i ⊕ Fin 1 → Fin m := Sum.elim (Fin.castLE i.isLt.le) fun _ => i
def stepGram (G : ∀ a, V 1 → Matrix (Fin (r a)) (Fin (r a)) ℂ) (a : ι) (i : Fin (r a)) (v : V (d + 1)) :
    Matrix (Fin i ⊕ Fin 1) (Fin i ⊕ Fin 1) ℂ :=
  (chg (uni (fib e v a)) (G a (base e v))).submatrix (emb i) (emb i)
def rootWt (G : ∀ a, V 1 → Matrix (Fin (r a)) (Fin (r a)) ℂ) (z : Σ a, Fin (r a)) (v : V (d + 1)) : ℝ :=
  -Real.log (quotGram (stepGram e G z.1 z.2 v)).det.re
open Classical in

def rootDiag (θ : (Σ a, Fin (r a)) → ℝ) (z : Σ a, Fin (r a)) (s : Option (Σ a, Low (r a))) : ℝ :=
  s.elim (θ z) fun t => (if z = ⟨t.1, t.2.1.1⟩ then 1 else 0) - if z = ⟨t.1, t.2.1.2⟩ then 1 else 0
open Classical in

def bcDiag (a : ι) (s : Option (Σ a, Low (r a))) : ℝ := s.elim 0 fun t => if t.1 = a then 1 else 0
def baseDiag (s : Option (Σ a, Low (r a))) : ℝ := s.elim 1 fun _ => 0
def vdm (r : ι → ℕ) : MvPolynomial (Σ a, Fin (r a)) ℝ :=
  ∏ a, ∏ i : Fin (r a), ∏ i' ∈ Finset.Ioi i,
    (MvPolynomial.X (⟨a, i'⟩ : Σ a, Fin (r a)) - MvPolynomial.X ⟨a, i⟩)
variable {m : ℕ}
def jacDens (G : Matrix (Fin m) (Fin m) ℂ) (n : Low m → ℂ) : ℝ := dens Gᵀ n * G.det.re ^ (m - 1)
def logMinorDer (G K : Matrix (Fin m) (Fin m) ℂ) (n : Low m → ℂ) (j : Fin (m + 1)) : ℝ :=
  (((chg (uni n) G).submatrix (Fin.castLE (Nat.le_of_lt_succ j.isLt)) (Fin.castLE (Nat.le_of_lt_succ j.isLt)))⁻¹ *
    (chg (uni n) K).submatrix (Fin.castLE (Nat.le_of_lt_succ j.isLt)) (Fin.castLE (Nat.le_of_lt_succ j.isLt))).trace.re
def theta (G K : Matrix (Fin m) (Fin m) ℂ) (n : Low m → ℂ) (i : Fin m) : ℝ :=
  logMinorDer G K n i.castSucc - logMinorDer G K n i.succ
variable {B Y : Scheme.{0}} {q : B ⟶ Sp k} {p : Y ⟶ Sp k} (π : Y ⟶ B) (w : π ≫ q = p)
def IsCell (c : AlgChart q σ 1) (c' : AlgChart p σ (d + 1)) : Prop :=
  c'.e.source = PtsOver.map π w (spMap σ) ⁻¹' c.e.source ∩ ptsIn p σ c'.U ∧
    c'.e.target = {v | base e v ∈ c.e.target} ∧
    ∀ y ∈ c'.e.source, base e (c'.e y) = c.e (PtsOver.map π w (spMap σ) y)
def IsCellFrame (c' : AlgChart p σ (d + 1)) (a : ι) {E : B.Modules} (h : VMetric q E (r a))
    (fl : Vert.Flag ((Scheme.Modules.pullback π).obj E) (r a)) (cE : Chart E (r a)) : Prop :=
  ∀ i, ∃ ac : AdaptedChart (VMetric.stepSeq fl i) i 1, ∀ y ∈ c'.e.source, y ∈ ptsIn p σ ac.U ∧
    (((h.pull π w).stepMet fl i).met σ).gram ac.frame y =
      (chg (uni (fib e (c'.e y) a)) ((h.met σ).G cE (PtsOver.map π w (spMap σ) y))).submatrix (emb i) (emb i)
end Cell
end GlobalTheory.MixDens


