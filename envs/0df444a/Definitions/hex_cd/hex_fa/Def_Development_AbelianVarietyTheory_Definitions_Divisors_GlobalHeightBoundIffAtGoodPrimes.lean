-- Prove2me | Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlobalHeightBoundIffAtGoodPrimes
-- name    : Development_AbelianVarietyTheory_Definitions_Divisors_GlobalHeightBoundIffAtGoodPrimes
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T17:59:45.503129+00:00
-- url     : https://prove2.me/theorems/cdfa8381-c718-5388-8002-9ea159151e88
-- title:
--   Global Height Bound Iff At Good Primes
-- statement:
--   Definitions and structural lemmas for Global Height Bound Iff At Good Primes, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/GlobalHeightBoundIffAtGoodPrimes.lean

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_34.hex_8a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AdmissibleRepresentationFactorisation
import Definitions.hex_08.hex_b1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToIThCapDegOfAddNsmulDivP
import Definitions.hex_ad.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsFrobGBaseChange
import Definitions.hex_c9.hex_08.Def_Formalism_SharpRestriction_Divisibility_LatticeTransfer
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_85.hex_7f.Thm_GlobalTheory_Adelic_LinSys_comp_str
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_comp
import Theorems.hex_9b.hex_a3.Thm_GlobalTheory_CubeLift_Cub_step
import Theorems.hex_50.hex_22.Thm_GlobalTheory_DedekindExt_Agree_comp
import Theorems.hex_b3.hex_d5.Thm_GlobalTheory_Degen_FormalEmb_Rel_comp
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_3a.hex_b0.Thm_GlobalTheory_Ex_RealAt_comp
import Theorems.hex_28.hex_c8.Thm_GlobalTheory_FamRep_IsTM_comp
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_a7.hex_09.Thm_GlobalTheory_FormalPoint_HasCoords_comp
import Theorems.hex_cf.hex_b9.Thm_GlobalTheory_FormalValue_HasCoords_comp
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_01.hex_78.Thm_GlobalTheory_FrameFinite_Det_comp
import Theorems.hex_e9.hex_d2.Thm_GlobalTheory_GenSystem_Rel_comp
import Theorems.hex_fe.hex_78.Thm_GlobalTheory_GenericFreeness_QuotientsFreeAway_step
import Theorems.hex_f2.hex_81.Thm_GlobalTheory_GradedPieces_Diag_symm
import Theorems.hex_10.hex_94.Thm_GlobalTheory_HTLat_OmegaRank_Corr_comp
import Theorems.hex_84.hex_95.Thm_GlobalTheory_HolHom_HolAt_comp
import Theorems.hex_25.hex_f7.Thm_GlobalTheory_HolHom_IsDerivAt_comp
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_d4.hex_fc.Thm_GlobalTheory_IsAlgebraicIn_comp
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_e0.hex_3d.Thm_GlobalTheory_IsRigFrame_comp
import Theorems.hex_e1.hex_6e.Thm_GlobalTheory_KTrivSpread_TrivAlong_comp
import Theorems.hex_e2.hex_15.Thm_GlobalTheory_LevQuot_SemiTwist_comp
import Theorems.hex_25.hex_17.Thm_GlobalTheory_LevelTheta_Above_comp
import Theorems.hex_f2.hex_97.Thm_GlobalTheory_LocLift_IsExp_comp
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_f3.hex_a9.Thm_GlobalTheory_MapToProj_Propor_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_6d.hex_47.Thm_GlobalTheory_MoveCalc_Carry_comp
import Theorems.hex_ed.hex_b0.Thm_GlobalTheory_PerfectPairing_Val_comp
import Theorems.hex_b7.hex_e8.Thm_GlobalTheory_PolFan_IsCone_comp
import Theorems.hex_93.hex_6e.Thm_GlobalTheory_PolFan_IsFine_comp
import Theorems.hex_ea.hex_24.Thm_GlobalTheory_PolSpread_Spreads_step
import Theorems.hex_53.hex_87.Thm_GlobalTheory_PowUnif_IsHolFamily_comp
import Theorems.hex_f3.hex_ce.Thm_GlobalTheory_ProjBlowup_Proportional_comp
import Theorems.hex_b3.hex_5d.Thm_GlobalTheory_Published_ArCalc_arMix
import Theorems.hex_4f.hex_7f.Thm_GlobalTheory_PureType_IsHomFamily_comp
import Theorems.hex_55.hex_91.Thm_GlobalTheory_RelExp_HolAt_comp
import Theorems.hex_cf.hex_35.Thm_GlobalTheory_RepUniq_Frame_comp
import Theorems.hex_6d.hex_ab.Thm_GlobalTheory_RepUniq_Same_comp
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_1f.hex_25.Thm_GlobalTheory_RigidGeneric_Pulls_comp
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_a8.hex_d7.Thm_GlobalTheory_SS_FrobLB_Fix_comp
import Theorems.hex_ae.hex_dc.Thm_GlobalTheory_SS_FrobSub_Raises_comp
import Theorems.hex_ad.hex_0d.Thm_GlobalTheory_SS_Slope_step
import Theorems.hex_97.hex_b5.Thm_GlobalTheory_SS_Translates_Ext_comp
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_e4.hex_94.Thm_GlobalTheory_SerreTorsion_step
import Theorems.hex_e9.hex_95.Thm_GlobalTheory_ShFam_Descent_BM_comp
import Theorems.hex_d6.hex_33.Thm_GlobalTheory_ShFam_Pad_GenId_Bdd_symm
import Theorems.hex_8f.hex_29.Thm_GlobalTheory_ShFam_Pad_Pull_Tri_comp
import Theorems.hex_13.hex_b3.Thm_GlobalTheory_ShFam_Pad_Pull_Tri_symm
import Theorems.hex_65.hex_09.Thm_GlobalTheory_SimLift_step
import Theorems.hex_c5.hex_cf.Thm_GlobalTheory_SpecialTorsion_Killed_comp
import Theorems.hex_18.hex_14.Thm_GlobalTheory_Specialise_Specializes_comp
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_85.hex_b3.Thm_GlobalTheory_TUniq_Compat_comp
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_6f.hex_f9.Thm_GlobalTheory_ThetaAffineGlue_IsMap_comp
import Theorems.hex_7b.hex_0a.Thm_GlobalTheory_ThetaCocycle_PullsBack_comp
import Theorems.hex_d2.hex_11.Thm_GlobalTheory_ThetaSpecialise_IsPull_comp
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_96.hex_c1.Thm_GlobalTheory_TrivSubscheme_LocTrivOver_comp
import Theorems.hex_b3.hex_33.Thm_GlobalTheory_TrivSubscheme_TrivOver_comp
import Theorems.hex_39.hex_a4.Thm_GlobalTheory_UT_SymFrame_GRep_out
import Theorems.hex_29.hex_d1.Thm_GlobalTheory_UU_BoxSec_Rep_out
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_0d.hex_0b.Thm_GlobalTheory_UU_RedOnto_Coords_comp
import Theorems.hex_21.hex_61.Thm_GlobalTheory_Unif_PolyStep_Rel_comp
import Theorems.hex_66.hex_3a.Thm_GlobalTheory_VB_IsCohSub_comp
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_35.hex_d4.Thm_GlobalTheory_WeightGen_HasGen_iso
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_d6.hex_62.Thm_GlobalTheory_ZJ_KerSubgroup_Rel_comp
import Theorems.hex_75.hex_4e.Thm_GlobalTheory_ZM_Amp_comp_str
import Theorems.hex_4f.hex_ed.Thm_GlobalTheory_ZM_NearBuild_FibData_comp
import Theorems.hex_0c.hex_17.Thm_GlobalTheory_ZM_TMap_comp
import Theorems.hex_06.hex_95.Thm_GlobalTheory_ZM_UnivProp_TBy_comp
import Theorems.hex_00.hex_3e.Thm_GlobalTheory_ZV_ActsBy_comp
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_e1.hex_c4.Thm_ReciprocityTheory_L2DbarEstimates_I_cov
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_cb.hex_e4.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_ck
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open CategoryTheory Limits AlgebraicGeometry IsLocalRing MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.DegreeFormula Formalism.MainNotions.LatticeTransfer Formalism.MainNotions.WeightThresholdDefs
open GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O
namespace GlobalTheory.MixedLocalChains
section One
variable {D : D7} {p : ℕ} [Fact p.Prime] {N : ℕ} {rk : Emb D p → ℕ} (M : DV.Mdl D p N rk)
def Comm : Prop := ∀ (E E' : M.Z.VDiv) (a : M.Z.Ch), M.Z.capDeg E (M.Z.cD E' * a) = M.Z.capDeg E' (M.Z.cD E * a)
def Cons (rt : Bool × Rt D.what₂.Tau N → M.Z.LB) (chern : MvPolynomial (Rt D.what₂.Tau N) ℝ →ₗ[ℝ] ℝ) : Prop :=
  ∀ G : MvPolynomial (Vm D.what₂.Tau N) ℚ, G.IsWeightedHomogeneous (wt D.what₂.Tau N) (dimFl D.what₂.Tau N) →
    ((M.Z.capDeg M.Z.divP (evC M rt G) : ℚ) : ℝ) / (M.cov : ℝ) = chern (collapse D _ (toR G))
def Local : Prop := ∀ (τ : Emb D p) (k : ℕ), 1 ≤ k → ∀ m : ℕ, m + k = dimFl D.what₂.Tau N + 1 →
  ∀ Q : MvPolynomial M.Z.LB ℚ, Q.IsHomogeneous m →
    chk (M.lie τ) k (evQ _ Q) + chk (M.om τ) k (evQ _ Q) =
      (∑' n : ℕ, ((p : ℝ) ^ ((n + 1) * k))⁻¹ * chDiv (M.lie (phiPow D (n + 1) τ)).x (k - 1) (evQ _ Q)) -
        chDiv (M.lie τ).x (k - 1) (evQ _ Q) / ((p : ℝ) - 1)
def LocalFin (o : ℕ) : Prop := ∀ (τ : Emb D p) (k : ℕ), 1 ≤ k → ∀ Q : M.Z.Ch,
    (1 - ((p : ℝ) ^ (o * k))⁻¹) * (chk (M.lie τ) k Q + chk (M.om τ) k Q + chDiv (M.lie τ).x (k - 1) Q / ((p : ℝ) - 1)) =
      ∑ n ∈ Finset.range o, ((p : ℝ) ^ ((n + 1) * k))⁻¹ * chDiv (M.lie (phiPow D (n + 1) τ)).x (k - 1) Q
end One
def Pin {p : ℕ} [Fact p.Prime] (W : ValuationSubring ℂ) (jc : KW p →+* ℂ) : Prop :=
  ∀ a : KW p, jc a ∈ W ↔ a ∈ (algebraMap (WittVector p (AlgebraicClosure (ZMod p))) (KW p)).range
structure Term {D : D7} (Y : ShimX D.what₂.Tau) (p : ℕ) [Fact p.Prime] {ι : Type} [Fintype ι] (w : ι → ℝ)
    (jc : ι → (KW p →+* ℂ)) (M : ∀ la, DV.Mdl D p Y.N (rkOf (PsiOf D (jc la)) Y.N Y.j))
    (rt : ∀ la, Bool × Rt D.what₂.Tau Y.N → (M la).Z.LB) : Prop where
  sum_w : ∑ la, w la = 1
  lie : ∀ (Sx : Finset ℕ) (R : ℝ) (τ0 : D.what₂.Tau) (τ' : ι → Emb D p), (∀ la, (jc la).comp (τ' la) = tauEmb D τ0) →
    ∀ (i : ∀ la, Fin (rkOf (PsiOf D (jc la)) Y.N Y.j (τ' la))) (i' : Fin Y.N), (∀ la, (i' : ℕ) = i la) →
    ∀ G : MvPolynomial (Vm D.what₂.Tau Y.N) ℚ, G.IsWeightedHomogeneous (wt D.what₂.Tau Y.N) (dimFl D.what₂.Tau Y.N) →
      Y.arMix Sx R p (dRt D.what₂.Tau Y.N (τ0, i') * toR G) = Real.log p * ∑ la, w la *
        ((((M la).Z.capDeg (((M la).lie (τ' la)).Dv (i la)) (evC (M la) (rt la) G) : ℚ) : ℝ) / ((M la).cov : ℝ))
  om : ∀ (Sx : Finset ℕ) (R : ℝ) (τ0 : D.what₂.Tau) (τ' : ι → Emb D p), (∀ la, (jc la).comp (τ' la) = tauEmb D τ0) →
    ∀ (i : ∀ la, Fin (Y.N - rkOf (PsiOf D (jc la)) Y.N Y.j (τ' la))) (i' : Fin Y.N), (∀ la, (i' : ℕ) = Y.j + i la) →
    ∀ G : MvPolynomial (Vm D.what₂.Tau Y.N) ℚ, G.IsWeightedHomogeneous (wt D.what₂.Tau Y.N) (dimFl D.what₂.Tau Y.N) →
      Y.arMix Sx R p (dRt D.what₂.Tau Y.N (τ0, i') * toR G) = Real.log p * ∑ la, w la *
        ((((M la).Z.capDeg (((M la).om (τ' la)).Dv (i la)) (evC (M la) (rt la) G) : ℚ) : ℝ) / ((M la).cov : ℝ))
def Roots {D : D7} {p : ℕ} [Fact p.Prime] {N j : ℕ} (jc : KW p →+* ℂ) (M : DV.Mdl D p N (rkOf (PsiOf D jc) N j))
    (rt : Bool × Rt D.what₂.Tau N → M.Z.LB) : Prop :=
  ∀ (t : D.what₂.Tau) (τ : Emb D p), jc.comp τ = tauEmb D t →
    (∀ (i : Fin (rkOf (PsiOf D jc) N j τ)) (i' : Fin N), (i' : ℕ) = i →
      rt (false, (t, i')) = (M.lie τ).x i ∧ rt (true, (t, i')) = (M.lie τ).x' i) ∧
    ∀ (i : Fin (N - rkOf (PsiOf D jc) N j τ)) (i' : Fin N), (i' : ℕ) = j + i →
      rt (false, (t, i')) = (M.om τ).x i ∧ rt (true, (t, i')) = (M.om τ).x' i
def GlobAt {D : D7} (Y : ShimX D.what₂.Tau) (p : ℕ) : Prop := ∀ (Sx : Finset ℕ) (R : ℝ) (τ : D.what₂.Tau) (k : ℕ), 1 ≤ k →
  ∀ (m : ℕ), m + k = dimFl D.what₂.Tau Y.N + 1 → ∀ Q : MvPolynomial (Vm D.what₂.Tau Y.N) ℝ,
    Q.IsWeightedHomogeneous (wt D.what₂.Tau Y.N) m →
    Y.arMix Sx R p ((tagDR D.what₂.Tau _ (C ((Nat.factorial k : ℝ)⁻¹) * pk D _ τ k) -
          tagHT D.what₂.Tau _ (C ((Nat.factorial k : ℝ)⁻¹) * pk D _ τ k)) * Q) =
      Real.log p * ((∑' n : ℕ, ((p : ℝ) ^ k)⁻¹ ^ (n + 1) *
          Y.chern (chLie Y.j (k - 1) (frobEmb D p (n + 1) (Sum.inl τ)) * collapse D _ Q)) -
        Y.chern (chLie Y.j (k - 1) (Sum.inl τ) * collapse D _ Q) / ((p : ℝ) - 1))
section Pairs
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (p : ℕ) [Fact p.Prime] [CharZero O]
  [CharP (ResidueField O) p] {B : Vert.Model O}
def IsCk {E E' : B.X.Modules} (φ : B.GenIso E E') (r k : ℕ) (f : PicSym B.X →ₗ[ℚ] ℚ) : Prop :=
  ∀ M : Vert.Model.FlagModel φ r, GlobalTheory.IsNormalScheme M.B.X → M.relDim = 0 → ∀ Q : PicSym B.X,
    ck (M.toFPair p) k (picSymPull M.π.f Q) = M.π.fibreDeg 1 * f Q
def ckP {E E' : B.X.Modules} (φ : B.GenIso E E') (r k : ℕ) : PicSym B.X →ₗ[ℚ] ℚ :=
  Classical.epsilon (IsCk p φ r k)
variable (B) in

structure Pres where
  r : ℕ
  E : B.X.Modules
  E' : B.X.Modules
  vb : GlobalTheory.VB.IsVB E r
  vb' : GlobalTheory.VB.IsVB E' r
  ψ : E' ⟶ E
  iso : IsIso (B.genRes.map ψ)
def Pres.mod (P : Pres B) : B.X.Modules := cokernel P.ψ
def Pres.ck (P : Pres B) (k : ℕ) : PicSym B.X →ₗ[ℚ] ℚ := haveI := P.iso; ckP p (Vert.Model.GenIso.ofHom P.ψ) P.r k
def Kills (g : Γ(B.X, ⊤)) (F : B.X.Modules) : Prop := smulHom F g = 0
def IsRootOfP (g : Γ(B.X, ⊤)) (a : ℕ) : Prop := ∃ u : Γ(B.X, ⊤)ˣ, g ^ a = u * (p : Γ(B.X, ⊤))
variable (B) in

def fibI : B.X.IdealSheafData := Scheme.IdealSheafData.ofIdealTop (Ideal.span {(p : Γ(B.X, ⊤))})
def IsFrob (F F' : B.X.Modules) : Prop := ∃ h : (p : Γ((fibI p B).subscheme, ⊤)) = 0,
  Nonempty (F' ≅ (Scheme.Modules.pushforward (fibI p B).subschemeι).obj ((Scheme.Modules.pullback
    (GlobalTheory.SS.FrobField.absFrob _ p 1 Fact.out h ≫ (fibI p B).subschemeι)).obj F))
def IsExt (F₁ F₂ F₃ : B.X.Modules) : Prop := ∃ S : ShortComplex B.X.Modules, S.ShortExact ∧
  Nonempty (S.X₁ ≅ F₁) ∧ Nonempty (S.X₂ ≅ F₂) ∧ Nonempty (S.X₃ ≅ F₃)
variable (B) in

structure Chain {ι : Type} (φ : ι → ι) (o : ℕ) where
  π : Γ(B.X, ⊤)
  g : Γ(B.X, ⊤)
  π_root : IsRootOfP p π (p - 1)
  g_root : IsRootOfP p g p
  lw : ι → Pres B
  wl : ∀ τ, (lw τ).E ⟶ (lw τ).E'
  lw_wl : ∀ τ, (lw τ).ψ ≫ wl τ = smulHom _ π
  oo : ι → Pres B
  q : ℕ → ι → Pres B
  l : ℕ → ℕ → ι → Pres B
  c3 : ∀ τ, IsExt (cokernel (wl τ)) (q 0 τ).mod (oo τ).mod
  step : ∀ n < o, ∀ τ, IsExt (q (n + 1) τ).mod (q n τ).mod (l n 0 τ).mod
  l_frob : ∀ n < o, ∀ i ≤ n, ∀ τ, Kills g (l n i τ).mod ∧ IsFrob p (l n i τ).mod (l n (i + 1) τ).mod
  l_last : ∀ n < o, ∀ τ, Nonempty ((l n (n + 1) τ).mod ≅ cokernel (smulHom (lw (φ^[n + 1] τ)).E' (p : Γ(B.X, ⊤))))
  q_frob : ∀ n < o, ∀ τ, Kills g (q (n + 1) τ).mod ∧ IsFrob p (q (n + 1) τ).mod (q n (φ τ)).mod
def Reads {Z : ITh} {r : ℕ} (F : FPair Z r) (a : Z.Ch → PicSym B.X) (b : Z.VDiv → B.VDivQ) {E E' : B.X.Modules}
    (φ : B.GenIso E E') : Prop :=
  ∃ P : Vert.Model.FlagPair φ r, ∀ i, a (Z.c1 (F.x i)) = (B.toITh p).c1 ((P.toFPair p).x i) ∧ b (F.Dv i) = (P.toFPair p).Dv i
end Pairs
def HasChain {D : D7} {A : Amb D} {N j : ℕ} {S : Sig A N j} {κ : Lv A} {p : ℕ} [Fact p.Prime] {hp : p.Prime}
    {W : ValuationSubring ℂ} {hW : (p : ℂ) ∈ W.nonunits} (z : AdmAt S κ hp hW) (jc : KW p →+* ℂ) (o : ℕ) : Prop :=
  haveI := isDiscreteValuationRing_V z.Z.i.c hp hW
  haveI := charP_residueField_of_mem_nonunits z.Z.i.c hp hW
  ∀ c : (nmodel z.Z).Comp, ∃ (B : Vert.Model (z.Z.i.c.V W)) (f : Vert.Model.Hom B ((nmodel z.Z).comp c))
    (Ch : Chain p B (phiPow D (p := p) 1) o), GlobalTheory.IsNormalScheme B.X ∧ f.relDim = 0 ∧ ∀ τ,
      (Ch.lw τ).r = rkOf (PsiOf D jc) N j τ ∧ (Ch.oo τ).r = N - rkOf (PsiOf D jc) N j τ ∧
      Reads p ((mdlOf z jc).lie τ) (fun x => picSymPull f.f (picSymPull ((nmodel z.Z).compι c) x))
        (fun d => Vert.Model.vPullQ f.comp_str (NModel.vResQ c d))
        (haveI := (Ch.lw τ).iso; (Vert.Model.GenIso.ofHom (Ch.lw τ).ψ).symm) ∧
      Reads p ((mdlOf z jc).om τ) (fun x => picSymPull f.f (picSymPull ((nmodel z.Z).compι c) x))
        (fun d => Vert.Model.vPullQ f.comp_str (NModel.vResQ c d))
        (haveI := (Ch.oo τ).iso; Vert.Model.GenIso.ofHom (Ch.oo τ).ψ)
def AtGood (Q : ∀ (D : D7) (O : Setup D) (p : ℕ) [Fact p.Prime] (W : ValuationSubring ℂ) (hW : (p : ℂ) ∈ W.nonunits)
    (_ : KW p →+* ℂ) (_ : AdmAt O.S O.κ (Fact.out : p.Prime) hW), Prop) : Prop :=
  ∀ (D : D7) (O : Setup D), O.Core → ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → UnramE D p → p ∉ O.Y.lev →
    ∀ (W : ValuationSubring ℂ) (hW : (p : ℂ) ∈ W.nonunits) (jc : KW p →+* ℂ), Pin W jc →
      ∀ z : AdmAt O.S O.κ (Fact.out : p.Prime) hW, Q D O p W hW jc z
def ChainSt : Prop := AtGood fun _ _ _ _ _ _ jc z => ∀ o, HasChain z jc o
def LocalSt : Prop := AtGood fun _ _ _ _ _ _ jc z => Local (mdlOf z jc)
def ConsSt : Prop := AtGood fun _ O _ _ _ _ jc z => Cons (mdlOf z jc) (rootOf z jc) O.Y.chern
def TermSt : Prop := ∀ (D : D7) (O : Setup D), O.Core → ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → UnramE D p → p ∉ O.Y.lev →
  ∃ (ι : Type) (_ : Fintype ι) (w : ι → ℝ) (W : ι → ValuationSubring ℂ) (hW : ∀ la, (p : ℂ) ∈ (W la).nonunits)
    (jc : ι → (KW p →+* ℂ)) (z : ∀ la, AdmAt O.S O.κ (Fact.out : p.Prime) (hW la)), (∀ la, Pin (W la) (jc la)) ∧
    Term O.Y p w jc (fun la => mdlOf (z la) (jc la)) (fun la => rootOf (z la) (jc la))
end GlobalTheory.MixedLocalChains
end


