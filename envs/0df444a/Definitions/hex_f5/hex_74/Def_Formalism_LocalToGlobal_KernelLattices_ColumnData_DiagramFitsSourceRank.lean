-- Prove2me | Definitions.hex_f5.hex_74.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_DiagramFitsSourceRank
-- name    : Formalism_LocalToGlobal_KernelLattices_ColumnData_DiagramFitsSourceRank
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T23:11:13.11995+00:00
-- url     : https://prove2.me/theorems/f57423f8-7f53-59d8-8f07-47ce734d5ec7
-- title:
--   Diagram Fits Source Rank
-- statement:
--   Definitions and structural lemmas for Diagram Fits Source Rank, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/ColumnData/DiagramFitsSourceRank.lean

import Mathlib
import Definitions.hex_3c.hex_87.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_KerEntHyp
import Definitions.hex_d5.hex_7f.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_PeriodLatticeFinitelyGenerated
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Theorems.hex_c7.hex_6c.Thm_Formalism_BasicNotions_nuRowOK
import Theorems.hex_da.hex_91.Thm_Formalism_ELL_FormalGroupPointsTorsion_key
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_ed.hex_1e.Thm_Formalism_FG_FormalGroupCoefficients_key
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_d1.hex_47.Thm_Formalism_L2_Col_RowPar_gap_be
import Theorems.hex_26.hex_fc.Thm_Formalism_L2_Col_RowPar_gap_eb
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_fa.hex_14.Thm_Formalism_L2_Ker_IntOff_hat
import Theorems.hex_4f.hex_95.Thm_Formalism_L2_Ker_IntOff_zero
import Theorems.hex_5d.hex_dd.Thm_Formalism_L2_Ker_N_le_succ
import Theorems.hex_40.hex_50.Thm_Formalism_L2_Ker_colSub_frDet
import Theorems.hex_0d.hex_0b.Thm_Formalism_L2_Ker_nu_t_identity
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_6d.hex_02.Thm_Formalism_L2_Th1_A_IsDer_map_pow
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_94.hex_ac.Thm_Formalism_L2_Th1_B_Jets_key
import Theorems.hex_a5.hex_09.Thm_Formalism_L2_Th1_F_EndoZ_T_congr
import Theorems.hex_48.hex_e5.Thm_Formalism_L2_Th1_F_LegendreModelEllipticTorsion_key
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_86.hex_18.Thm_Formalism_LT_InvIntP_key
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_0b.hex_cd.Thm_Formalism_MainNotions_GlobalTheoryTheory_ThLink_le
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_2c.hex_fa.Thm_Formalism_MainNotions_OrbitPlaces_VGe_zero
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
import Theorems.hex_57.hex_5b.Thm_P2M_Formalism_BasicNotions_Examples__exists_placeEmb_e5b5609c88bc
import Theorems.hex_fb.hex_fe.Thm_Reformulated_AutPerF_AcrisZero_map_map
import Theorems.hex_80.hex_66.Thm_Reformulated_AutPerF_Acris_map_map
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_05.hex_9b.Thm_Reformulated_AutPerF_AinfInv_map_map
import Theorems.hex_8e.hex_96.Thm_Reformulated_AutPerF_Ainf_map_map
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_0e.hex_c4.Thm_Reformulated_AutPerF_BcrisPlus_map_map
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_79.hex_f6.Thm_Reformulated_AutPerF_Bcris_map_map
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_fb.hex_8f.Thm_Reformulated_AutPerF_BdR_map_map
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_93.hex_55.Thm_Reformulated_AutPerF_Bst_map_map
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_3c.hex_9b.Thm_Reformulated_AutPerF_PFlat_map_map
import Theorems.hex_82.hex_bd.Thm_Reformulated_AutPerF_Tilt_map_map
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_d8.hex_d6.Thm_Reformulated_AutPerF_tateModule_map_map
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
import Theorems.hex_f4.hex_2f.Thm_UpperTheory_MU_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus


set_option autoImplicit false
open NumberField Formalism.BasicNotions Classical
noncomputable section
namespace Formalism.L2.Ker
open Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.G
theorem canInv_spec (D : D7) (w : D.what₂.places.Pl) (N : ℕ) (nu : Bool × HH D → YoungDiagram) (F : FrP D w N → Cw D w)
    (hF : F ∈ LinearMap.range (canM D w N nu)) : canM D w N nu (canInv D w N nu F) = F := by
  have hex : ∃ g : (FrP D w N → Cw D w) →ₗ[Cw D w] Module.Dual (Cw D w) (MvPolynomial ((Bool × HH D) × ℕ × Fin N) (Cw D w)),
      ∀ F ∈ LinearMap.range (canM D w N nu), canM D w N nu (g F) = F := by
    have : Module.Free (Cw D w) (LinearMap.range (canM D w N nu)) := Module.Free.of_divisionRing _ _
    have : Module.Projective (Cw D w) (LinearMap.range (canM D w N nu)) := Module.Projective.of_free
    obtain ⟨r, hr⟩ := (canM D w N nu).rangeRestrict.exists_rightInverse_of_surjective (LinearMap.range_rangeRestrict _)
    obtain ⟨g, hg⟩ := LinearMap.exists_extend r
    refine ⟨g, fun F hF => ?_⟩
    have h1 : g F = r ⟨F, hF⟩ := LinearMap.congr_fun hg ⟨F, hF⟩
    rw [h1]
    exact congrArg Subtype.val (LinearMap.congr_fun hr ⟨F, hF⟩)
  exact Classical.epsilon_spec hex F hF
section Obj
variable {D : D7} (P : Examples₂.EntPl D) (O : ∀ u μ, GL3Theta.LiftObj D (D.chTw u μ)) (B : PlaceMatrixFamily D)
theorem secC_spec (u : D.what₂.Word) (μ : D.what₂.Tup) (i : ℕ) (v : ValQ O u μ i) : (LinearMap.ker (evP O u μ i)).mkQ (secC O u μ i v) = v :=
  LinearMap.congr_fun (Classical.choose_spec ((LinearMap.ker (evP O u μ i)).mkQ.exists_rightInverse_of_surjective (Submodule.range_mkQ _))) v
theorem evC_sec (u : D.what₂.Word) (μ : D.what₂.Tup) (i : ℕ) (v : ValQ O u μ i) : evC O u μ i v = evP O u μ i (secC O u μ i v) := by
  conv_lhs => rw [← secC_spec O u μ i v]
  rfl
theorem embLL_alg (w : D.what₂.places.Pl) (x : D.what₂.LL) : D.what₂.embLL x ∈ Qbar := by
  obtain ⟨_, _, h, _⟩ := Examples₂.exists_placeEmb D w
  exact (h x).choose
def jL (w : D.what₂.places.Pl) : D.what₂.LL →+* Qbar := D.what₂.embLL.codRestrict Qbar (embLL_alg w)
theorem alg_jL (w : D.what₂.places.Pl) : (algebraMap Qbar ℂ).comp (jL w) = D.what₂.embLL := RingHom.ext fun _ => rfl
theorem lam_jL (w : D.what₂.places.Pl) : (P.lam w).comp (jL w) = P.iL w :=
  RingHom.ext fun x => (P.iL_lam' w x (embLL_alg w x)).symm
theorem eval_detP {K S : Type} [Field K] [CommRing S] (f : K →+* S) {N : ℕ} (y : D.what₂.Tau → Matrix (Fin N) (Fin N) S) (τ : D.what₂.Tau) :
    MvPolynomial.eval (fun k : GL3Theta.FrV D N => y k.1 k.2.1 k.2.2) (MvPolynomial.map f (frDet K N τ)) = (y τ).det := by
  have h := RingHom.map_det ((MvPolynomial.eval (fun k : GL3Theta.FrV D N => y k.1 k.2.1 k.2.2)).comp (MvPolynomial.map f))
    (Matrix.of fun a k : Fin N => (MvPolynomial.X (τ, a, k) : MvPolynomial (GL3Theta.FrV D N) K))
  refine h.trans (congrArg Matrix.det ?_)
  ext a k
  simp
variable {Dx : DivX D} {Tw : TwForms D}
theorem src_sharp (hL : TwLe D) (u : D.what₂.Word) (μ : D.what₂.Tup) (w : D.what₂.places.Pl) (i : ℕ) (hi : i < D.R.m) (v : ValQ O u μ i) :
    (D.chTw u μ).sharp i (evC O u μ i v) = fun y => GL3Theta.evFr D (MvPolynomial.map (algebraMap Qbar ℂ)
      (MvPolynomial.map (jL w) (srcPol u μ i (secC O u μ i v : MvPolynomial (GL3Theta.FrV D (D.R.N i)) D.what₂.LL)))) ((O u μ).frm i y) := by
  funext y
  rw [evC_sec, MvPolynomial.map_map, alg_jL]
  show (∏ τ, ((D.chTw u μ).de i y τ) ^ ((D.chTw u μ).sSharp i τ)) * ((∏ τ, ((D.chTw u μ).de i y τ) ^ (-(twB D u μ i τ))) *
    GL3Theta.evFr D (MvPolynomial.map D.what₂.embLL (secC O u μ i v : MvPolynomial (GL3Theta.FrV D (D.R.N i)) D.what₂.LL)) ((O u μ).frm i y)) = _
  unfold srcPol GL3Theta.evFr
  rw [map_mul, map_mul, map_prod, map_prod, ← mul_assoc, ← Finset.prod_mul_distrib, mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun τ _ => ?_
  rw [map_pow, map_pow, eval_detP, ← (O u μ).frm_de i hi.le y τ, ← zpow_add₀ ((D.chTw u μ).de_ne i y τ), ← zpow_natCast,
    Int.toNat_of_nonneg (sub_nonneg.2 (hL u μ i hi τ)), sub_eq_add_neg]
def kfTieC (hB : BasOk P O B) (hS : CanS P B) (hT : CanT P B) (hL : TwLe D) (h : KerEntHyp P O B Dx Tw) (u : D.what₂.Word) (μ : D.what₂.Tup)
    (w : D.what₂.places.Pl) : GL3Columns.KFTie (kerEntC P O B h) (O u μ) w where
  B := fun i c τ => B u μ w i c τ
  B_bas := fun i hi c τ => hB u μ w i hi c τ
  c0 := fun _ _ _ _ => 1
  unitAbs_eq_one := fun _ _ _ _ => norm_one
  th := fun _ _ _ _ => rfl
  prS_can := fun i hi c (v : ValQ O u μ i) => by
    refine ⟨MvPolynomial.map (jL w) (srcPol u μ i (secC O u μ i v : MvPolynomial (GL3Theta.FrV D (D.R.N i)) D.what₂.LL)),
      src_sharp O hL u μ w i hi v, fun y => ?_⟩
    have h1 := congrFun (canInv_spec D w (D.R.N i) (nuD D u i) _ (hS u μ w i hi c (secC O u μ i v))) y
    refine h1.trans ?_
    rw [MvPolynomial.map_map]
    show _ = _ * MvPolynomial.eval _ (MvPolynomial.map ((P.lam w).comp (jL w)) _)
    rw [lam_jL]
    rfl
  prT_can := fun i hi c' (v' : ValQ O u μ (i + 1)) => by
    refine ⟨MvPolynomial.map (jL w) (secC O u μ (i + 1) v' : MvPolynomial (GL3Theta.FrV D (D.R.N (i + 1))) D.what₂.LL),
      tgtPh P O B u μ w i c' v', fun y' => ?_, fun _ => rfl, fun y' => ?_⟩
    · rw [MvPolynomial.map_map, alg_jL]
      show _ * evC O u μ (i + 1) v' y' = _
      rw [evC_sec]
      show (∏ τ, ((D.chTw u μ).de (i + 1) y' τ) ^ ((D.chTw u μ).sDiv i τ)) * ((∏ τ, ((D.chTw u μ).de (i + 1) y' τ) ^ (-((D.chTw u μ).sDiv i τ))) * _) = _
      rw [← mul_assoc, ← Finset.prod_mul_distrib, Finset.prod_eq_one, one_mul]
      intro τ _
      rw [← zpow_add₀ ((D.chTw u μ).de_ne (i + 1) y' τ), add_neg_cancel, zpow_zero]
    · have h1 := congrFun (canInv_spec D w (D.R.N (i + 1)) (nuD D u i) _ (hT u μ w i hi c' (secC O u μ (i + 1) v'))) y'
      refine h1.trans ?_
      rw [MvPolynomial.map_map]
      show _ = _ * MvPolynomial.eval _ (MvPolynomial.map ((P.lam w).comp (jL w)) _)
      rw [lam_jL]
      rfl
end Obj
theorem twLe (D : D7) : TwLe D := by
  intro u μ i hi τ
  cases i with
  | zero => exact le_rfl
  | succ j =>
    show (D.chTw u μ).sDiv j τ ≤ (D.chTw u μ).sSharp (j + 1) τ
    have h1 := (D.chTw u μ).sDiv_eq j (by omega) τ
    have h2 := (D.chTw u μ).sSharp_eq (j + 1) hi τ
    have g1 := (D.hcW u τ).gap_be ⟨j + 1, hi⟩
    have g2 := (D.hcW u τ).gap_eb ⟨j, by omega⟩ hi
    have h3 : (((D.chTw u μ).sDiv j τ : ℤ) : ℚ) ≤ (((D.chTw u μ).sSharp (j + 1) τ : ℤ) : ℚ) := by
      rw [h1, h2]
      unfold sExp sExp' Ranks.N
      have ht : (0 : ℚ) ≤ (D.R.t : ℚ) := Nat.cast_nonneg _
      simp only [Nat.add_sub_cancel]
      push_cast
      nlinarith
    exact_mod_cast h3
theorem wtPol_mul_det {K : Type} [Field K] {ι : Type} [Fintype ι] {n : ℕ} (ν : ι → Fin n → ℕ) (k : ι → ℕ) {Q : Formalism.L2.DIV.Pol K ι n} (hQ : Q ∈ WtPol K ν) :
    Q * ∏ τ, frDet K n τ ^ k τ ∈ WtPol K (fun τ r => ν τ r + k τ) := by
  intro β hβ
  rw [map_mul, hQ β hβ, map_prod]
  simp only [map_pow, colSub_frDet β hβ, smul_pow]
  rw [Finset.prod_smul, smul_mul_smul_comm]
  congr 1
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun τ _ => ?_
  rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun x _ => (pow_add _ _ _).symm
theorem srcPol_zero {D : D7} (u : D.what₂.Word) (μ : D.what₂.Tup) (v : polV D u 0) :
    srcPol u μ 0 (v : MvPolynomial (GL3Theta.FrV D (D.R.N 0)) D.what₂.LL) ∈ WtPol D.what₂.LL (nuT D u 0) := by
  have e0 : ∀ τ, ((D.chTw u μ).sSharp 0 τ - twB D u μ 0 τ).toNat = 0 := fun τ => by
    show ((D.chTw u μ).sSharp 0 τ - (D.chTw u μ).sSharp 0 τ).toNat = 0
    simp
  have h := wtPol_mul_det (nuT D u 0) (fun τ => ((D.chTw u μ).sSharp 0 τ - twB D u μ 0 τ).toNat) v.2
  simp only [e0, add_zero] at h
  unfold srcPol
  simp only [e0]
  exact h
theorem srcPol_succ {D : D7} (u : D.what₂.Word) (μ : D.what₂.Tup) (j : ℕ) (v : polV D u (j + 1)) :
    srcPol u μ (j + 1) (v : MvPolynomial (GL3Theta.FrV D (D.R.N (j + 1))) D.what₂.LL) ∈
      WtPol D.what₂.LL (fun τ r => extNu (D.R.N (j + 1)) (nuT D u j) τ r + ((D.chTw u μ).sSharp (j + 1) τ - (D.chTw u μ).sDiv j τ).toNat) :=
  wtPol_mul_det (extNu (D.R.N (j + 1)) (nuT D u j)) (fun τ => ((D.chTw u μ).sSharp (j + 1) τ - (D.chTw u μ).sDiv j τ).toNat) v.2
theorem nuStep (D : D7) (u : D.what₂.Word) (μ : D.what₂.Tup) (j : ℕ) (hj : j + 1 < D.R.m) (τ : D.what₂.Tau) (r : Fin (D.R.N (j + 1))) :
    extNu (D.R.N (j + 1)) (nuT D u j) τ r + ((D.chTw u μ).sSharp (j + 1) τ - (D.chTw u μ).sDiv j τ).toNat = nuT D u (j + 1) τ r := by
  have hle : (D.chTw u μ).sDiv j τ ≤ (D.chTw u μ).sSharp (j + 1) τ := twLe D u μ (j + 1) hj τ
  have h1 := (D.chTw u μ).sDiv_eq j (by omega) τ
  have h2 := (D.chTw u μ).sSharp_eq (j + 1) hj τ
  have hn : ((((D.chTw u μ).sSharp (j + 1) τ - (D.chTw u μ).sDiv j τ).toNat : ℕ) : ℝ) =
      (((D.hcW u τ).e ⟨j + 1, hj⟩ : ℚ) : ℝ) - (((D.hcW u τ).e ⟨j, by omega⟩ : ℚ) : ℝ) - ((D.R.t : ℝ) + 1) := by
    have a1 : ((((D.chTw u μ).sSharp (j + 1) τ - (D.chTw u μ).sDiv j τ).toNat : ℕ) : ℤ) =
        (D.chTw u μ).sSharp (j + 1) τ - (D.chTw u μ).sDiv j τ := Int.toNat_of_nonneg (sub_nonneg.2 hle)
    have a2 : ((((D.chTw u μ).sSharp (j + 1) τ - (D.chTw u μ).sDiv j τ).toNat : ℕ) : ℚ) =
        (D.hcW u τ).e ⟨j + 1, hj⟩ - (D.hcW u τ).e ⟨j, by omega⟩ - ((D.R.t : ℚ) + 1) := by
      have a3 : ((((D.chTw u μ).sSharp (j + 1) τ - (D.chTw u μ).sDiv j τ).toNat : ℕ) : ℚ) =
          (((D.chTw u μ).sSharp (j + 1) τ : ℤ) : ℚ) - (((D.chTw u μ).sDiv j τ : ℤ) : ℚ) := by exact_mod_cast a1
      rw [a3, h1, h2]
      unfold sExp sExp' Ranks.N
      simp only [Nat.add_sub_cancel]
      push_cast
      ring
    exact_mod_cast a2
  have hR := (nu_t_identity D u (j + 1) hj τ r).1
  have w2 : DV.wSz D (j + 1 + 1) τ = (((D.hcW u τ).e ⟨j + 1, hj⟩ : ℚ) : ℝ) := by
    unfold DV.wSz
    rw [dif_pos ⟨by omega, by omega⟩, D.hcW_e u τ]
    rfl
  have w1 : DV.wSz D (j + 1) τ = (((D.hcW u τ).e ⟨j, by omega⟩ : ℚ) : ℝ) := by
    unfold DV.wSz
    rw [dif_pos ⟨by omega, by omega⟩, D.hcW_e u τ]
    rfl
  have key : ((extNu (D.R.N (j + 1)) (nuT D u j) τ r : ℕ) : ℝ) +
      ((((D.chTw u μ).sSharp (j + 1) τ - (D.chTw u μ).sDiv j τ).toNat : ℕ) : ℝ) = ((nuT D u (j + 1) τ r : ℕ) : ℝ) := by
    rw [hR, hn]
    unfold DV.nuRow
    rw [w2]
    by_cases hr : r.1 < D.R.N j
    · have hL := (nu_t_identity D u j (by omega) τ ⟨r.1, hr⟩).1
      unfold extNu
      rw [dif_pos hr, hL]
      unfold DV.nuRow
      rw [w1]
      simp only [Nat.add_sub_cancel]
      unfold Ranks.N
      push_cast
      ring
    · unfold extNu
      rw [dif_neg hr]
      have hr2 := r.2
      unfold Ranks.N at hr hr2
      obtain ⟨a, ha⟩ : ∃ a, r.1 = D.R.k + j * (D.R.t + 1) + a := ⟨r.1 - (D.R.k + j * (D.R.t + 1)), by omega⟩
      have hat : a < D.R.t + 1 := by
        rw [ha, Nat.add_mul] at hr2
        omega
      have hsub : r.1 - D.R.k = a + j * (D.R.t + 1) := by omega
      have hdiv : (r.1 - D.R.k) / (D.R.t + 1) = j := by
        rw [hsub, Nat.add_mul_div_right _ _ (Nat.succ_pos _), Nat.div_eq_of_lt hat, Nat.zero_add]
      have hmod : (r.1 - D.R.k) % (D.R.t + 1) = a := by
        rw [hsub, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hat]
      have hb : (r.1 - D.R.k) / (D.R.t + 1) < D.R.m := by rw [hdiv]; omega
      have he : (D.hcW u τ).e ⟨(r.1 - D.R.k) / (D.R.t + 1), hb⟩ = (D.hcW u τ).e ⟨j, by omega⟩ := congrArg _ (Fin.ext hdiv)
      unfold DV.srcPar
      rw [dif_neg (by omega), dif_pos hb, he, hmod]
      simp only [Nat.add_sub_cancel]
      unfold Ranks.N
      rw [ha]
      push_cast
      ring
  exact_mod_cast key
theorem srcPol_mem {D : D7} (u : D.what₂.Word) (μ : D.what₂.Tup) (i : ℕ) (hi : i < D.R.m) (v : polV D u i) :
    srcPol u μ i (v : MvPolynomial (GL3Theta.FrV D (D.R.N i)) D.what₂.LL) ∈ WtPol D.what₂.LL (nuT D u i) := by
  cases i with
  | zero => exact srcPol_zero u μ v
  | succ j =>
    have h := srcPol_succ u μ j v
    have e : (fun τ r => extNu (D.R.N (j + 1)) (nuT D u j) τ r + ((D.chTw u μ).sSharp (j + 1) τ - (D.chTw u μ).sDiv j τ).toNat) = nuT D u (j + 1) :=
      funext fun τ => funext fun r => nuStep D u μ j hi τ r
    rw [e] at h
    exact h
theorem diagram_fits_source_rank (D : D7) (u : D.what₂.Word) (i : ℕ) (hi : i < D.R.m) : NuFits D (nuD D u i) (nuT D u i) := by
  refine ⟨fun z r => ?_, fun z r hr => ?_⟩
  · have h1 := nuRowOK D u i hi z r.1
    rw [if_pos r.2, ← (nu_t_identity D u i hi (tauPl D z) r).1] at h1
    exact_mod_cast h1
  · have h1 := nuRowOK D u i hi z r
    rw [if_neg (by omega)] at h1
    exact_mod_cast h1
theorem nuFits_tgt (D : D7) (u : D.what₂.Word) (i : ℕ) (hi : i < D.R.m) :
    NuFits D (nuD D u i) (extNu (D.R.N (i + 1)) (nuT D u i)) := by
  refine ⟨fun z r => ?_, fun z r hr => ?_⟩
  · unfold extNu
    by_cases h : r.1 < D.R.N i
    · rw [dif_pos h]
      exact (diagram_fits_source_rank D u i hi).1 z ⟨r.1, h⟩
    · rw [dif_neg h]
      exact (diagram_fits_source_rank D u i hi).2 z r.1 (by omega)
  · exact (diagram_fits_source_rank D u i hi).2 z r (le_trans (N_le_succ D.R i) hr)
theorem canS_of {D : D7} (P : Examples₂.EntPl D) (B : PlaceMatrixFamily D) (h : CanOnto P) : CanS P B := fun u μ w i hi c v =>
  Submodule.smul_mem _ _ (h w (D.R.N i) (nuD D u i) (nuT D u i) (diagram_fits_source_rank D u i hi) _ (srcPol_mem u μ i hi v) (B u μ w i c))
theorem canT_of {D : D7} (P : Examples₂.EntPl D) (B : PlaceMatrixFamily D) (h : CanOnto P) : CanT P B := fun u μ w i hi c' v =>
  Submodule.smul_mem _ _ (h w (D.R.N (i + 1)) (nuD D u i) (extNu (D.R.N (i + 1)) (nuT D u i)) (nuFits_tgt D u i hi) _ v.2 (B u μ w (i + 1) c'))
def kfTieOf {D : D7} (P : Examples₂.EntPl D) (O : ∀ u μ, GL3Theta.LiftObj D (D.chTw u μ)) (B : PlaceMatrixFamily D) {Dx : DivX D} {Tw : TwForms D} (hB : BasOk P O B)
    (hC : CanOnto P) (h : KerEntHyp P O B Dx Tw) (u : D.what₂.Word) (μ : D.what₂.Tup) (w : D.what₂.places.Pl) :
    GL3Columns.KFTie (kerEntC P O B h) (O u μ) w :=
  kfTieC P O B hB (canS_of P B hC) (canT_of P B hC) (twLe D) h u μ w
end Formalism.L2.Ker
end


