-- Prove2me | Definitions.hex_0e.hex_84.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsIsAdelicChain
-- name    : Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsIsAdelicChain
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T00:32:48.802949+00:00
-- url     : https://prove2.me/theorems/0e848c02-a56c-544e-ae2a-4076cdc3f3e3
-- title:
--   Exists Is Adelic Chain
-- statement:
--   Definitions and structural lemmas for Exists Is Adelic Chain, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ExistsIsAdelicChain.lean

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_b8.hex_67.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PlaceCharacterEqReferenceIff
import Definitions.hex_28.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BlockDetSingleBlockSecondEqOneOfLe
import Definitions.hex_72.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FiniteDimensionalModel
import Definitions.hex_3b.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLiftModelsOn
import Definitions.hex_be.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContDiffSetIntegralNat
import Definitions.hex_d4.hex_35.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RePosOfIsMultIP
import Definitions.hex_ef.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HcFiniteAndSchurMult
import Theorems.hex_f0.hex_1d.Thm_Formalism_BranchingDeterminantCap_VacLev_sharp
import Theorems.hex_9f.hex_9b.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_zero
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_f4.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_map_zero
import Theorems.hex_00.hex_02.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_succ
import Theorems.hex_46.hex_3e.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_succ
import Theorems.hex_e9.hex_ff.Thm_Formalism_FrobeniusOrbits_Cond_aut
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_b6.hex_1f.Thm_Formalism_IndefR_FWT_IsChosenExtremalVector_io
import Theorems.hex_ed.hex_30.Thm_Formalism_IndefR_Lev_levFn_flag1
import Theorems.hex_9d.hex_df.Thm_Formalism_IndefR_Lev_levFn_withP
import Theorems.hex_c1.hex_db.Thm_Formalism_IndefR_Mult_mem_multT
import Theorems.hex_c7.hex_ee.Thm_Formalism_L2_DIV_CoF_val_injective
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_9a.hex_03.Thm_GlobalTheory_HilbertModel_coe_equivSub
import Theorems.hex_ec.hex_d5.Thm_GlobalTheory_HilbertModel_e_equivSub_symm
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective
import Theorems.hex_06.hex_f0.Thm_GlobalTheory_SmVec_GelfScalar_LinAdjOn_comp
import Theorems.hex_7f.hex_1e.Thm_GlobalTheory_SmVec_word_cons
import Theorems.hex_5f.hex_1a.Thm_GlobalTheory_SmVec_word_nil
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
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
import Theorems.hex_05.hex_d6.Thm_UpperTheory_MU_aut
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
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.HilbertModel.coe_equivSub
attribute [local simp] GlobalTheory.HilbertModel.e_equivSub_symm
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
attribute [local simp] GlobalTheory.SmVec.word_cons
attribute [local simp] GlobalTheory.SmVec.word_nil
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
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes NumberField IsDedekindDomain MeasureTheory Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR
  Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum
open scoped InnerProductSpace TensorProduct
namespace GlobalTheory.Mem.Th
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
section Level
theorem mult_anti {V : HSp D} {S : D.what₂.Tau → SPar} (θ : InfFam D) (M : DSModel V S) {J J' : Set (GA D V)} {χ χ' : GA D V → ℂ}
    (h : ∀ k ∈ J', k ∈ J ∧ χ k = χ' k) : Mult θ M J χ ≤ Mult θ M J' χ' :=
  Submodule.span_mono fun _ hX => ⟨hX.aut, hX.cusp, fun v k hk g => (h k hk).2 ▸ hX.lev v k (h k hk).1 g, hX.equiv, hX.cont⟩
theorem principal_le_level {V : HSp D} (β : GL (Fin V.rank) (Lev.EAf D)) (L : LevDat D.host.E ℂ V.rank) (P : LevelP L.Pg L.r ℂ)
    (k : GA D V) (hk : k ∈ levS V β (flag1L L)) :
    k ∈ levS V β (withP L P) ∧ levChi V β (withP L P) k = levChi V β (flag1L L) k := by
  have h1 : rTup β L (finE V k) = 1 := Subgroup.mem_bot.1 hk.2.2
  have h2 : rTup β L (finE V k) ∈ P.H := h1 ▸ P.H.one_mem
  refine ⟨⟨hk.1, hk.2.1, h2⟩, ?_⟩
  unfold levChi
  rw [levFn_withP, levFn_flag1, h1, extendOne_of_mem _ P.H.one_mem]
  exact congrArg Units.val ((congrArg (· * _) (map_one P.chi)).trans (one_mul _))
variable (R : RealDat D A Ks)
def multAt (P : LevelP R.Pg D.R.r ℂ) (t : T) (j : ℕ) : Submodule ℂ (MMap (R.MY j)) :=
  Mult R.θ (R.MY j) (levS _ (R.βY j) (R.datYt t j P)) (levChi _ (R.βY j) (R.datYt t j P))
def toMM (t : T) (j : ℕ) : R.CC t j →ₗ[ℂ] MMap (R.MY j) :=
  (PiTensorProduct.lift.symm : (SmT (R.MY j) →ₗ[ℂ] (GA D (Yc D j) → ℂ)) ≃ₗ[ℂ] MMap (R.MY j)).toLinearMap ∘ₗ (R.CC t j).subtype
def lvlPart (P : LevelP R.Pg D.R.r ℂ) (t : T) (j : ℕ) : Submodule ℂ (R.CC t j) := (multAt R P t j).comap (toMM R t j)
def ipCC (t : T) (j : ℕ) (U U' : R.CC t j) : ℂ := ipM (R.MY j) (R.νY t j) (R.fdY t j) (toMM R t j U) (toMM R t j U')
def topLift (t : T) : (R.HX t).H →ₗ[ℂ] R.CC t (D.R.m - 1) := R.ioX t ∘ₗ (R.cX.toMap R.prX ∘ₗ (R.HX t).e).rangeRestrict
def botLift (t : T) : R.CC t 1 →ₗ[ℂ] MMap (R.MY 0) := postOn (R.MY 0) R.e0 ∘ₗ toMM R t 0 ∘ₗ R.ioY t 0
theorem toMM_injective (t : T) (j : ℕ) : Function.Injective (toMM R t j) :=
  (PiTensorProduct.lift.symm : (SmT (R.MY j) →ₗ[ℂ] (GA D (Yc D j) → ℂ)) ≃ₗ[ℂ] MMap (R.MY j)).injective.comp Subtype.val_injective
theorem range_toMM (t : T) (j : ℕ) : LinearMap.range (toMM R t j) = multAt R R.triv t j := by
  ext X
  constructor
  · rintro ⟨U, rfl⟩
    exact (mem_multT R.θ (R.MY j) _ _ _).1 U.2
  · intro hX
    exact ⟨⟨PiTensorProduct.lift X, Submodule.mem_map_of_mem hX⟩, PiTensorProduct.lift.symm_apply_apply X⟩
theorem multAt_le (P : LevelP R.Pg D.R.r ℂ) (t : T) (j : ℕ) : multAt R P t j ≤ multAt R R.triv t j :=
  mult_anti _ _ (principal_le_level (R.βY j) (R.datYt t j R.triv) P)
theorem map_lvlPart (P : LevelP R.Pg D.R.r ℂ) (t : T) (j : ℕ) : (lvlPart R P t j).map (toMM R t j) = multAt R P t j :=
  Submodule.map_comap_eq_of_le (by rw [range_toMM]; exact multAt_le R P t j)
theorem toMM_dnFrom_topLift (t : T) (y : (R.HX t).H) :
    toMM R t 0 (Lift.dnFrom (R.CC t) (R.ioY t) (D.R.m - 1) (topLift R t y)) = PiTensorProduct.lift.symm (R.thDn t y) := rfl
end Level
section Side
variable {EE : Type} [NormedAddCommGroup EE] [InnerProductSpace ℂ EE] [FiniteDimensional ℂ EE] (S : RowSide D EE)
theorem pred_m_add_one (D : D7) : D.R.m - 1 + 1 = D.R.m := by have := D.R.two_le_m; omega
def famCast (Sp : ℕ → Type) [∀ j, NormedAddCommGroup (Sp j)] [∀ j, InnerProductSpace ℂ (Sp j)] {i j : ℕ} (h : i = j) :
    Sp i ≃ₗᵢ[ℂ] Sp j := by
  subst h; exact LinearIsometryEquiv.refl ℂ _
def multCast (μ : D.what₂.Tup) {i j : ℕ} (h : i = j) : S.Mult μ i ≃ₗᵢ[ℂ] S.Mult μ j := famCast (S.Mult μ) h
def topEquiv (μ : D.what₂.Tup) : S.Mult μ (D.R.m - 1 + 1) ≃ₗᵢ[ℂ] S.Amb μ := (multCast S μ (pred_m_add_one D)).trans (S.multTop μ)
theorem downTo_multCast (μ : D.what₂.Tup) {i j : ℕ} (h : i = j) (x : S.Mult μ i) : S.downTo μ j (multCast S μ h x) = S.downTo μ i x := by
  subst h; rfl
theorem iota_topEquiv (μ : D.what₂.Tup) (x : S.Mult μ (D.R.m - 1 + 1)) :
    S.iota μ (topEquiv S μ x) = S.multZero μ (S.downTo μ (D.R.m - 1) (S.io μ (D.R.m - 1) x)) := by
  have h : (S.multTop μ).symm (topEquiv S μ x) = multCast S μ (pred_m_add_one D) x := (S.multTop μ).symm_apply_apply _
  show S.multZero μ (S.downTo μ D.R.m ((S.multTop μ).symm (topEquiv S μ x))) = _
  rw [h, downTo_multCast]
  rfl
theorem toMM_downTo (R : RealDat D A Ks) (μ : D.what₂.Tup) (t : T) (e : ∀ j, S.Mult μ j →ₗ[ℂ] R.CC t j)
    (h0 : ∀ x, toMM R t 0 (e 0 (S.io μ 0 x)) = botLift R t (e 1 x))
    (h1 : ∀ j, 0 < j → j + 1 < D.R.m → ∀ x, e j (S.io μ j x) = R.ioY t j (e (j + 1) x)) (n : ℕ) (hn : 0 < n) (hm : n < D.R.m)
    (x : S.Mult μ n) :
    toMM R t 0 (e 0 (S.downTo μ n x)) = postOn (R.MY 0) R.e0 (toMM R t 0 (Lift.dnFrom (R.CC t) (R.ioY t) n (e n x))) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | h
    · exact h0 x
    · exact (ih h (by omega) (S.io μ n x)).trans
        (congrArg (fun U => postOn (R.MY 0) R.e0 (toMM R t 0 (Lift.dnFrom (R.CC t) (R.ioY t) n U))) (h1 n h hm x))
theorem toMM_iota (R : RealDat D A Ks) (μ : D.what₂.Tup) (t : T) (e : ∀ j, S.Mult μ j →ₗ[ℂ] R.CC t j)
    (eA : S.Amb μ →ₗ[ℂ] (R.HX t).H) (h0 : ∀ x, toMM R t 0 (e 0 (S.io μ 0 x)) = botLift R t (e 1 x))
    (h1 : ∀ j, 0 < j → j + 1 < D.R.m → ∀ x, e j (S.io μ j x) = R.ioY t j (e (j + 1) x))
    (h2 : ∀ x, e (D.R.m - 1) (S.io μ (D.R.m - 1) x) = topLift R t (eA (topEquiv S μ x))) (a : S.Amb μ) :
    toMM R t 0 (e 0 ((S.multZero μ).symm (S.iota μ a))) = postOn (R.MY 0) R.e0 (PiTensorProduct.lift.symm (R.thDn t (eA a))) := by
  have hm := D.R.two_le_m
  have hx : topEquiv S μ ((topEquiv S μ).symm a) = a := (topEquiv S μ).apply_symm_apply a
  have a1 : (S.multZero μ).symm (S.iota μ a) = S.downTo μ (D.R.m - 1) (S.io μ (D.R.m - 1) ((topEquiv S μ).symm a)) :=
    (congrArg (fun w => (S.multZero μ).symm (S.iota μ w)) hx.symm).trans
      ((congrArg (S.multZero μ).symm (iota_topEquiv S μ _)).trans ((S.multZero μ).symm_apply_apply _))
  have a2 := toMM_downTo S R μ t e h0 h1 (D.R.m - 1) (by omega) (by omega) (S.io μ (D.R.m - 1) ((topEquiv S μ).symm a))
  have a3 : e (D.R.m - 1) (S.io μ (D.R.m - 1) ((topEquiv S μ).symm a)) = topLift R t (eA a) :=
    (h2 _).trans (congrArg (fun w => topLift R t (eA w)) hx)
  refine (congrArg (fun w => toMM R t 0 (e 0 w)) a1).trans (a2.trans (congrArg (postOn (R.MY 0) R.e0) ?_))
  exact (congrArg (fun U => toMM R t 0 (Lift.dnFrom (R.CC t) (R.ioY t) (D.R.m - 1) U)) a3).trans (toMM_dnFrom_topLift R t _)
end Side
variable {R : RealDat D A Ks} {F : Face D A} {tup : T → D.what₂.Tup} {b : Bool} {EE : Type} [NormedAddCommGroup EE]
  [InnerProductSpace ℂ EE] [FiniteDimensional ℂ EE] {S : RowSide D EE}
set_option genInjectivity false in
set_option genSizeOfSpec false in

structure MultTie (Y : SideTie R F tup b S) where

  eM : ∀ t j, S.Mult (tup t) j →ₗ[ℂ] R.CC t j

  eM_zero : ∀ t x, toMM R t 0 (eM t 0 x) = R.HE.e (Y.eE (S.multZero (tup t) x))

  eM_range : ∀ t j, 0 < j → j < D.R.m → LinearMap.range (eM t j) = lvlPart R (R.levR F b) t j

  eM_inner : ∀ t j, 0 < j → j < D.R.m → ∀ x y, ipCC R t j (eM t j x) (eM t j y) = ((RealDat.nP F b : ℝ) : ℂ) * ⟪x, y⟫_ℂ

  io_zero : ∀ t x, toMM R t 0 (eM t 0 (S.io (tup t) 0 x)) = botLift R t (eM t 1 x)

  io_mid : ∀ t j, 0 < j → j + 1 < D.R.m → ∀ x, eM t j (S.io (tup t) j x) = R.ioY t j (eM t (j + 1) x)

  io_top : ∀ t x, eM t (D.R.m - 1) (S.io (tup t) (D.R.m - 1) x) = topLift R t (Y.eA t (topEquiv S (tup t) x))
section Inhabitant
def KeepsLevel (R : RealDat D A Ks) (F : Face D A) (b : Bool) : Prop := ∀ t,
  (∀ U ∈ lvlPart R (R.levR F b) t 1, botLift R t U ∈ R.EEat (R.levR F b)) ∧
  (∀ j, 0 < j → j + 1 < D.R.m → ∀ U ∈ lvlPart R (R.levR F b) t (j + 1), R.ioY t j U ∈ lvlPart R (R.levR F b) t j) ∧
  ∀ f ∈ lvlForms (A.MtildeCSD t) (A.leftGroupActionRight t) (F.lvl b).P (F.lvl b).ψ,
    topLift R t (R.jX t f) ∈ lvlPart R (R.levR F b) t (D.R.m - 1)
set_option genInjectivity false in
set_option genSizeOfSpec false in

structure HChain (m : ℕ) (E B : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedAddCommGroup B]
    [InnerProductSpace ℂ B] where

  Sp : ℕ → Type
  [nSp : ∀ j, NormedAddCommGroup (Sp j)]
  [iSp : ∀ j, InnerProductSpace ℂ (Sp j)]
  [fSp : ∀ j, FiniteDimensional ℂ (Sp j)]

  bot : Sp 0 ≃ₗᵢ[ℂ] E

  top : Sp m ≃ₗᵢ[ℂ] B

  io : ∀ j, Sp (j + 1) →ₗ[ℂ] Sp j
attribute [instance] HChain.nSp HChain.iSp HChain.fSp
def chainOf (S : RowSide D EE) (μ : D.what₂.Tup) : HChain D.R.m EE (S.Amb μ) :=
  { Sp := S.Mult μ, bot := S.multZero μ, top := S.multTop μ, io := S.io μ }
@[reducible] def withChain (S : RowSide D EE) (c : ∀ μ, HChain D.R.m EE (S.Amb μ)) : RowSide D EE :=
  { S with
    Mult := fun μ => (c μ).Sp
    instMult := fun μ => (c μ).nSp
    instMulti := fun μ => (c μ).iSp
    instMultf := fun μ => (c μ).fSp
    multZero := fun μ => (c μ).bot
    multTop := fun μ => (c μ).top
    io := fun μ => (c μ).io }
noncomputable def HChain.down {m : ℕ} {E B : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedAddCommGroup B]
    [InnerProductSpace ℂ B] (c : HChain m E B) : (j : ℕ) → c.Sp j →ₗ[ℂ] c.Sp 0
  | 0 => LinearMap.id
  | j + 1 => (c.down j).comp (c.io j)
def IsAdelicChain (Y : SideTie R F tup b S) (t : T) (c : HChain D.R.m EE (S.Amb (tup t))) : Prop :=
  ∃ e : ∀ j, c.Sp j →ₗ[ℂ] R.CC t j, (∀ x, toMM R t 0 (e 0 x) = R.HE.e (Y.eE (c.bot x))) ∧
    (∀ j, 0 < j → j < D.R.m → LinearMap.range (e j) = lvlPart R (R.levR F b) t j) ∧
    (∀ j, 0 < j → j < D.R.m → ∀ x y, ipCC R t j (e j x) (e j y) = ((RealDat.nP F b : ℝ) : ℂ) * ⟪x, y⟫_ℂ) ∧
    (∀ x, toMM R t 0 (e 0 (c.io 0 x)) = botLift R t (e 1 x)) ∧
    (∀ j, 0 < j → j + 1 < D.R.m → ∀ x, e j (c.io j x) = R.ioY t j (e (j + 1) x)) ∧
    ∀ x, e (D.R.m - 1) (c.io (D.R.m - 1) x) = topLift R t (Y.eA t (c.top (famCast c.Sp (pred_m_add_one D) x)))
theorem topEquiv_withChain (S : RowSide D EE) (c : ∀ μ, HChain D.R.m EE (S.Amb μ)) (μ : D.what₂.Tup)
    (x : (c μ).Sp (D.R.m - 1 + 1)) : topEquiv (withChain S c) μ x = (c μ).top (famCast (c μ).Sp (pred_m_add_one D) x) := rfl
theorem iota_tie_withChain (Y : SideTie R F tup b S) (hE : R.models_HE) (hT : R.chain_Th) (c : ∀ μ, HChain D.R.m EE (S.Amb μ))
    (t : T) (hc : IsAdelicChain Y t (c (tup t))) (x : S.Amb (tup t)) :
    Y.eE ((withChain S c).iota (tup t) x) = R.Th t (Y.eA t x) := by
  refine Exists.elim hc fun e h => ?_
  have a := toMM_iota (withChain S c) R (tup t) t e (Y.eA t) h.2.2.2.1 h.2.2.2.2.1
    (fun y => (h.2.2.2.2.2 y).trans (congrArg (fun w => topLift R t (Y.eA t w)) (topEquiv_withChain S c _ y).symm)) x
  refine hE.1 (Eq.trans ?_ (a.trans (hT t _).symm))
  exact ((h.1 _).trans (congrArg (fun w => R.HE.e (Y.eE w)) ((c (tup t)).bot.apply_symm_apply _))).symm
def sideOfChain (Y : SideTie R F tup b S) (hE : R.models_HE) (hT : R.chain_Th) (c : ∀ μ, HChain D.R.m EE (S.Amb μ))
    (hc : ∀ t, IsAdelicChain Y t (c (tup t))) : SideTie R F tup b (withChain S c) where
  eE := Y.eE
  eE_range := Y.eE_range
  eE_norm := Y.eE_norm
  eA := Y.eA
  eA_range := Y.eA_range
  eA_norm := Y.eA_norm
  eOp_tie := Y.eOp_tie
  iota_tie t := iota_tie_withChain Y hE hT c t (hc t)
  lat_tie := Y.lat_tie
def multTieOfChain (Y : SideTie R F tup b S) (hE : R.models_HE) (hT : R.chain_Th) (c : ∀ μ, HChain D.R.m EE (S.Amb μ))
    (hc : ∀ t, IsAdelicChain Y t (c (tup t))) : MultTie (sideOfChain Y hE hT c hc) where
  eM t := (hc t).choose
  eM_zero t := (hc t).choose_spec.1
  eM_range t := (hc t).choose_spec.2.1
  eM_inner t := (hc t).choose_spec.2.2.1
  io_zero t := (hc t).choose_spec.2.2.2.1
  io_mid t := (hc t).choose_spec.2.2.2.2.1
  io_top t y := ((hc t).choose_spec.2.2.2.2.2 y).trans
    (congrArg (fun w => topLift R t (Y.eA t w)) (topEquiv_withChain S c _ y).symm)
end Inhabitant
def MultTied {X0 : BaseLevelRowSide D} (Y : RowsTie R F X0) : Prop := Function.Surjective Y.tup ∧ Nonempty (MultTie Y.sharp)
namespace MultTie
variable {Y : SideTie R F tup b S} (M : MultTie Y)
def row (t : T) (j : ℕ) : S.Mult (tup t) j →ₗ[ℂ] MMap (R.MY j) := toMM R t j ∘ₗ M.eM t j
theorem range_row (t : T) {j : ℕ} (h0 : 0 < j) (hj : j < D.R.m) : LinearMap.range (M.row t j) = multAt R (R.levR F b) t j := by
  rw [row, LinearMap.range_comp, M.eM_range t j h0 hj, map_lvlPart]
end MultTie
namespace MultTied
variable {X0 : BaseLevelRowSide D} {Y : RowsTie R F X0}
end MultTied
example (t : T) (j : ℕ) : lvlPart R R.triv t j = ⊤ := by
  rw [lvlPart, ← range_toMM, LinearMap.range_eq_map, Submodule.comap_map_eq_of_injective (toMM_injective R t j)]
example {X0 : BaseLevelRowSide D} {Y : RowsTie R F X0} (M : MultTie Y.sharp) (t : T) (j : ℕ) (h0 : 0 < j) (hj : j + 1 < D.R.m)
    (x : D.what₂.Mult (Y.tup t) (j + 1)) : M.eM t j (D.what₂.io (Y.tup t) j x) = R.ioY t j (M.eM t (j + 1) x) :=
  M.io_mid t j h0 hj x
example {Y : SideTie R F tup b S} (M : MultTie Y) (h : Nat.card (F.lvl b).P = 6) (t : T) (x : S.Mult (tup t) 1) (hx : ‖x‖ = 1) :
    ipCC R t 1 (M.eM t 1 x) (M.eM t 1 x) = 6 := by
  rw [M.eM_inner t 1 one_pos D.R.two_le_m, inner_self_eq_norm_sq_to_K, hx, RealDat.nP, h]
  simp
example {Y : SideTie R F tup b S} (t : T) [Subsingleton (S.Mult (tup t) 1)] (h : multAt R (R.levR F b) t 1 ≠ ⊥) :
    IsEmpty (MultTie Y) := ⟨fun M => h (by
  rw [← M.range_row t one_pos D.R.two_le_m, LinearMap.range_eq_bot]
  exact LinearMap.ext fun x => by rw [Subsingleton.elim x 0, map_zero, map_zero])⟩
end GlobalTheory.Mem.Th
end


