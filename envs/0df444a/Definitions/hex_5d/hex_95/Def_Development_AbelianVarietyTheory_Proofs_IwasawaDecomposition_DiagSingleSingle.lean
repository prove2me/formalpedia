-- Prove2me | Definitions.hex_5d.hex_95.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DiagSingleSingle
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DiagSingleSingle
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T07:20:48.119174+00:00
-- url     : https://prove2.me/theorems/5d951e7d-ef9f-57c7-b6c2-3cd7a9579eee
-- title:
--   Diag Single Single
-- statement:
--   Definitions and structural lemmas for Diag Single Single, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DiagSingleSingle.lean

import Mathlib
import Definitions.hex_9e.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RootOfUnityEightQMemCoeffGaloisSubfield
import Definitions.hex_ce.hex_a3.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Spaces
import Definitions.hex_78.hex_6c.Def_Formalism_SharpRestriction_InertJacobiLevels_HostFam
import Definitions.hex_9b.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NegOneNormFromCmFieldFiniteAdelesStatement
import Definitions.hex_5a.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasSignatureDiagonalSgn
import Theorems.hex_75.hex_73.Thm_Formalism_BasicNotions_Ranks_N_zero
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_4e.hex_f1.Thm_GlobalTheory_Mem_Pre_T_prime
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_ab.hex_0e.Thm_GlobalTheory_T_neg_one_norm_from_cmField_finiteAdeles
import Theorems.hex_ad.hex_f8.Thm_GlobalTheory_stdSpace_sigOK_count
import Theorems.hex_75.hex_82.Thm_P2M_Formalism_BasicNotions_Examples__diag_congr_3bcbdc2a3fa9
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
import Theorems.hex_a1.hex_e1.Thm_P2M_Formalism_BasicNotions_Examples__star_isIntegral_8bceb60418dc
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
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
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
namespace GlobalTheory.Mem.DiagSp
open Formalism.BasicNotions Formalism.BasicNotions.Examples₂ NumberField IsDedekindDomain
open scoped TensorProduct
section General
variable {E : Type} [Field E] [NumberField E] [StarRing E]
def cut (N p : ℕ) : Fin N → Bool := fun i => decide (p ≤ (i : ℕ))
theorem card_cut_false (N p : ℕ) (h : p ≤ N) :
    (Finset.univ.filter fun i => cut N p i = false).card = p := by
  have : (Finset.univ.filter fun i => cut N p i = false) =
      (Finset.univ.filter fun i : Fin N => (i : ℕ) < p) := by
    ext i; simp [cut]
  rw [this, Fin.card_filter_val_lt]
  omega
theorem card_cut_true (N p : ℕ) (h : p ≤ N) :
    (Finset.univ.filter fun i => cut N p i = true).card = N - p := by
  have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin N)))
    (fun i => cut N p i = false)
  rw [card_cut_false N p h, Finset.card_univ, Fintype.card_fin] at h1
  have : (Finset.univ.filter fun i => cut N p i = true) =
      (Finset.univ.filter fun i => ¬ cut N p i = false) := by
    ext i; simp
  rw [this]
  omega
def signSpace (hstar : ∀ x : E, IsIntegral ℤ x → IsIntegral ℤ (star x)) (N : ℕ) (neg : Fin N → Bool) :
    HSpace E :=
  stdSpace hstar N neg (Finset.univ.filter fun i => neg i = false).card
    (Finset.univ.filter fun i => neg i = true).card
theorem signSpace_sigOK (hstar : ∀ x : E, IsIntegral ℤ x → IsIntegral ℤ (star x)) (N : ℕ)
    (neg : Fin N → Bool) : (signSpace hstar N neg).SigOK :=
  GlobalTheory.stdSpace_sigOK_count E hstar N neg
theorem signSpace_cut_sig (hstar : ∀ x : E, IsIntegral ℤ x → IsIntegral ℤ (star x)) (N p : ℕ)
    (h : p ≤ N) (τ : E →+* ℂ) : (signSpace hstar N (cut N p)).sig τ = (p, N - p) :=
  Prod.ext (card_cut_false N p h) (card_cut_true N p h)
def extTo (n N : ℕ) : (Fin n → E) →ₗ[E] (Fin N → E) where
  toFun x := fun i => if h : (i : ℕ) < n then x ⟨i, h⟩ else 0
  map_add' x y := by
    funext i
    simp only [Pi.add_apply]
    split_ifs <;> simp
  map_smul' c x := by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> simp
theorem extTo_of_le (n N : ℕ) (x : Fin n → E) (i : Fin N) (h : n ≤ (i : ℕ)) : extTo n N x i = 0 := by
  simp [extTo, not_lt.2 h]
theorem extTo_castLE (n N : ℕ) (hn : n ≤ N) (x : Fin n → E) (i : Fin n) :
    extTo n N x (Fin.castLE hn i) = x i := by
  simp [extTo]
theorem extTo_isom (n N : ℕ) (hn : n ≤ N) (neg : Fin n → Bool) (neg' : Fin N → Bool)
    (hneg : ∀ i, neg' (Fin.castLE hn i) = neg i) (x y : Fin n → E) :
    diagForm N neg' (extTo n N x) (extTo n N y) = diagForm n neg x y := by
  rw [diagForm_apply, diagForm_apply]
  symm
  refine Finset.sum_of_injOn (Fin.castLE hn) (Fin.castLE_injective hn).injOn
    (fun _ _ => Finset.mem_univ _) ?_ ?_
  · intro i _ hi
    have : n ≤ (i : ℕ) := by
      by_contra hlt
      exact hi ⟨⟨i, not_le.1 hlt⟩, by simp, Fin.ext rfl⟩
    rw [extTo_of_le n N y i this, mul_zero]
  · intro i _
    rw [extTo_castLE, extTo_castLE, hneg]
theorem diag_single_single (N : ℕ) (neg : Fin N → Bool) (i j : Fin N) (a b : E) :
    diagForm N neg (Pi.single i a) (Pi.single j b) =
      if (i : ℕ) = j then star a * sgn (neg i) * b else 0 := by
  rw [diagForm_single_left]
  by_cases h : i = j
  · subst h; simp
  · have h' : ¬ (i : ℕ) = j := fun e => h (Fin.ext e)
    simp [h, h']
theorem diag_ext_single (n N : ℕ) (neg : Fin N → Bool) (x : Fin n → E) (j : Fin N) (b : E)
    (h : n ≤ (j : ℕ)) : diagForm N neg (extTo n N x) (Pi.single j b) = 0 := by
  rw [diagForm_single_right, extTo_of_le n N x j h]
  simp
theorem ortho_sign (N : ℕ) (b : Bool) : Formalism.HermitianLatticesTheory.IsOrthoLattice
    (if b then -(diagForm (E := E) N (fun _ => b)) else diagForm (E := E) N (fun _ => b)) (stdLat N) N := by
  refine ⟨Pi.basisFun E (Fin N), (Pi.basisFun E (Fin N)).linearIndependent,
    (Pi.basisFun E (Fin N)).span_eq, rfl, fun i j => ?_⟩
  rw [Pi.basisFun_apply, Pi.basisFun_apply]
  cases b
  · simp only [Bool.false_eq_true, if_false]
    rw [diagForm_single]
    simp [sgn]
  · simp only [if_true, LinearMap.neg_apply]
    rw [diagForm_single]
    split_ifs <;> simp [sgn]
theorem sign_congr {A : Type} [CommRing A] (σ : A →+* A) (ι : E →+* A) (y : A) (hy : σ y * y = -1)
    (hstar : ∀ x : E, IsIntegral ℤ x → IsIntegral ℤ (star x)) (N : ℕ) (s t : Fin N → Bool) :
    ∃ g : GL (Fin N) A, Formalism.UG.cT σ (g : Matrix (Fin N) (Fin N) A) *
      Matrix.map (m := Fin N) (n := Fin N) (signSpace hstar N s).gram ι * (g : Matrix (Fin N) (Fin N) A) =
      Matrix.map (m := Fin N) (n := Fin N) (signSpace hstar N t).gram ι := by
  have hyu : y * (-(σ y)) = 1 := by rw [mul_neg, mul_comm, hy, neg_neg]
  have hg : ∀ s : Fin N → Bool, Matrix.map (m := Fin N) (n := Fin N) (signSpace hstar N s).gram ι =
      Matrix.diagonal fun i : Fin N => (sgn (s i) : A) := by
    intro s
    ext i j
    refine (congrArg ι (stdSpace_gram_apply hstar N s _ _ i j)).trans ?_
    change ι (if i = j then (sgn (s i) : E) else 0) = if i = j then (sgn (s i) : A) else 0
    by_cases h : i = j <;> simp [h, map_sgn]
  refine ⟨diagUnit (fun i => if s i = t i then 1 else y) (fun i => if s i = t i then 1 else -(σ y))
    (fun i => by split_ifs <;> simp [hyu]), ?_⟩
  rw [hg, hg, diagUnit_val]
  refine diag_congr σ _ _ _ fun i => ?_
  cases hs : s i <;> cases ht : t i <;> simp [sgn, hy]
end General
section Ranks
variable (R : Ranks)
def pY (j : ℕ) : ℕ := R.rankY j - (R.m - j) / 2
theorem rankY_zero : R.rankY 0 = R.k + 2 * R.rS + 1 := by
  obtain ⟨c, hc⟩ := R.m_even
  have := R.two_le_m
  simp only [Ranks.rankY, Ranks.r, Ranks.rS]
  omega
theorem pY_zero : pY R 0 = R.k + R.rS := by
  obtain ⟨c, hc⟩ := R.m_even
  have := R.two_le_m
  simp only [pY, Ranks.rankY, Ranks.r, Ranks.rS]
  omega
theorem N_zero : R.N 0 = R.k := by simp [Ranks.N]
theorem N_le_pY (j : ℕ) (hj : j < R.m) : R.N j ≤ pY R j := by
  simp only [pY, Ranks.rankY, Ranks.r, Ranks.N, mul_add]
  omega
theorem N_top : R.N R.m = R.rankY R.m + 1 := by
  have := R.two_le_m
  simp only [Ranks.rankY, Ranks.r, Ranks.N, mul_add]
  omega
def idxP (i : Fin R.rS) : Fin (R.rankY 0) := ⟨R.k + i, by have := rankY_zero R; omega⟩
def idxM (i : Fin R.rS) : Fin (R.rankY 0) := ⟨R.k + R.rS + i, by have := rankY_zero R; omega⟩
def idxZ : Fin (R.rankY 0) := ⟨R.k + 2 * R.rS, by have := rankY_zero R; omega⟩
theorem cut_idxP (i : Fin R.rS) : cut _ (pY R 0) (idxP R i) = false := by
  simp [cut, idxP, pY_zero]
theorem cut_idxM (i : Fin R.rS) : cut _ (pY R 0) (idxM R i) = true := by
  simp [cut, idxM, pY_zero]
theorem cut_idxZ : cut _ (pY R 0) (idxZ R) = true := by
  simp only [cut, idxZ, pY_zero, decide_eq_true_eq]; omega
variable {E : Type} [Field E] [NumberField E] [StarRing E]
def hypVec (a b : E) (i : Fin R.rS) : Fin (R.rankY 0) → E :=
  Pi.single (idxP R i) a + Pi.single (idxM R i) b
theorem hypVec_hypVec (a b c d : E) (i j : Fin R.rS) :
    diagForm _ (cut _ (pY R 0)) (hypVec R a b i) (hypVec R c d j) =
      if i = j then star a * c - star b * d else 0 := by
  simp only [hypVec, map_add, LinearMap.add_apply, diag_single_single, cut_idxP, cut_idxM]
  have hi := i.isLt
  have hj := j.isLt
  have e1 : ¬ ((idxP R i : ℕ) = idxM R j) := by simp only [idxP, idxM]; omega
  have e2 : ¬ ((idxM R i : ℕ) = idxP R j) := by simp only [idxP, idxM]; omega
  rw [if_neg e1, if_neg e2]
  by_cases h : i = j
  · subst h
    simp [sgn, sub_eq_add_neg]
  · have h' : (i : ℕ) ≠ j := fun e => h (Fin.ext e)
    have e3 : ¬ ((idxP R i : ℕ) = idxP R j) := by simp only [idxP]; omega
    have e4 : ¬ ((idxM R i : ℕ) = idxM R j) := by simp only [idxM]; omega
    rw [if_neg e3, if_neg e4, if_neg h]
    simp
theorem ext_hypVec (x : Fin (R.N 0) → E) (a b : E) (i : Fin R.rS) :
    diagForm _ (cut _ (pY R 0)) (extTo (R.N 0) (R.rankY 0) x) (hypVec R a b i) = 0 := by
  rw [hypVec, map_add, diag_ext_single, diag_ext_single, add_zero]
  · simp only [idxM, N_zero]; omega
  · simp only [idxP, N_zero]; omega
theorem z_hypVec (c a b : E) (i : Fin R.rS) :
    diagForm _ (cut _ (pY R 0)) (Pi.single (idxZ R) c) (hypVec R a b i) = 0 := by
  have hi := i.isLt
  rw [hypVec, map_add, diag_single_single, diag_single_single, if_neg, if_neg, add_zero]
  · simp only [idxM, idxZ]; omega
  · simp only [idxP, idxZ]; omega
end Ranks
section Main
variable (R : Ranks) {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E]
  [Algebra F E] (cm : CMData F E) (T : ℕ) (hT : T.Prime) (pz : E) (hpz : star pz * pz = T)
  (vn : ℕ → Bool)
def spY (j : ℕ) : HSpace E := signSpace star_isIntegral (R.rankY j) (cut _ (pY R j))
def spW (j : ℕ) : HSpace E := signSpace star_isIntegral (R.rankY 0) (cut _ (R.k + j - 1))
def spacesStd : Spaces R F E where
  cm := cm
  T := T
  T_prime := hT
  X := fun j => posSpace star_isIntegral (R.N j)
  X_sig := fun j => posSpace_sigOK _ _
  X_rank := fun _ _ => rfl
  X_def := fun _ _ _ => Or.inl rfl
  X' := posSpace star_isIntegral (R.rankY R.m)
  X'_sig := posSpace_sigOK _ _
  X'_rank := rfl
  iX' := extTo (R.rankY R.m) (R.N R.m)
  iX'_isom := fun x y => extTo_isom _ _ (by rw [N_top]; omega) (fun _ => false) (fun _ => false)
    (fun _ => rfl) x y
  z := Pi.single (⟨R.rankY R.m, by rw [N_top]; omega⟩ : Fin (R.N R.m)) 1
  z_anis := by
    refine ne_of_eq_of_ne (diag_single_single _ (fun _ => false) _ _ 1 1) ?_
    simp [sgn]
  z_orth := fun x => diag_ext_single _ _ (fun _ => false) x _ 1 le_rfl
  Y := spY R
  Y_sig := fun _ => signSpace_sigOK _ _ _
  Y_rank := fun _ _ => rfl
  iXY := fun j => extTo (R.N j) (R.rankY j)
  iXY_isom := fun j hj x y => extTo_isom _ _ ((N_le_pY R j hj).trans (Nat.sub_le _ _))
    (fun _ => false) (cut _ (pY R j)) (fun i => by
      have := N_le_pY R j hj
      have := i.isLt
      simp only [cut, Fin.val_castLE, decide_eq_false_iff_not]
      omega) x y
  eYm := LinearEquiv.refl E (Fin (R.rankY R.m) → E)
  eYm_isom := fun x y => by
    have : cut (R.rankY R.m) (pY R R.m) = fun _ => false := by
      funext i
      have := i.isLt
      simp only [cut, pY, decide_eq_false_iff_not, Nat.sub_self, Nat.zero_div, Nat.sub_zero]
      exact not_le.2 this
    change diagForm _ (cut (R.rankY R.m) (pY R R.m)) x y = diagForm _ (fun _ => false) x y
    rw [this]
  zm := Pi.single (idxZ R) pz
  zm_norm := by
    refine (diag_single_single _ (cut _ (pY R 0)) _ _ pz pz).trans ?_
    rw [if_pos rfl, cut_idxZ, ← hpz]
    simp [sgn]
  zm_orth := fun x => diag_ext_single _ _ (cut _ (pY R 0)) x _ pz (by simp only [idxZ, N_zero]; omega)
  hypE := hypVec R 1 1
  hypF := hypVec R (1 / 2) (-(1 / 2))
  hyp_ee := fun i j => (hypVec_hypVec R _ _ _ _ i j).trans (by simp)
  hyp_ff := fun i j => (hypVec_hypVec R _ _ _ _ i j).trans (by simp)
  hyp_ef := fun i j => (hypVec_hypVec R _ _ _ _ i j).trans (by
    split_ifs
    · rw [star_one]; norm_num
    · rfl)
  hyp_orthX := fun i x => ⟨ext_hypVec R x _ _ i, ext_hypVec R x _ _ i⟩
  hyp_orthz := fun i => ⟨z_hypVec R _ _ _ i, z_hypVec R _ _ _ i⟩
  baseSpace_signature_eq := fun τ => by
    rw [spY, signSpace_cut_sig _ _ (pY R _) (Nat.sub_le _ _)]
    have h1 := pY_zero R
    have h2 := rankY_zero R
    refine Prod.ext h1 ?_
    change R.rankY 0 - pY R 0 = R.rS + 1
    omega
  W := spW R
  W_sig := fun _ => signSpace_sigOK _ _ _
  W_rank := fun _ _ _ => by
    change R.rankY 0 = R.r
    simp [Ranks.rankY]
  W_sigval := fun j h1 h2 τ => by
    have h : R.rankY 0 = R.k + R.m - 1 := by simp [Ranks.rankY, Ranks.r]
    rw [spW, signSpace_cut_sig _ _ _ (by omega)]
    refine Prod.ext rfl ?_
    change R.rankY 0 - (R.k + j - 1) = R.m - j
    omega
  baseSpace_isometric_graded := fun j _ _ => by
    obtain ⟨y, hy⟩ := GlobalTheory.T.neg_one_norm_from_cmField_finiteAdeles F E cm
    obtain ⟨g, hg⟩ := sign_congr (Formalism.UG.sigR cm.sig (FiniteAdeleRing (𝓞 F) F))
      (Formalism.UG.inclE (FiniteAdeleRing (𝓞 F) F)) y hy star_isIntegral (R.rankY 0) (cut _ (pY R 0))
      (cut _ (R.k + j - 1))
    exact ⟨Equiv.refl _, g, hg⟩
  V := fun j => signSpace star_isIntegral R.nV (fun _ => vn j)
  V_sig := fun _ => signSpace_sigOK _ _ _
  V_rank := fun _ _ _ => rfl
  Vneg := vn
  V_std := fun j _ _ => ortho_sign R.nV (vn j)
end Main
end GlobalTheory.Mem.DiagSp
open Formalism.BasicNotions NumberField IsDedekindDomain GlobalTheory.Mem
open scoped TensorProduct
end


