-- Prove2me | Definitions.hex_78.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FillPreservesIdempotent
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FillPreservesIdempotent
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T13:35:44.866248+00:00
-- url     : https://prove2.me/theorems/786f8c8a-5da5-54f7-b319-42e66cde4c8a
-- title:
--   Fill Preserves Idempotent
-- statement:
--   Definitions and structural lemmas for Fill Preserves Idempotent, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FillPreservesIdempotent.lean

import Mathlib
import Definitions.hex_43.hex_2e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ChebotarevDegreeOneIffCheb_897d6ff5a2cb8115
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_5d.hex_21.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__TrivialOnInertiaOfUnr_d5f82434e8467b70
import Definitions.hex_de.hex_03.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__AbsPowOneNotIsAlgRat_164ae9f77981016f
import Definitions.hex_1b.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DenseFrobeniusSplitPlaces
import Definitions.hex_1b.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIsSemisimplificationOf
import Definitions.hex_7a.hex_10.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CharpolyEqOfSemisimplification
import Definitions.hex_ec.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsobaricDiscreteSelfDualMultOneOfIsobaricSumMult
import Definitions.hex_f9.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SatakeParametersOfTwist
import Definitions.hex_bd.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SplitPlaceGoodSignature
import Theorems.hex_26.hex_b0.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_sum
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_69.hex_73.Thm_GlobalTheory_CuspRep_CG_IsLoc_loc
import Theorems.hex_86.hex_a1.Thm_GlobalTheory_CuspRep_CG_hasCentChar_mk
import Theorems.hex_ee.hex_27.Thm_GlobalTheory_CuspRep_CG_hasSat_mk
import Theorems.hex_e2.hex_c2.Thm_GlobalTheory_CuspRep_lie_apply
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_1e.hex_7a.Thm_GlobalTheory_SpehRigid_spehLoc_eq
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
import Theorems.hex_a1.hex_9b.Thm_Reformulated_TransposeInverseTheory_coe_transposeInv
import Theorems.hex_69.hex_6f.Thm_Reformulated_TransposeInverseTheory_transposeInv_symm
import Theorems.hex_3a.hex_fb.Thm_Reformulated_TransposeInverseTheory_transposeInv_transposeInv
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
attribute [local simp] GlobalTheory.CMVal.coe_latticeSub
attribute [local simp] GlobalTheory.CuspRep.CG.hasCentChar_mk
attribute [local simp] GlobalTheory.CuspRep.CG.hasSat_mk
attribute [local simp] GlobalTheory.CuspRep.lie_apply
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.LGrp.checkFun_apply
attribute [local simp] GlobalTheory.LGrp.checkFun_checkFun
attribute [local simp] GlobalTheory.LGrp.lFactor_singleton
attribute [local simp] GlobalTheory.LGrp.lFactor_zero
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
attribute [local simp] Reformulated.TransposeInverseTheory.coe_transposeInv
attribute [local simp] Reformulated.TransposeInverseTheory.transposeInv_symm
attribute [local simp] Reformulated.TransposeInverseTheory.transposeInv_transposeInv


set_option autoImplicit false
noncomputable section
namespace GlobalTheory.RowPar
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial NumberField IsDedekindDomain Filter
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} {N : NData R H what₂}
variable (A : NAut N)
def redAt (i : N.Loc) {w : what₂.places.Pl} (h : N.w i = w) :
    N.O i →+* Fb (what₂.places.resChar w) (what₂.places.resChar_prime w) :=
  (fbCast (h ▸ N.w_l i) (what₂.places.resChar_prime w) (N.lPrime i).out).symm.toRingHom.comp
    ((A.kFbar i).comp (IsLocalRing.residue (N.O i)))
def LocWIndep : Prop := ∀ i i' σ w, IsSplitPl H w → A.locW i σ w = A.locW i' σ w
def LocWIndepAt : Prop := ∀ i i', N.w i = N.w i' → ∀ σ w, IsSplitPl H w → A.locW i σ w = A.locW i' σ w
def RedIndep : Prop := ∀ (w : what₂.places.Pl) (i i' : N.Loc) (h : N.w i = w) (h' : N.w i' = w) (x : N.O i) (x' : N.O i'),
  iotaO N A i x = iotaO N A i' x' → redAt A i h x = redAt A i' h' x'
variable {A}
section Residual
variable (A) (B₀ : what₂.places.Pl → ValuationSubring ℂ)
  (κ : ∀ w, B₀ w →+* Fb (what₂.places.resChar w) (what₂.places.resChar_prime w))
def LiesOverAt (w : what₂.places.Pl) : Prop := ∀ x, 0 ≤ what₂.places.val w x ↔ what₂.embLL x ∈ B₀ w
def RedTie : Prop := ∀ i (x : N.O i), ∃ h : iotaO N A i x ∈ B₀ (N.w i), κ (N.w i) ⟨_, h⟩ = redAt A i rfl x
def IsRbar (σ : what₂.FT) (w : what₂.places.Pl)
    (r : G H.E N.Om →* GL (Fin R.r) (Fb (what₂.places.resChar w) (what₂.places.resChar_prime w))) : Prop :=
  IsSSRep r ∧ IsOpen (r.ker : Set (G H.E N.Om)) ∧ ∃ i Sig, HasParamW N A i σ Sig ∧
    ∀ᶠ v in cofinite, IsSplitPl H v → ∀ (B : ValuationSubring N.Om) (s : G H.E N.Om),
      IsPlaceOver (F := H.E) B v → IsFrob (F := H.E) B (normV v) s →
      ∃ p : (B₀ w)[X], p.map (B₀ w).subtype = galPol A (A.lpTw (isoLoc N A Sig v) ((1 - (R.r : ℝ)) / 2)) ∧
        (r s : Matrix (Fin R.r) (Fin R.r) _).charpoly = p.map (κ w)
open Classical in

def rbarOf (σ : what₂.FT) (w : what₂.places.Pl) :
    G H.E N.Om →* GL (Fin R.r) (Fb (what₂.places.resChar w) (what₂.places.resChar_prime w)) :=
  if h : ∃ r, IsRbar A B₀ κ σ w r then h.choose else 1
theorem rbarOf_open (σ : what₂.FT) (w : what₂.places.Pl) : IsOpen ((rbarOf A B₀ κ σ w).ker : Set (G H.E N.Om)) := by
  unfold rbarOf
  split_ifs with h
  · exact h.choose_spec.2.1
  · simp
variable {A B₀ κ}
end Residual
variable (A)
def FrobFam (i : N.Loc) (f : PlE H → ℂ[X]) : Prop :=
  ∃ F : Qbar (N.l i) → G H.E N.Om → Qbar (N.l i), (∀ z, Continuous (F z)) ∧
    ∀ᶠ w in cofinite, ∀ (B : ValuationSubring N.Om) (σ : G H.E N.Om), IsPlaceOver (F := H.E) B w →
      IsFrob (F := H.E) B (normV w) σ → ∀ z, A.iotaQC i (F z σ) = (f w).eval (A.iotaQC i z)
variable {A}
open GlobalTheory.RowTie
variable (A) in

def IsCohSum (n : ℕ) (Sig : List (Formalism.BasicNotions.Part A.CG)) : Prop :=
  (∀ p ∈ Sig, A.csd p.π) ∧ ∀ p ∈ Sig, ∀ τ, (A.infG p.π τ).Nodup ∧
    ∀ z ∈ A.infG p.π τ, ∃ k : ℤ, z = (k : ℂ) + ((n : ℂ) - (p.d : ℂ)) / 2
section Cusp
open GlobalTheory.CuspRep
variable [IsTotallyComplex H.E]
variable (A) in

def ReadsCusp (e : ∀ a, A.CG a → CG H.E a) : Prop :=
  (∀ a, 1 ≤ a → Function.Injective (e a)) ∧ (∀ a π, 1 ≤ a → (e a π).IsUnitary) ∧
    ∀ a π w, 1 ≤ a → A.unr (A.locG π w) → ∃ B : Multiset ℂˣ, (e a π).HasSat w B ∧
      A.frobEig (A.locG π w) = B.map fun b => ((b⁻¹ : ℂˣ) : ℂ)
end Cusp
variable (A)
def shape (Sig : List (Formalism.BasicNotions.Part A.CG)) : Multiset (ℕ × ℕ) := Multiset.ofList (Sig.map fun p => (p.a, p.d))
def IsRowPar (σ : what₂.FT) (Sig : List (Formalism.BasicNotions.Part A.CG)) : Prop :=
  (∃ i, HasParamW N A i σ Sig) ∧ IsCohSum A R.r Sig
open Classical in

def bcOf (σ : what₂.FT) : Multiset (ℕ × ℕ) :=
  if h : ∃ Sig, IsRowPar A σ Sig then shape A h.choose else {(R.r, 1)}
theorem bcOf_pos (σ : what₂.FT) : ∀ p ∈ bcOf A σ, 0 < p.1 ∧ 0 < p.2 := by
  unfold bcOf
  split_ifs with h
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 (Multiset.mem_coe.1 hp)
    obtain ⟨⟨i, hi⟩, -⟩ := h.choose_spec
    exact hi.1 q hq
  · intro p hp
    rw [Multiset.mem_singleton.1 hp]
    have := R.two_le_m
    have := R.m_add_three_le_k
    exact ⟨by unfold Ranks.r; omega, one_pos⟩
theorem bcOf_sum (σ : what₂.FT) : ((bcOf A σ).map fun p => p.1 * p.2).sum = R.r := by
  unfold bcOf
  split_ifs with h
  · obtain ⟨⟨i, hi⟩, -⟩ := h.choose_spec
    rw [shape, Multiset.map_coe, Multiset.sum_coe, List.map_map]
    exact hi.2.1
  · simp
variable {A}
variable (A)
def IsPar (Sig : List (Formalism.BasicNotions.Part A.CG)) : Prop :=
  (∀ p ∈ Sig, 1 ≤ p.a ∧ 1 ≤ p.d ∧ A.csd p.π) ∧
  (Sig.map fun p => ((⟨p.a, p.π⟩ : Σ a, A.CG a), p.d)).Nodup ∧ rankIso N A Sig = R.r ∧
  ∀ k v, (A.items₂ k (A.plGw k v) (isoLoc N A Sig (A.plGw k v))).Monic ∧
    (A.items₂ k (A.plGw k v) (isoLoc N A Sig (A.plGw k v))).natDegree = R.r
def Par : Type := {Sig // IsPar A Sig}
def locPar (σ : Par A) (w : PlE H) : A.LP w := isoLoc N A σ.1 w
def labPar (k : Fin 2) (σ : Par A) (v : N.PlG k) : (ZMod (H.g k))[X] :=
  A.items₂ k (A.plGw k v) (locPar A σ (A.plGw k v))
theorem lpDim_twSum (L : List ((Σ a : ℕ, A.CG a) × ℝ)) (w : PlE H) :
    A.lpDim (twSum N A L w) = (L.map fun p => p.1.1).sum := by
  induction L with
  | nil => exact A.lpDim_zero w
  | cons p L ih =>
    refine (A.lpDim_sum _ _).trans (congrArg₂ (· + ·) ?_ ih)
    rw [A.lpDim_tw, A.locG_dim]
theorem lpDim_isoLoc (Sig : List (Formalism.BasicNotions.Part A.CG)) (w : PlE H) : A.lpDim (isoLoc N A Sig w) = rankIso N A Sig := by
  induction Sig with
  | nil => exact A.lpDim_zero w
  | cons p L ih =>
    refine (A.lpDim_sum _ _).trans (congrArg₂ (· + ·) ?_ ih)
    rw [GlobalTheory.SpehRigid.spehLoc_eq, lpDim_twSum, GlobalTheory.SpehRigid.flat, List.map_map]
    simp [Function.comp_def, mul_comm]
structure Spec (M : Type) [AddCommGroup M] [Module ℂ M] where

  I : Type

  tp : I → Submodule ℂ M

  loc : I → ∀ w, A.LP w

  sat : I → PlE H → Multiset ℂ

  inf : (H.E →+* ℂ) → Multiset ℂ
namespace Spec
def ofLoc (i : N.Loc) : Spec A (what₂.Mt (N.mu i) (N.j i)) := ⟨A.AV i, A.typeV i, A.locV i, A.satV i, A.infWt i⟩
variable {A} {M : Type} [AddCommGroup M] [Module ℂ M] (S S' : Spec A M)
def IsBC (n : ℕ) (P : S.I) (Pa : List (Formalism.BasicNotions.Part A.CG)) : Prop :=
  (∀ p ∈ Pa, 1 ≤ p.a ∧ 1 ≤ p.d ∧ A.csd p.π) ∧
  (Pa.map fun p => ((⟨p.a, p.π⟩ : Σ a, A.CG a), p.d)).Nodup ∧
  rankIso N A Pa = n ∧
  (∀ w, IsSplitPl H w → isoLoc N A Pa w = S.loc P w) ∧
  (∀ w, ¬ IsSplitPl H w → A.unr (isoLoc N A Pa w) ∧ A.frobEig (isoLoc N A Pa w) = ubc n (S.sat P w)) ∧
  ∀ τ, isoInf N A Pa τ = S.inf τ
def part (n : ℕ) (T : List (Formalism.BasicNotions.Part A.CG) → List (Formalism.BasicNotions.Part A.CG)) (L : ∀ w, A.LP w) : Submodule ℂ M :=
  ⨆ P ∈ {P | ∃ Sig, (∀ w, isoLoc N A Sig w = L w) ∧ S.IsBC n P (T Sig)}, S.tp P
def Sub : Prop := S.inf = S'.inf ∧ ∀ P, ∃ Q, S.tp P = S'.tp Q ∧ S.loc P = S'.loc Q ∧ S.sat P = S'.sat Q
end Spec
variable {A} (S : ∀ μ j, Spec A (what₂.Mt μ j)) (T : ∀ μ, Spec A (what₂.Amb μ)) (c : what₂.Tup → ℕ → A.CG 1)
def mtPar (μ : what₂.Tup) (j : ℕ) (σ : Par A) : Submodule ℂ (what₂.Mt μ j) :=
  (S μ j).part R.nV (fun Sig => twistIso N A (Sig ++ [⟨1, c μ j, R.t⟩]) A.etaTinv) (locPar A σ)
def ambPar (μ : what₂.Tup) (σ : Par A) : Submodule ℂ (what₂.Amb μ) :=
  (T μ).part (R.r + R.m * R.t) (fun Sig => Sig ++ (List.range' 1 R.m).map fun j => ⟨1, c μ j, R.t⟩) (locPar A σ)
def SpecTie : Prop := ∀ i, (S (N.mu i) (N.j i)).Sub (Spec.ofLoc A i) ∧ (Spec.ofLoc A i).Sub (S (N.mu i) (N.j i)) ∧
  c (N.mu i) (N.j i) = A.muC i
variable (B₀ : what₂.places.Pl → ValuationSubring ℂ)
  (κ : ∀ w, B₀ w →+* Fb (what₂.places.resChar w) (what₂.places.resChar_prime w))
def fill (X : NTypes A) : NTypes A :=
  { X with
    bc := bcOf A
    bc_pos := bcOf_pos A
    bc_sum := bcOf_sum A
    rbar := rbarOf A B₀ κ
    rbar_open := rbarOf_open A B₀ κ
    Par := Par A
    labPar := labPar A
    labPar_monic := fun k σ v => σ.2.2.2.2 k v
    locPar := locPar A
    locPar_dim := fun σ w => (lpDim_isoLoc A σ.1 w).trans σ.2.2.2.1
    labPar_def := fun _ _ _ => rfl
    MtPar := mtPar S c
    AmbPar := ambPar T c }
variable {S c}
end GlobalTheory.RowPar
end


