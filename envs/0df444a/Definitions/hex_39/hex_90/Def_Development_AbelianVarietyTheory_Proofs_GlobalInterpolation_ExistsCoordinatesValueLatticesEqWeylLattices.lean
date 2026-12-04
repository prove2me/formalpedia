-- Prove2me | Definitions.hex_39.hex_90.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsCoordinatesValueLatticesEqWeylLattices
-- name    : Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsCoordinatesValueLatticesEqWeylLattices
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T00:59:26.680432+00:00
-- url     : https://prove2.me/theorems/3990fbde-bad3-592e-a95c-5d8840c02871
-- title:
--   Exists Coordinates Value Lattices Eq Weyl Lattices
-- statement:
--   Definitions and structural lemmas for Exists Coordinates Value Lattices Eq Weyl Lattices, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExistsCoordinatesValueLatticesEqWeylLattices.lean

import Mathlib
import Definitions.hex_ab.hex_34.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_KerIsTerm
import Definitions.hex_4f.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LevelChainSharpColumnValuationOfPointKernelLiftL
import Definitions.hex_76.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemClosureIff
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_62.hex_01.Thm_Formalism_L2_Col_CoordAt_comp
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_fe.hex_6d.Thm_Formalism_L2_Host_HChar_val_eq
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_b2.hex_bd.Thm_Formalism_MainNotions_product_first_zeroth_parts_natW_wSh
import Theorems.hex_a0.hex_27.Thm_GlobalTheory_BranchFormula_expOf_apply
import Theorems.hex_81.hex_99.Thm_GlobalTheory_BranchFormula_splitLast_X_lastCol
import Theorems.hex_d1.hex_62.Thm_GlobalTheory_BranchFormula_splitLast_X_lastRow
import Theorems.hex_23.hex_37.Thm_GlobalTheory_BranchFormula_splitLast_X_up
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_de.hex_4c.Thm_GlobalTheory_TilClass_mem_ValC_iff
import Theorems.hex_b1.hex_d5.Thm_GlobalTheory_TilClass_polOf_fnOf_one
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
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.BranchFormula.expOf_apply
attribute [local simp] GlobalTheory.BranchFormula.splitLast_X_lastCol
attribute [local simp] GlobalTheory.BranchFormula.splitLast_X_lastRow
attribute [local simp] GlobalTheory.BranchFormula.splitLast_X_up
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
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
noncomputable section
namespace GlobalTheory.LvT.Built.ValLat
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Forms GlobalTheory.Mem.Col2
open Formalism.MainNotions.product_first_zeroth_parts (Ow blk IntSpan)
variable {D : D7} {u : D.what₂.Word} {B : Built.Dat D u} {i : ℕ} {sp : Split (B.J.A i) B.J.T} {M : PtModel B.ch i}
  (R : B.Real i sp M)
def jj (w : D.what₂.places.Pl) (v : B.ch.A.vT) : (M.Lc v).K →+* D.what₂.LL :=
  (B.emb (B.Z.tauOf w (B.pr v))).comp
    ((if B.Z.seenP w then RingHom.id B.E else starRingEnd B.E).comp (R.iK v).symm.toRingHom)
theorem jj_iK (w : D.what₂.places.Pl) (v : B.ch.A.vT) (x : B.E) :
    jj R w v (R.iK v x) = B.emb (B.Z.tauOf w (B.pr v)) (if B.Z.seenP w then x else star x) := by
  unfold jj
  split_ifs <;> simp [starRingEnd_apply]
variable (M) in

def co : M.Val →ₗ[ℂ] Pol ℂ D.what₂.Tau (D.R.N i) :=
  polOf (Gr B.emb D.what₂.embLL (D.R.N i)) (shiftOf (B.lam i)) (fr0 B.emb D.what₂.embLL (D.R.N i)) ∘ₗ M.Val.subtype
theorem co_of_eq {y : M.Val} {P : Pol ℂ D.what₂.Tau (D.R.N i)}
    (h : y.1 = fnOf (Gr B.emb D.what₂.embLL (D.R.N i)) (shiftOf (B.lam i)) 1 P) : co M y = P := by
  have := GlobalTheory.TilClass.polOf_fnOf_one B.emb D.what₂.embLL (shiftOf (B.lam i)) P
  rw [← h] at this
  exact this
include R in
theorem exists_pol (y : M.Val) : ∃ F : Formalism.L2.DIV.VV ℂ (B.lam i),
    y.1 = fnOf (Gr B.emb D.what₂.embLL (D.R.N i)) (shiftOf (B.lam i)) 1 F.1 := by
  have h : y.1 ∈ ValC (Gr B.emb D.what₂.embLL (D.R.N i)) (B.lam i) := R.val_eq ▸ y.2
  obtain ⟨F, hF⟩ := (GlobalTheory.TilClass.mem_ValC_iff B.emb D.what₂.embLL (B.lam i) _).1 h
  exact ⟨F, hF.symm⟩
include R in
theorem fn_co (y : M.Val) : y.1 = fnOf (Gr B.emb D.what₂.embLL (D.R.N i)) (shiftOf (B.lam i)) 1 (co M y) := by
  obtain ⟨F, hF⟩ := exists_pol R y
  rw [co_of_eq hF, hF]
variable (B i) in
theorem natW_lam (τ : D.what₂.Tau) : (B.ch.fm.lam i τ).natW = (B.lam i τ).natW := by
  have h := Formalism.MainNotions.product_first_zeroth_parts.natW_wSh (B.ch.fm.lam i τ) ((i : ℤ) * (((D.R.t + 1) / 2 : ℕ) : ℤ))
  rw [← h]
  rfl
include R in
theorem co_range : LinearMap.range (co M) = Formalism.MainNotions.product_first_zeroth_parts.CSpan (B.ch.fm.lam i) := by
  have hd : ∀ τ, delSq ℂ _ (B.ch.fm.lam i τ) = delSq ℂ _ (B.lam i τ) := fun τ => by unfold delSq; rw [natW_lam B i τ]
  have e : Formalism.MainNotions.product_first_zeroth_parts.CSpan (B.ch.fm.lam i) = CSpan (B.lam i) := by
    unfold Formalism.MainNotions.product_first_zeroth_parts.CSpan
    simp only [hd]
    rfl
  rw [e]
  ext P
  constructor
  · rintro ⟨y, rfl⟩
    have h : y.1 ∈ ValC (Gr B.emb D.what₂.embLL (D.R.N i)) (B.lam i) := R.val_eq ▸ y.2
    obtain ⟨Q, hQ, hy⟩ := h
    rwa [co_of_eq hy.symm]
  · intro hP
    have h : fnOf (Gr B.emb D.what₂.embLL (D.R.N i)) (shiftOf (B.lam i)) 1 P ∈ M.Val := by
      rw [R.val_eq]
      exact Submodule.mem_map_of_mem hP
    exact ⟨⟨_, h⟩, co_of_eq rfl⟩
variable (M) in

def wl (w : D.what₂.places.Pl) (L : Submodule (𝓞 B.E) (Fin (D.R.N i) → B.E)) : AddSubgroup M.Val where
  carrier := {y | ∃ F ∈ B.valAt w i L, y.1 = B.ev i F}
  zero_mem' := ⟨0, Submodule.zero_mem _, (map_zero (evV B.emb 1 (B.lam i) D.what₂.embLL)).symm⟩
  add_mem' := by
    rintro a b ⟨F, hF, ha⟩ ⟨G, hG, hb⟩
    exact ⟨F + G, Submodule.add_mem _ hF hG, by
      rw [Submodule.coe_add, ha, hb]; exact (map_add (evV B.emb 1 (B.lam i) D.what₂.embLL) F G).symm⟩
  neg_mem' := by
    rintro a ⟨F, hF, ha⟩
    exact ⟨-F, Submodule.neg_mem _ hF, by
      rw [Submodule.coe_neg, ha]; exact (map_neg (evV B.emb 1 (B.lam i) D.what₂.embLL) F).symm⟩
def woff (w : D.what₂.places.Pl) (z : M.Z) : AddSubgroup M.Val :=
  ⨅ (g : M.G) (b) (d : (B.I.S i).D b) (_ : (g • R.pt b d).1 = z),
    (wl M w ((B.I.S i).Lsh b d)).comap (M.act g⁻¹).toAddMonoidHom
def coord (hS : B.Sees) : M.Coord where
  co := co M
  co_inj y y' h := Subtype.ext (by rw [fn_co R y, fn_co R y', h])
  co_range := co_range R
  j := jj R
  j_int w hw v x := by
    obtain ⟨x, rfl⟩ := (R.iK v).surjective x
    rw [jj_iK, R.iK_O]
    exact hS w hw _ x
  Woff := woff R
def gm (w : D.what₂.places.Pl) (v : B.ch.A.vT) (h : GL (Fin (D.R.N i)) (M.Lc v).K) : GL (Fin (D.R.N i)) D.what₂.LL :=
  if B.Z.seenP w then inside₂ _ _ (Formalism.UG.bc (jj R w v) h) else Formalism.UG.bc (jj R w v) h
end GlobalTheory.LvT.Built.ValLat


