-- Prove2me | solution 2 for GlobalTheory.AdjBlock.side_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T22:25:27.773164+00:00
-- url     : https://prove2.me/submissions/84bd60b6-5971-453e-a5f1-11b68b31455c

import Mathlib
import Definitions.hex_8b.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComapRangeAdjointLeBlockSum
import Definitions.hex_7d.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftsEquivariant
import Theorems.hex_29.hex_8e.Thm_GlobalTheory_AdjBlock_polOf_apply
import Theorems.hex_ea.hex_a0.Thm_GlobalTheory_AdjBlock_mem_hPart
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_23.hex_2b.Thm_Formalism_L2_Col_LocOp_adjoint
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c8.hex_be.Thm_GlobalTheory_AdjBlock_comap_range_adjoint_le_blockSum
import Theorems.hex_83.hex_27.Thm_GlobalTheory_AdjBlock_model_dcOp
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_AdjBlock_model_form
import Theorems.hex_ff.hex_f8.Thm_GlobalTheory_AdjBlock_natDegree_heckePolyOf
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
open Polynomial Formalism.L2 Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links
open GlobalTheory GlobalTheory.AdjBlock
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace GlobalTheory.AdjBlock
theorem _root_.solution {G Pl0 : Type} [Group G] [Fintype G] {V Y : HSp D} {c : CoefA V} {β : GL (Fin V.rank) (EAf D)}
    {L : LevDat D.host.E ℂ V.rank} {pl : Pl0 → Pl D.host.E} {ok : Set Pl0} {S : CSD D.what₂.LL}
    {act : Representation D.what₂.LL G S.Forms} {op : ok × ℕ → Module.End D.what₂.LL S.Forms}
    (B : Bridge.SideReal D V (Bridge.envOf c.coef (levEnvOf V β L pl ok)) S act op fun i => i.2)
    (N : HMod (Bridge.Gf V → c.W))
    (hN : N.Is (Bridge.AdForms (Bridge.ratF V) c.coef.ρ (levEnv V β L).J (levEnv V β L).χ)
      (Bridge.adInner (Bridge.ratF V) (levEnv V β L).J B.pres.y))
    {j : S.Forms →ₛₗ[D.what₂.embLL] N.H} (hj : ∀ x, N.e (j x) = B.pres.extL x)
    (hc : Col.PairComm op) (hs : Col.SplitOver op) {q : Pl0 → ℕ} (hq : ∀ P : ok, 0 < q P) {t n : ℕ}
    {bl : List (ok → D.what₂.LL)} (hV : V.rank = n) (hn : n = Y.rank + bl.length * t)
    (hdeg : ∀ P, op (P, 0) = 1 ∧ ∀ k, V.rank < k → op (P, k) = 0)
    {SY : D.what₂.Tau → SPar} {M : DSModel Y SY} {J : Subgroup (GA D Y)} {H : HMod (MMap M)}
    (hT : HeckeNormal M J H ok pl) (Θ : N.H →ₗ[ℂ] H.H) (s : ok → ℂ)
    (hup : ∀ f : Pl0 → ℂ[X], (∀ P ∈ ok, (f P).natDegree ≤ Y.rank) → ∀ e : H.H, H.e e ∈ hPart M J ok pl q f →
      IsDefEig V (levEnv V β L).J ok pl q (fun P => (f P).comp (C (s P) * X) *
        ((bl.map fun ν => Col.blockPoly (ν P) (q P) t).prod).map D.what₂.embLL) (N.e (LinearMap.adjoint Θ e))) :
    (LinearMap.range (LinearMap.adjoint Θ)).comap j ≤ Col.blockSum n (fun P : ok => q P) t bl op := by
  subst hV
  have hf := model_form (W := c.W) (ι := Bridge.ratF V) (ρ := c.coef.ρ) (J := (levEnv V β L).J) (χ := (levEnv V β L).χ)
    B.pres N hN hj
  obtain ⟨T, hT0, hTt, hTc, hTn⟩ := hT
  refine comap_range_adjoint_le_blockSum (r := Y.rank) (q := fun P : ok => q P) hf.1 hf.2.1 hc hs hq hn
    (fun P => (hdeg P).1) (fun P => (hdeg P).2) Θ hT0 hTc hTn s ?_
  intro x e he P k hk1 hk U hU
  have h0 : ∀ P ∈ ok, (polOf ok Y.rank q x P).natDegree ≤ Y.rank := fun P hP => by
    have h : polOf ok Y.rank q x P = _ := polOf_apply ok Y.rank q x ⟨P, hP⟩
    rw [h]
    exact natDegree_heckePolyOf _ _ _
  have h3 := hup (polOf ok Y.rank q x) h0 e (mem_hPart hq hTt he) (P, k) hk1 hk _ (B.hecke.hx_ok (P, k) ⟨hk1, hk⟩) _
    (B.hecke.hA_loc (P, k) ⟨hk1, hk⟩) (B.hecke.hDC (P, k) ⟨hk1, hk⟩)
  have h4 := (model_dcOp (W := c.W) (ι := Bridge.ratF V) (ρ := c.coef.ρ) (J := (levEnv V β L).J) (χ := (levEnv V β L).χ)
    B.pres N hN hj (B.hecke.op_eq (P, k) ⟨hk1, hk⟩) hU _).trans h3
  simp only [polOf_apply] at h4
  have hinj : Function.Injective N.e := hN.1
  exact hinj (h4.trans (N.e.map_smul _ _).symm)
end GlobalTheory.AdjBlock
