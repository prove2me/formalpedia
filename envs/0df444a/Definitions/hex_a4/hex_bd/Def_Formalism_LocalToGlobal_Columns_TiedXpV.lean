-- Prove2me | Definitions.hex_a4.hex_bd.Def_Formalism_LocalToGlobal_Columns_TiedXpV
-- name    : Formalism_LocalToGlobal_Columns_TiedXpV
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-09T17:40:55.546564+00:00
-- url     : https://prove2.me/theorems/a4bd65dc-6b81-580e-80a8-325adbbf9a02
-- title:
--   Tied Xp V
-- statement:
--   Definitions and structural lemmas for Tied Xp V, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedXpV.lean

import Definitions.hex_86.hex_a6.Def_Formalism_LocalToGlobal_Columns_TiedXp
import Definitions.hex_56.hex_9d.Def_Formalism_LocalToGlobal_Columns_TiedVal
import Definitions.hex_73.hex_9a.Def_Formalism_LocalToGlobal_Columns_TiedValRat
import Definitions.hex_8c.hex_ea.Def_Formalism_LocalToGlobal_Columns_TiedValFi
import Definitions.hex_9d.hex_eb.Def_Formalism_LocalToGlobal_Columns_TiedValLat
import Definitions.hex_97.hex_c1.Def_Formalism_LocalToGlobal_Columns_TiedValNorm
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_fc.hex_ca.Thm_Formalism_L2_Col_GSD_mem_intDel_iff
import Theorems.hex_25.hex_6a.Thm_Formalism_L2_Col_RatSpanG_shW
import Theorems.hex_bf.hex_9d.Thm_Formalism_L2_Col_RowPar_sg_eq
import Theorems.hex_ba.hex_b6.Thm_Formalism_L2_Col_Val_lat
import Theorems.hex_2c.hex_a3.Thm_Formalism_L2_Col_Val_rat
import Theorems.hex_10.hex_95.Thm_Formalism_L2_Col_fi_iff_FiC
import Theorems.hex_6b.hex_c8.Thm_Formalism_L2_Col_frame_std
import Theorems.hex_b7.hex_22.Thm_Formalism_L2_Col_ipFr_fnOf
import Theorems.hex_fc.hex_56.Thm_Formalism_L2_Col_roundEv_exists_emb_iff
import Theorems.hex_5e.hex_3a.Thm_Formalism_L2_Col_stdFrC_isON
import Theorems.hex_a1.hex_e0.Thm_Formalism_L2_Col_vl_mem_delAtr_iff
import Theorems.hex_de.hex_e0.Thm_Formalism_L2_Forms_natW_shW
import Theorems.hex_dc.hex_da.Thm_Formalism_L2_Forms_nfAll_shW
import Theorems.hex_fe.hex_6d.Thm_Formalism_L2_Host_HChar_val_eq
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_c5.hex_6e.Thm_Formalism_MainNotions_G_EpDef_lt
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
namespace Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.UG Formalism.L2.Forms
attribute [local instance] Formalism.BasicNotions.Host.cmStar
theorem xp_sgHC_eq {R : Ranks} (P : HCParam R) (i : Fin (R.N R.m - 1)) :
    (RowPar.of P).sgHC i.1 = Formalism.L2.Forms.sgHC R P i.1 := by
  unfold RowPar.sgHC Formalism.L2.Forms.sgHC
  by_cases h1 : i.1 < R.k - 1
  · simp only [dif_pos h1, RowPar.of]
  · have h2 : (i.1 - (R.k - 1)) / (R.t + 1) < R.m := by
      apply Nat.div_lt_of_lt_mul
      have := R.m_add_three_le_k
      have hi := i.2
      unfold Ranks.N at hi
      rw [Nat.mul_comm]; omega
    simp only [dif_neg h1, dif_pos h2, RowPar.bAt, RowPar.eAt, RowPar.of]
theorem xp_sg_tie {R : Ranks} (P : HCParam R) (i : Fin (R.N R.m - 1)) :
    (((RowPar.of P).sg).w i : ℚ) = Formalism.L2.Forms.sgHC R P i - rhoVec (R.N R.m - 1) i := by
  rw [RowPar.sg_eq, xp_sgHC_eq]
theorem xp_half (R : Ranks) : R.m * (R.t + 1) / 2 = R.m * ((R.t + 1) / 2) := by
  obtain ⟨b, hb⟩ := R.t_odd
  have h : R.t + 1 = 2 * (b + 1) := by omega
  rw [h, Nat.mul_div_cancel_left _ (by norm_num : 0 < 2), Nat.mul_left_comm, Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]
theorem xp_sgTrue_eq {R : Ranks} (S : RowPar R) : S.sgTrue = shW S.sg ((R.m * (R.t + 1) / 2 : ℕ) : ℤ) := by
  unfold RowPar.sgTrue shiftW shW
  congr 1
  funext i
  rw [xp_half]
  push_cast
  ring
section Gen
variable {X : Fields} {n : ℕ} {ST SG : Finset (HeightOneSpectrum (𝓞 X.E))} (σ₀ : X.K →+* ℂ)
  (hσ : ∀ x : X.K, σ₀ (star x) = starRingEnd ℂ (σ₀ x)) (lam : X.Tau → DomWeight n)
  (Lf : DecoSet X.E n ST SG → Submodule (𝓞 X.E) (Sp X.E n)) (Λ : LevFam X.E X.K n SG)
theorem xp_ipCl_tie (hOk : (formGSD (roundPk X lam Lf) Λ).Ok) (lam' : X.Tau → DomWeight n)
    (hnf : ∀ p q, nfAll lam p q = nfAll lam' p q) {J : Matrix (Fin n) (Fin n) X.E} (hJ : J = 1)
    {emb : X.Tau → X.E →+* ℂ} (hemb : emb = X.embC σ₀) {lamT : X.Tau → DomWeight n} (hT : lamT = lam)
    (o : Frames (gramC J emb)) (ho : o.IsON)
    (z z' : (formGSD (roundPk X lam Lf) Λ).Cl → Frames (gramC J emb) → ℂ)
    (P Q : (formGSD (roundPk X lam Lf) Λ).Cl → MvPolynomial (X.Tau × Fin n × Fin n) ℂ)
    (hz : ∀ c, z c = fnOf (gramC J emb) (shiftOf lamT) (fun τ => (o.1 τ)⁻¹) (P c))
    (hz' : ∀ c, z' c = fnOf (gramC J emb) (shiftOf lamT) (fun τ => (o.1 τ)⁻¹) (Q c)) :
    (roundEv σ₀ hσ lam Lf Λ).ipCl hOk z z' = (letI := hOk.fintypeCl
      ∑ c, ((Nat.card (MulAction.stabilizer (formGSD (roundPk X lam Lf) Λ).G
        ((formGSD (roundPk X lam Lf) Λ).outSec.rep c)) : ℕ) : ℂ)⁻¹ * nfAll lam' (Q c) (P c)) := by
  subst hJ hemb hT
  refine (GSD.Ev.ipCl_apply (roundEv σ₀ hσ lamT Lf Λ) hOk z z').trans ?_
  refine Finset.sum_congr rfl fun c _ => ?_
  congr 1
  rw [hz c, hz' c, ← hnf]
  exact ipFr_fnOf _ lamT (stdFrC _) o (frame_std _ _ (stdFrC_isON _)) (frame_std _ o ho) (P c) (Q c)
end Gen
section GenP
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (ΛM : LevFam X.E X.K (R.N R.m - 1) Pr.vGs)
structure PCrd (σ₀ : X.K →+* ℂ) extends
    StepCrd Pr σ₀ (R.N R.m - 1) (fun c : (ptGSD W ΛM).Cl => ((ptGSD W ΛM).outSec.rep c).1.N) where
  lt : X.Tau → DomWeight (R.N R.m - 1)
  hlt : lt = W.sgTrue
variable (hc : CMData X.F X.E) (hX : X.Ok) (σ₀ : X.K →+* ℂ) (hσ : ∀ x : X.K, σ₀ (star x) = starRingEnd ℂ (σ₀ x))
  (hS : DecoPtSurj hc (R.N R.m - 1) (∅ : Finset (Pl X.E)) Pr.vGs)
@[reducible] def xpK (Q : PCrd W ΛM σ₀) :=
  clsPG hc σ₀ ΛM.inv (fun c : (ptGSD W ΛM).Cl => (ptGSD W ΛM).outSec.rep c) hS
    (fun c => (ptGSD W ΛM).outSec.spec c) Q.toStepCrd
def xpEW (Q : PCrd W ΛM σ₀) : ((ptGSD W ΛM).Cl → FrS X σ₀ (R.N R.m - 1) → ℂ) ≃ₗ[ℂ]
    ((ptGSD W ΛM).Cl → Frames (gramC Q.J Q.emb) → ℂ) := LinearEquiv.refl _ _
namespace XpV
def PtC (Q : PCrd W ΛM σ₀) : Prop :=
  ∀ z : (ptGSD W ΛM).Cl → FrS X σ₀ (R.N R.m - 1) → ℂ, z ∈ (ptEv W ΛM σ₀ hσ).Fi ↔
    xpEW W ΛM σ₀ Q z ∈ FiC (xpK W ΛM hc σ₀ hS Q).lev Q.emb Q.lt (xpK W ΛM hc σ₀ hS Q).y
def IpP (Q : PCrd W ΛM σ₀) : Prop :=
  letI := (ptOk W ΛM hX).fintypeCl
  ∀ (o : Frames (gramC Q.J Q.emb)), o.IsON → ∀ (z z' : (ptGSD W ΛM).Cl → FrS X σ₀ (R.N R.m - 1) → ℂ)
    (P P' : (ptGSD W ΛM).Cl → MvPolynomial (X.Tau × Fin (R.N R.m - 1) × Fin (R.N R.m - 1)) ℂ),
    (∀ c, P c ∈ CSpan W.sgW) → (∀ c, P' c ∈ CSpan W.sgW) →
    (∀ c, xpEW W ΛM σ₀ Q z c = fnOf _ (shiftOf Q.lt) (fun τ => (o.1 τ)⁻¹) (P c)) →
    (∀ c, xpEW W ΛM σ₀ Q z' c = fnOf _ (shiftOf Q.lt) (fun τ => (o.1 τ)⁻¹) (P' c)) →
    (ptEv W ΛM σ₀ hσ).ipCl (ptOk W ΛM hX) z z' =
      ∑ c, ((Nat.card (MulAction.stabilizer (ptGSD W ΛM).G ((ptGSD W ΛM).outSec.rep c)) : ℕ) : ℂ)⁻¹ *
        nfAll W.sgW (P' c) (P c)
def Rat (Q : PCrd W ΛM σ₀) : Prop :=
  ∀ z : (ptGSD W ΛM).Cl → FrS X σ₀ (R.N R.m - 1) → ℂ, (∃ x, (ptEv W ΛM σ₀ hσ).emb x = z) ↔
    z ∈ (ptEv W ΛM σ₀ hσ).Fi ∧ ∀ c, ∃ P ∈ RatSpanG σ₀ W.sgW, xpEW W ΛM σ₀ Q z c = fnOf _ (shiftOf Q.lt) 1 P
def Lat (Pl : Rows.Places X.K) (Q : PCrd W ΛM σ₀) : Prop :=
  ∀ x : (ptGSD W ΛM).EqFun, x ∈ (ptGSD W ΛM).intDel ↔
    ∀ (w : Pl.Pl) (c : (ptGSD W ΛM).Cl) (B : GL (Fin (R.N R.m - 1)) X.E),
      IsLocBasis (Pl.resChar w) (Q.lat c : Set _) B →
      ∃ P ∈ IntSpanG σ₀ Pl w W.sgW, xpEW W ΛM σ₀ Q ((ptEv W ΛM σ₀ hσ).emb x) c =
        fnOf _ (shiftOf Q.lt) (atInf Q.emb (B⁻¹ : GL (Fin (R.N R.m - 1)) X.E).1) P
def Norm (Q : PCrd W ΛM σ₀) : Prop :=
  letI := (ptOk W ΛM hX).fintypeCl
  ∀ (s : X.K →+* ℂ) (x : (ptGSD W ΛM).EqFun)
    (Pc : (ptGSD W ΛM).Cl → MvPolynomial (X.Tau × Fin (R.N R.m - 1) × Fin (R.N R.m - 1)) X.K),
    (∀ c, xpEW W ΛM σ₀ Q ((ptEv W ΛM σ₀ hσ).emb x) c = fnOf _ (shiftOf Q.lt) 1 (MvPolynomial.map σ₀ (Pc c))) →
    ∀ o : Frames (gramC Q.J (embAt s X.emb)), o.IsON →
      (Formalism.HermitianLatticesTheory.majAt (ptH W ΛM hX).b (ptH W ΛM hX).X (InfinitePlace.mk s) x x).re =
        ∑ c, ((Nat.card (MulAction.stabilizer (ptGSD W ΛM).G ((ptGSD W ΛM).outSec.rep c)) : ℕ) : ℝ)⁻¹ *
          (∏ τ, ‖(o.1 τ).det‖ ^ (2 * shiftOf Q.lt τ)) *
          (nfAll W.sgW (subP o.1 (MvPolynomial.map s (Pc c))) (subP o.1 (MvPolynomial.map s (Pc c)))).re
end XpV
theorem XpV.ipP (Q : PCrd W ΛM σ₀) : XpV.IpP W ΛM hX σ₀ hσ Q := by
  intro o ho z z' P P' _ _ hz hz'
  refine xp_ipCl_tie σ₀ hσ W.sgTrue _ ΛM.inv (ptOk W ΛM hX) W.sgW ?_ Q.hJ Q.hemb Q.hlt o ho z z' P P' hz hz'
  intro p q
  have h : W.sgTrue = fun τ => shW (W.sgW τ) ((R.m * (R.t + 1) / 2 : ℕ) : ℤ) := funext fun τ => xp_sgTrue_eq (W.row τ)
  rw [h]
  exact nfAll_shW _ _ _ _
include hX in
theorem XpV.rat (Q : PCrd W ΛM σ₀) : XpV.Rat W ΛM σ₀ hσ Q := by
  obtain ⟨⟨J, f, bad, emb, lat, l0, rfl, rfl, rfl, rfl, rfl, rfl⟩, lt, rfl⟩ := Q
  intro z
  have h := roundEv_exists_emb_iff σ₀ hσ W.sgTrue (fun d : DecoSet X.E (R.N R.m - 1) ∅ Pr.vGs => d.1.N) ΛM.inv (ptOk W ΛM hX) z
  have e : RatSpanG σ₀ W.sgTrue = RatSpanG σ₀ W.sgW := by
    have h2 : W.sgTrue = fun τ => shW (W.sgW τ) ((R.m * (R.t + 1) / 2 : ℕ) : ℤ) := funext fun τ => xp_sgTrue_eq (W.row τ)
    rw [h2]
    exact RatSpanG_shW σ₀ _ _
  rw [e] at h
  exact h
include hX in
theorem XpV.ptC (Q : PCrd W ΛM σ₀) : XpV.PtC W ΛM hc σ₀ hσ hS Q := by
  obtain ⟨⟨J, f, bad, emb, lat, l0, rfl, rfl, rfl, rfl, rfl, rfl⟩, lt, rfl⟩ := Q
  intro z
  exact fi_iff_FiC hc σ₀ hσ W.sgTrue (fun d : DecoSet X.E (R.N R.m - 1) ∅ Pr.vGs => d.1.N) ΛM.inv 1 (ptOk W ΛM hX) hS
    (L := tieLevP hc σ₀ ΛM.inv) ⟨rfl, fun _ _ => rfl⟩ z
theorem xp_natW_sgTrue (τ : X.Tau) : (W.sgTrue τ).natW = (W.sgW τ).natW := by
  show (W.row τ).sgTrue.natW = _
  rw [xp_sgTrue_eq, natW_shW]
  rfl
include hX in

theorem XpV.lat (Pl : Rows.Places X.K) (pw : Pl.Pl → HeightOneSpectrum (𝓞 X.K)) (hpw : Function.Surjective pw)
    (hval : ∀ w (x : X.K), x ≠ 0 → Pl.val w x = ((vAdd (pw w) x : ℤ) : WithTop ℤ)) (Q : PCrd W ΛM σ₀) :
    XpV.Lat W ΛM σ₀ hσ Pl Q := by
  obtain ⟨⟨J, f, bad, emb, lat, l0, rfl, rfl, rfl, rfl, rfl, rfl⟩, lt, rfl⟩ := Q
  intro x
  rw [(ptGSD W ΛM).mem_intDel_iff (ptOk W ΛM hX) (ptGSD W ΛM).outSec x]
  have key := fun c : (ptGSD W ΛM).Cl => vl_mem_delAtr_iff Pl pw hval X.emb σ₀ hpw
    (1 : Matrix (Fin (R.N R.m - 1)) (Fin (R.N R.m - 1)) X.E) W.sgTrue W.sgW (xp_natW_sgTrue W) ((ptGSD W ΛM).outSec.rep c).1.N
    ((ptGSD W ΛM).outSec.rep c).2.lat ((x : (ptGSD W ΛM).D → (ptGSD W ΛM).V) ((ptGSD W ΛM).outSec.rep c))
  constructor
  · intro h w c B hB
    exact (key c).1 (h c) w B hB
  · intro h c
    exact (key c).2 fun w B hB => h w c B hB
end GenP
section Rec
variable {d : ColDat} (a : ColArgs d)
def RowSame (d : ColDat) : Prop := ∀ u τ, RowPar.of (d.hcW u τ) = RowPar.of (d.hcW d.u₀ τ)
theorem sgT_eq (u : d.what₂.Word) : CF.sgT (D := d.colRec a) u = d.W.sgTrue :=
  funext fun τ => (xp_sgTrue_eq (d.W.row τ)).symm
def pCrd (hS : SpStd d.toColBase) (hH : HostHyp d) (u : d.what₂.Word) : PCrd (Pr := d.Pr) d.W d.levP d.σ₀ where
  toStepCrd := crdPr a hS hH
  lt := CF.sgT (D := d.colRec a) u
  hlt := sgT_eq a u
variable (hS : SpStd d.toColBase) (hH : HostHyp d) (hP : PtSurjP d) (u : d.what₂.Word)
def parabolicValuationAgreement (hR : RowSame d) :
    CF.ValPTied (D := d.colRec a) u (parabolicClassAgreement a hS hH hP u) where
  sg := fun τ i => by
    have h := xp_sg_tie (d.hcW u τ) i
    rw [hR u τ] at h
    exact h
  eW := xpEW (Pr := d.Pr) d.W d.levP d.σ₀ (pCrd a hS hH u)
  ptC := XpV.ptC (Pr := d.Pr) d.W d.levP d.sp.cm d.hX d.σ₀ d.star_cx hP (pCrd a hS hH u)
  ipP := XpV.ipP (Pr := d.Pr) d.W d.levP d.hX d.σ₀ d.star_cx (pCrd a hS hH u)
  rat := XpV.rat (Pr := d.Pr) d.W d.levP d.hX d.σ₀ d.star_cx (pCrd a hS hH u)
  lat := XpV.lat (Pr := d.Pr) d.W d.levP d.hX d.σ₀ d.star_cx d.what₂.places d.plEq d.plEq.surjective hH.val_eq (pCrd a hS hH u)
end Rec
end Formalism.L2.Col


