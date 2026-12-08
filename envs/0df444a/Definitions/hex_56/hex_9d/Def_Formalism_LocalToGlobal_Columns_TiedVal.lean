-- Prove2me | Definitions.hex_56.hex_9d.Def_Formalism_LocalToGlobal_Columns_TiedVal
-- name    : Formalism_LocalToGlobal_Columns_TiedVal
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-08T02:47:29.660759+00:00
-- url     : https://prove2.me/theorems/569d3581-c1d3-57cc-b881-63ce0078ac93
-- title:
--   Tied Val
-- statement:
--   Definitions and structural lemmas for Tied Val, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedVal.lean

import Definitions.hex_c4.hex_c5.Def_Formalism_LocalToGlobal_Columns_TiedCls
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_23.hex_af.Thm_Formalism_L2_Col_BasePi_mem
import Theorems.hex_5e.hex_9d.Thm_Formalism_L2_Col_Deco_IsDnA_dia1
import Theorems.hex_6b.hex_c8.Thm_Formalism_L2_Col_frame_std
import Theorems.hex_b7.hex_22.Thm_Formalism_L2_Col_ipFr_fnOf
import Theorems.hex_dc.hex_da.Thm_Formalism_L2_Forms_nfAll_shW
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_c5.hex_6e.Thm_Formalism_MainNotions_G_EpDef_lt
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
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
def RatSpanG {K : Type} [Field K] (s : K →+* ℂ) {ι : Type} [Fintype ι] {n : ℕ} (lam : ι → DomWeight n) :
    AddSubgroup (MvPolynomial (ι × Fin n × Fin n) ℂ) :=
  AddSubgroup.closure {p | ∃ (r : K) (f : ι → MvPolynomial (Fin n × Fin n) ℤ),
    (∀ τ, f τ ∈ delSq ℤ n (lam τ)) ∧
    p = s r • Formalism.L2.Forms.ten (fun τ => MvPolynomial.map (Int.castRingHom ℂ) (f τ))}
def IntSpanG {K : Type} [Field K] (s : K →+* ℂ) (Pl : Rows.Places K) (w : Pl.Pl) {ι : Type} [Fintype ι] {n : ℕ}
    (lam : ι → DomWeight n) : AddSubgroup (MvPolynomial (ι × Fin n × Fin n) ℂ) :=
  AddSubgroup.closure {p | ∃ (r : K) (f : ι → MvPolynomial (Fin n × Fin n) ℤ),
    r ∈ intW Pl w ∧ (∀ τ, f τ ∈ delSq ℤ n (lam τ)) ∧
    p = s r • Formalism.L2.Forms.ten (fun τ => MvPolynomial.map (Int.castRingHom ℂ) (f τ))}
section Gen
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Λ : ∀ j, LevFam X.E X.K (R.N j) Pr.vGs)
structure ValCrd (σ₀ : X.K →+* ℂ) (u : Pr.Word) (i : ℕ) extends
    StepCrd Pr σ₀ (R.N i) (fun c : StCl W Λ u i => ((stepGSD W Λ u i).outSec.rep c).1.L) where
  lt : X.Tau → DomWeight (R.N i)
  hlt : lt = W.lamTrue u i
variable (hc : CMData X.F X.E) (hX : X.Ok) (hPr : Pr.Ok) (σ₀ : X.K →+* ℂ) (hσ : ∀ x : X.K, σ₀ (star x) = starRingEnd ℂ (σ₀ x))
  (u : Pr.Word) (i : ℕ) (c₀ : DiaG X.E (Pr.vT u)) (hS : DecoPtSurj hc (R.N i) (Pr.vT u) Pr.vGs)
@[reducible] def valK (Q : ValCrd W Λ σ₀ u i) :=
  clsG hc hX hPr σ₀ u (Λ i) c₀ (fun c : StCl W Λ u i => (stepGSD W Λ u i).outSec.rep c) hS
    (fun c => (stepGSD W Λ u i).outSec.spec c) Q.toStepCrd
def valEY (Q : ValCrd W Λ σ₀ u i) : FrS X σ₀ (R.N i) ≃ Frames (gramC Q.J Q.emb) := Equiv.refl _
namespace Val
def De (Q : ValCrd W Λ σ₀ u i) : Prop :=
  ∃ C : GL (Fin (R.N i)) X.E, cT (hc.sig : X.E →+* X.E) C.1 * C.1 = Q.J ∧
    (∀ x : Fin (R.N i) → X.E, x ∈ Q.l0 ↔ ∀ a, (C.1 *ᵥ x) a ∈ (algebraMap (𝓞 X.E) X.E).range) ∧
    ∀ τ (z : FrS X σ₀ (R.N i)), deFr z τ = Q.emb τ C.1.det * ((valEY W Λ σ₀ u i Q z).1 τ).det
def Fi (Q : ValCrd W Λ σ₀ u i) : Prop :=
  ∀ φ : StCl W Λ u i → FrS X σ₀ (R.N i) → ℂ, φ ∈ (stepEv W Λ σ₀ hσ u i).Fi ↔
    (fun c z => φ c ((valEY W Λ σ₀ u i Q).symm z)) ∈
      FiC (valK W Λ hc hX hPr σ₀ u i c₀ hS Q).lev Q.emb Q.lt (valK W Λ hc hX hPr σ₀ u i c₀ hS Q).y
def IpV (Q : ValCrd W Λ σ₀ u i) : Prop :=
  ∀ (o : Frames (gramC Q.J Q.emb)), o.IsON → ∀ P ∈ CSpan (W.lamN u i), ∀ P' ∈ CSpan (W.lamN u i),
    (stepEv W Λ σ₀ hσ u i).ip
      (fun z => fnOf _ (shiftOf Q.lt) (fun τ => (o.1 τ)⁻¹) P (valEY W Λ σ₀ u i Q z))
      (fun z => fnOf _ (shiftOf Q.lt) (fun τ => (o.1 τ)⁻¹) P' (valEY W Λ σ₀ u i Q z)) =
    nfAll (W.lamN u i) P' P
def Rat (Q : ValCrd W Λ σ₀ u i) : Prop :=
  ∀ φ : StCl W Λ u i → FrS X σ₀ (R.N i) → ℂ, (∃ x, (stepEv W Λ σ₀ hσ u i).emb x = φ) ↔
    φ ∈ (stepEv W Λ σ₀ hσ u i).Fi ∧ ∀ c, ∃ P ∈ RatSpanG σ₀ (W.lamN u i),
      ∀ z, φ c z = fnOf _ (shiftOf Q.lt) 1 P (valEY W Λ σ₀ u i Q z)
def Lat (Pl : Rows.Places X.K) (Q : ValCrd W Λ σ₀ u i) : Prop :=
  ∀ x : (stepGSD W Λ u i).EqFun, x ∈ (stepGSD W Λ u i).intDel ↔
    ∀ (w : Pl.Pl) (c : StCl W Λ u i) (B : GL (Fin (R.N i)) X.E),
      IsLocBasis (Pl.resChar w) (dualSet (hc.sig : X.E →+* X.E) Q.J (Q.lat c)) B →
      ∃ P ∈ IntSpanG σ₀ Pl w (W.lamN u i),
        ∀ z, (stepEv W Λ σ₀ hσ u i).emb x c z =
          fnOf _ (shiftOf Q.lt) (atInf Q.emb (B⁻¹ : GL (Fin (R.N i)) X.E).1) P (valEY W Λ σ₀ u i Q z)
variable (eV : {P // P ∈ Pr.vT u} ≃ {v : HeightOneSpectrum (𝓞 X.F) // ((Pr.T u : ℕ) : 𝓞 X.F) ∈ v.asIdeal})
def Dil (Q : ValCrd W Λ σ₀ u i) : Prop :=
  ∀ (v : {P // P ∈ Pr.vT u}) (a : (𝓞 X.E ⧸ v.1.asIdeal)ˣ) (k : ℤ), (k : 𝓞 X.E ⧸ v.1.asIdeal) = a → ∀ c δ,
    IsDia (valK W Λ hc hX hPr σ₀ u i c₀ hS Q).lev (eV v).1 (eV v).2 k δ →
    (Quotient.mk'' ((valK W Λ hc hX hPr σ₀ u i c₀ hS Q).y (dilD (colVal W u i (Pr.vT u) Pr.vGs) (Λ i) v a c)) :
      Cls (valK W Λ hc hX hPr σ₀ u i c₀ hS Q).lev) = Quotient.mk'' ((valK W Λ hc hX hPr σ₀ u i c₀ hS Q).y c * δ)
def DilT (Q : ValCrd W Λ σ₀ u i) : Prop :=
  ∀ (v : {P // P ∈ Pr.vT u}) (a : (𝓞 X.E ⧸ v.1.asIdeal)ˣ) (k : ℤ), (k : 𝓞 X.E ⧸ v.1.asIdeal) = a → ∀ c δ,
    IsDia (valK W Λ hc hX hPr σ₀ u i c₀ hS Q).lev (eV v).1 (eV v).2 k δ →
    ∀ g ∈ AdFun (valK W Λ hc hX hPr σ₀ u i c₀ hS Q).lev Q.emb,
    (stepEv W Λ σ₀ hσ u i).trPt ((repD (colVal W u i (Pr.vT u) Pr.vGs) (Λ i) c).dia1 v a)
      (fun z => g ((valK W Λ hc hX hPr σ₀ u i c₀ hS Q).y (dilD (colVal W u i (Pr.vT u) Pr.vGs) (Λ i) v a c))
        (valEY W Λ σ₀ u i Q z)) =
      fun z => g ((valK W Λ hc hX hPr σ₀ u i c₀ hS Q).y c * δ) (valEY W Λ σ₀ u i Q z)
end Val
theorem lamTrue_eq_shW (u : Pr.Word) (i : ℕ) :
    W.lamTrue u i = fun τ => shW (W.lamN u i τ) ((i * (R.t + 1) / 2 : ℕ) : ℤ) := by
  funext τ
  have h : ((i * (R.t + 1) / 2 : ℕ) : ℤ) = (i : ℤ) * (((R.t + 1) / 2 : ℕ) : ℤ) := by
    obtain ⟨b, hb⟩ := R.t_odd
    have h2 : R.t + 1 = 2 * (b + 1) := by omega
    rw [h2, Nat.mul_div_cancel_left _ (by norm_num : 0 < 2), Nat.mul_left_comm, Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]
    push_cast
    ring
  unfold Wts.lamTrue shiftW shW
  congr 1
  funext x
  rw [h]
  ring
theorem Val.de (Q : ValCrd W Λ σ₀ u i) : Val.De W Λ hc σ₀ u i Q := by
  obtain ⟨⟨J, f, bad, emb, lat, l0, rfl, rfl, rfl, rfl, rfl, rfl⟩, lt, rfl⟩ := Q
  refine ⟨1, ?_, ?_, ?_⟩
  · simp [cT]
  · intro x
    simp only [Units.val_one, Matrix.one_mulVec]
    constructor
    · intro hx a
      exact Submodule.mem_one.1 (hx a trivial)
    · intro hx a _
      exact Submodule.mem_one.2 (hx a)
  · intro τ z
    simp only [Units.val_one, Matrix.det_one, map_one, one_mul]
    rfl
theorem Val.ipV (Q : ValCrd W Λ σ₀ u i) : Val.IpV W Λ σ₀ hσ u i Q := by
  obtain ⟨⟨J, f, bad, emb, lat, l0, rfl, rfl, rfl, rfl, rfl, rfl⟩, lt, rfl⟩ := Q
  intro o ho P _ P' _
  have h := ipFr_fnOf (gramC (1 : Matrix (Fin (R.N i)) (Fin (R.N i)) X.E) (embAt σ₀ X.emb)) (W.lamTrue u i) (stdFrC _) o
    (fun τ => by simp [stdFrC, gramC]) (frame_std _ o ho) P P'
  have h2 : nfAll (W.lamTrue u i) P' P = nfAll (W.lamN u i) P' P := by
    rw [lamTrue_eq_shW]
    exact nfAll_shW _ _ _ _
  rw [← h2]
  exact h
end Gen
section Rec
variable {d : ColDat} (a : ColArgs d)
theorem lamT_eq (u : d.what₂.Word) (i : ℕ) : CF.lamT (D := d.colRec a) u i = d.W.lamTrue u i :=
  (lamTrue_eq_shW (Pr := d.Pr) d.W u i).symm
def valCrd (hS : SpStd d.toColBase) (hH : HostHyp d) (u : d.what₂.Word) (i : ℕ) (hi : i ≤ d.R.m) :
    ValCrd (Pr := d.Pr) d.W d.lev d.σ₀ u i where
  toStepCrd := stepCrd a hS hH u i hi
  lt := CF.lamT (D := d.colRec a) u i
  hlt := lamT_eq a u i
variable (hS : SpStd d.toColBase) (hH : HostHyp d) (hP : PtSurj d) (u : d.what₂.Word) (i : ℕ) (hi : i ≤ d.R.m)
  (eV : ((d.colRec a).mem u).A.vT ≃ CF.PlT (d.colRec a) u)
def valuationAgreement
    (hFi : Val.Fi (Pr := d.Pr) d.W d.lev d.sp.cm d.hX d.hPr d.σ₀ d.star_cx u i (colDia (X := d.X) (Pr := d.Pr) d.R u i) (hP u i)
      (valCrd a hS hH u i hi))
    (hRat : Val.Rat (Pr := d.Pr) d.W d.lev d.σ₀ d.star_cx u i (valCrd a hS hH u i hi))
    (hLat : Val.Lat (Pr := d.Pr) d.W d.lev d.sp.cm d.σ₀ d.star_cx u i d.what₂.places (valCrd a hS hH u i hi))
    (hDil : Val.Dil (Pr := d.Pr) d.W d.lev d.sp.cm d.hX d.hPr d.σ₀ u i (colDia (X := d.X) (Pr := d.Pr) d.R u i) (hP u i) eV
      (valCrd a hS hH u i hi))
    (hDilT : Val.DilT (Pr := d.Pr) d.W d.lev d.sp.cm d.hX d.hPr d.σ₀ d.star_cx u i (colDia (X := d.X) (Pr := d.Pr) d.R u i) (hP u i) eV
      (valCrd a hS hH u i hi)) :
    CF.ValTied (D := d.colRec a) u eV i hi (classAgreement a hS hH hP u i hi) where
  eY := valEY (Pr := d.Pr) d.W d.lev d.σ₀ u i (valCrd a hS hH u i hi)
  de := Val.de (Pr := d.Pr) d.W d.lev d.sp.cm d.σ₀ u i (valCrd a hS hH u i hi)
  Fi := hFi
  ipV := fun _ => Val.ipV (Pr := d.Pr) d.W d.lev d.σ₀ d.star_cx u i (valCrd a hS hH u i hi)
  rat := hRat
  lat := hLat
  dil := hDil
  dilT := hDilT
end Rec
end Formalism.L2.Col


