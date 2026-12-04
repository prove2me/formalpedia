-- Prove2me | Definitions.hex_59.hex_41.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TranslateMemCoefLatFn
-- name    : Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TranslateMemCoefLatFn
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T11:07:44.108191+00:00
-- url     : https://prove2.me/theorems/5941ce5c-e14c-5d84-a053-b5efff3adde3
-- title:
--   Translate Mem Coef Lat Fn
-- statement:
--   Definitions and structural lemmas for Translate Mem Coef Lat Fn, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/TranslateMemCoefLatFn.lean

import Mathlib
import Definitions.hex_30.hex_4a.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksDefs
import Definitions.hex_b8.hex_35.Def_Formalism_LocalToGlobal_Columns_CoefColLemmas
import Definitions.hex_53.hex_7d.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsEquiv
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_b0.hex_da.Thm_Formalism_FrobeniusOrbits_Principal_sum_comm
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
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
import Theorems.hex_1f.hex_89.Thm_P2M_Formalism_L2_DIV_map_one__d0eedca16a10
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum
  IsDedekindDomain NumberField Matrix MvPolynomial
open Formalism.IndefR.Links (PolF)
open scoped TensorProduct
namespace GlobalTheory.ExportSeries
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {m n : ℕ}
abbrev GLR (D : D7) (n : ℕ) : Type := D.what₂.Tau → GL (Fin n) ℂ
structure Weight (D : D7) (n : ℕ) where
  p : D.what₂.Tau → ℕ
  q : D.what₂.Tau → ℕ
  ap : D.what₂.Tau → ℕ → ℕ
  am : D.what₂.Tau → ℕ → ℕ
  c : D.what₂.Tau → ℤ
  lam : D.what₂.Tau → DomWeight n
structure Weight.Good (w : Weight D n) : Prop where
  le : ∀ τ, w.p τ + w.q τ ≤ n
  lam_eq : ∀ τ (i : Fin n), (w.lam τ).w i =
    (if i.val < w.p τ then (w.ap τ i : ℤ) else if n - w.q τ ≤ i.val then -(w.am τ (n - 1 - i) : ℤ) else 0) + w.c τ
def fockSubst (p : D.what₂.Tau → ℕ) (u : GLR D n) : PolF D m n →ₐ[ℂ] PolF D m n :=
  aeval fun v => if v.2.1.val < p v.1 then ∑ b, C (((u v.1)⁻¹).val v.2.2 b) * X (v.1, v.2.1, b)
    else ∑ b, C ((u v.1).val b v.2.2) * X (v.1, v.2.1, b)
theorem fockSubst_one (p : D.what₂.Tau → ℕ) : fockSubst (m := m) p (1 : GLR D n) = AlgHom.id ℂ _ := by
  refine MvPolynomial.algHom_ext fun v => ?_
  rw [fockSubst, aeval_X, AlgHom.id_apply]
  split_ifs
  · rw [Finset.sum_eq_single v.2.2 (fun b _ hb => by simp [Matrix.one_apply, Ne.symm hb]) (by simp)]; simp
  · rw [Finset.sum_eq_single v.2.2 (fun b _ hb => by simp [Matrix.one_apply, hb]) (by simp)]; simp
theorem fockSubst_mul (p : D.what₂.Tau → ℕ) (u u' : GLR D n) :
    fockSubst (m := m) p (u * u') = (fockSubst p u).comp (fockSubst p u') := by
  refine MvPolynomial.algHom_ext fun v => ?_
  rw [AlgHom.comp_apply, fockSubst, fockSubst, fockSubst, aeval_X, aeval_X]
  split_ifs with h
  · simp only [map_sum, map_mul, aeval_C, aeval_X, if_pos h, Pi.mul_apply, _root_.mul_inv_rev, Units.val_mul,
      Matrix.mul_apply, algebraMap_eq, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm
  · simp only [map_sum, map_mul, aeval_C, aeval_X, if_neg h, Pi.mul_apply, Units.val_mul,
      Matrix.mul_apply, algebraMap_eq, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
def detFam (e : D.what₂.Tau → ℤ) : GLR D n →* ℂˣ where
  toFun u := ∏ τ, GeneralLinearGroup.det (u τ) ^ e τ
  map_one' := by simp
  map_mul' u u' := by simp [mul_zpow, Finset.prod_mul_distrib]
def inBasis (B : GLR D n) : GLR D n →* GLR D n := (MulAut.conj B⁻¹).toMonoidHom
def fockGL (m : ℕ) (w : Weight D n) (B : GLR D n) : GLR D n →* Module.End ℂ (PolF D m n) where
  toFun u := (((detFam w.c u)⁻¹ : ℂˣ) : ℂ) • (fockSubst w.p (inBasis B u)).toLinearMap
  map_one' := by
    rw [map_one, map_one, fockSubst_one, inv_one, Units.val_one, one_smul]; rfl
  map_mul' u u' := by
    refine LinearMap.ext fun P => ?_
    simp only [map_mul, fockSubst_mul, Module.End.mul_apply, LinearMap.smul_apply, AlgHom.toLinearMap_apply,
      AlgHom.comp_apply, map_smul, smul_smul, mul_inv, Units.val_mul, mul_comm]
theorem fockGL_apply (w : Weight D n) (B u : GLR D n) (P : PolF D m n) :
    fockGL m w B u P = (((detFam w.c u)⁻¹ : ℂˣ) : ℂ) • fockSubst w.p (inBasis B u) P := rfl
def Weight.delta (m : ℕ) (w : Weight D n) : PolF D m n := Datum.delta w.p w.q w.ap w.am
def harm (m : ℕ) (w : Weight D n) (B : GLR D n) : Submodule ℂ (PolF D m n) :=
  Submodule.span ℂ (Set.range fun u => fockGL m w B u (w.delta m))
def fockPt (p : D.what₂.Tau → ℕ) (y : GLR D n) (v : FVar D m n) : ℂ :=
  if v.2.1.val < p v.1 then (if h : v.2.1.val < n then (y v.1).val v.2.2 ⟨v.2.1.val, h⟩ else 0)
  else (if h : v.2.1.val - p v.1 < n then ((y v.1)⁻¹).val (Fin.rev ⟨v.2.1.val - p v.1, h⟩) v.2.2 else 0)
def harmFn (m : ℕ) (w : Weight D n) (B : GLR D n) : PolF D m n →ₗ[ℂ] (GLR D n → ℂ) :=
  LinearMap.pi fun x => ((detFam w.c (B⁻¹ * x) : ℂˣ) : ℂ) • (aeval (fockPt w.p (B⁻¹ * x))).toLinearMap
section Coef
variable {K : Type} [Field K] (σ : K →+* ℂ)
def coefFn (lam : D.what₂.Tau → DomWeight n) (F : Pol K D.what₂.Tau n) (x : GLR D n) : ℂ :=
  ((detFam (fun τ => (lam τ).detShift) x : ℂˣ) : ℂ) * eval₂Hom σ (fun v => (x v.1).val v.2.1 v.2.2) F
variable [NumberField K] (emb : D.what₂.Tau → (D.host.E →+* K)) (O : Subring ℂ)
structure IsCoefRing : Prop where
  emb : ∀ τ, σ.comp (emb τ) = tauE D τ
  int : ∀ a : 𝓞 K, σ a ∈ O
def coefLatFn (lam : D.what₂.Tau → DomWeight n) (M : Submodule (𝓞 D.host.E) (Fin n → D.host.E)) :
    Submodule O (GLR D n → ℂ) :=
  Submodule.span O {φ | ∃ F ∈ nabAtr emb lam M, φ = coefFn σ lam (F : VV K lam)}
def harmLat (m : ℕ) (w : Weight D n) (B : GLR D n) (M : Submodule (𝓞 D.host.E) (Fin n → D.host.E)) :
    Submodule O (PolF D m n) :=
  (harm m w B).restrictScalars O ⊓ (coefLatFn σ emb O w.lam M).comap ((harmFn m w B).restrictScalars O)
variable {σ emb O}
end Coef
def Weight.first (D : D7) (n : ℕ) (p q : D.what₂.Tau → ℕ) (c : D.what₂.Tau → ℤ) : Weight D n where
  p := p
  q := q
  ap _ i := if i = 0 then 1 else 0
  am _ _ := 0
  c := c
  lam τ := ⟨fun i => (if i.val = 0 then 1 else 0) + c τ, fun i j hij => by
    have : i.val ≤ j.val := hij
    dsimp only
    split_ifs <;> omega⟩
example (p : D.what₂.Tau → ℕ) (y : GLR D n) (τ : D.what₂.Tau) (i a : Fin n) (hi : i.val < p τ) :
    aeval (fockPt (m := n) p y) (X (τ, i, a) : PolF D n n) = (y τ).val a i := by
  simp [fockPt, hi]
example (y : GLR D (n + 1)) (τ : D.what₂.Tau) (a : Fin (n + 1)) :
    aeval (fockPt (m := 1) (fun _ => 0) y) (X (τ, 0, a) : PolF D 1 (n + 1)) = ((y τ)⁻¹).val (Fin.last n) a := by
  simp [fockPt]
example (w : Weight D n) (B u : GLR D n) :
    fockGL m w B u 1 = ((∏ τ, GeneralLinearGroup.det (u τ) ^ (-w.c τ) : ℂˣ) : ℂ) • (1 : PolF D m n) := by
  rw [fockGL_apply, map_one]
  congr 2
  simp [detFam, Finset.prod_inv_distrib]
end GlobalTheory.ExportSeries
end


