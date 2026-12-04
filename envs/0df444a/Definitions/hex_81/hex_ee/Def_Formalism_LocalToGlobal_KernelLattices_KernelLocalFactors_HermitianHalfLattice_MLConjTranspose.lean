-- Prove2me | Definitions.hex_81.hex_ee.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_HermitianHalfLattice_MLConjTranspose
-- name    : Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_HermitianHalfLattice_MLConjTranspose
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T14:02:55.418221+00:00
-- url     : https://prove2.me/theorems/81eea56c-f064-59b2-a0cb-92c5302ffd44
-- title:
--   MLConj Transpose
-- statement:
--   Definitions and structural lemmas for MLConj Transpose, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/HermitianHalfLattice/MLConjTranspose.lean

import Mathlib
import Definitions.hex_d5.hex_51.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThetaLocalEquivalence_ThIndEqAmbOfOf
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_10.hex_ec.Thm_Formalism_L2_Th1_E_AnaSys_Rd_id
import Theorems.hex_3d.hex_1c.Thm_Formalism_L2_Th1_F_TaylorWp_T_id
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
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
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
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
open NumberField IsDedekindDomain
noncomputable section
namespace Formalism.L2.Ker.TI
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker
open Formalism.L2.Th1.H (IsIsom imgLat)
section Mat
variable {E : Type} [Field E] {ι : Type} (emb : ι → E →+* ℂ)
def mL {n m : ℕ} (f : Sp E n →ₗ[E] Sp E m) (τ : ι) : Matrix (Fin m) (Fin n) ℂ :=
  Matrix.of fun i k => emb τ (f (Pi.single k 1) i)
theorem mL_apply {n m : ℕ} (f : Sp E n →ₗ[E] Sp E m) (τ : ι) (i : Fin m) (k : Fin n) :
    mL emb f τ i k = emb τ (f (Pi.single k 1) i) := rfl
theorem lin_apply_eq_sum {n m : ℕ} (f : Sp E n →ₗ[E] Sp E m) (v : Sp E n) (i : Fin m) :
    f v i = ∑ k, v k * f (Pi.single k 1) i := by
  classical
  have h := LinearMap.pi_apply_eq_sum_univ f v
  have e : ∀ k : Fin n, (fun j => if k = j then (1 : E) else 0) = Pi.single k 1 := by
    intro k; funext j; simp [Pi.single_apply, eq_comm]
  rw [h, Finset.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [e k, Pi.smul_apply, smul_eq_mul]
theorem mL_comp {n m l : ℕ} (f : Sp E m →ₗ[E] Sp E l) (g : Sp E n →ₗ[E] Sp E m) (τ : ι) :
    mL emb (f ∘ₗ g) τ = mL emb f τ * mL emb g τ := by
  ext i j
  rw [Matrix.mul_apply, mL_apply, LinearMap.comp_apply, lin_apply_eq_sum f (g (Pi.single j 1)) i, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, mul_comm]
  rfl
theorem mL_id {n : ℕ} (τ : ι) : mL emb (LinearMap.id : Sp E n →ₗ[E] Sp E n) τ = 1 := by
  classical
  ext i j
  rw [mL_apply, LinearMap.id_apply, Matrix.one_apply, Pi.single_apply]
  split_ifs <;> simp
theorem mL_equiv {n : ℕ} (g : Sp E n ≃ₗ[E] Sp E n) (τ : ι) : mL emb g.toLinearMap τ * mL emb g.symm.toLinearMap τ = 1 := by
  rw [← mL_comp]
  have : g.toLinearMap ∘ₗ g.symm.toLinearMap = LinearMap.id := by ext v i; simp
  rw [this, mL_id]
theorem mL_equiv' {n : ℕ} (g : Sp E n ≃ₗ[E] Sp E n) (τ : ι) : mL emb g.symm.toLinearMap τ * mL emb g.toLinearMap τ = 1 := by
  rw [← mL_comp]
  have : g.symm.toLinearMap ∘ₗ g.toLinearMap = LinearMap.id := by ext v i; simp
  rw [this, mL_id]
end Mat
section Unit
variable {E : Type} [Field E] [NumberField E] [StarRing E] {ι : Type} (emb : ι → E →+* ℂ)
end Unit
section RVdef
variable {X : Fields} (A : Amb X) {a b : ℕ}
abbrev zM (z : VCx X.Tau a b) (τ : X.Tau) : Matrix (Fin b) (Fin a) ℂ := Matrix.of (z τ)
def mulM (h : X.Tau → Matrix (Fin b) (Fin b) ℂ) (g : X.Tau → Matrix (Fin a) (Fin a) ℂ) (z : VCx X.Tau a b) : VCx X.Tau a b :=
  fun τ => Matrix.of.symm (h τ * zM z τ * g τ)
theorem zM_mulM (h : X.Tau → Matrix (Fin b) (Fin b) ℂ) (g : X.Tau → Matrix (Fin a) (Fin a) ℂ) (z : VCx X.Tau a b) (τ : X.Tau) :
    zM (mulM h g z) τ = h τ * zM z τ * g τ := by
  simp [zM, mulM]
theorem mulM_apply (h : X.Tau → Matrix (Fin b) (Fin b) ℂ) (g : X.Tau → Matrix (Fin a) (Fin a) ℂ) (z : VCx X.Tau a b) (τ : X.Tau) (i : Fin b) (j : Fin a) :
    mulM h g z τ i j = (h τ * zM z τ * g τ) i j := rfl
theorem mulM_mulM (h h' : X.Tau → Matrix (Fin b) (Fin b) ℂ) (g g' : X.Tau → Matrix (Fin a) (Fin a) ℂ) (z : VCx X.Tau a b) :
    mulM h g (mulM h' g' z) = mulM (fun τ => h τ * h' τ) (fun τ => g' τ * g τ) z := by
  funext τ
  simp only [mulM, zM_mulM, Matrix.mul_assoc]
theorem mulM_one (z : VCx X.Tau a b) : mulM (fun _ => (1 : Matrix (Fin b) (Fin b) ℂ)) (fun _ => (1 : Matrix (Fin a) (Fin a) ℂ)) z = z := by
  funext τ
  simp [mulM, zM]
def RV (γ : UF X.E a) (γ' : UF X.E b) : VCx X.Tau a b ≃ₗ[ℂ] VCx X.Tau a b where
  toFun := mulM (mL (X.embC A.σ₀) γ'.1.toLinearMap) (mL (X.embC A.σ₀) γ.1.symm.toLinearMap)
  invFun := mulM (mL (X.embC A.σ₀) γ'.1.symm.toLinearMap) (mL (X.embC A.σ₀) γ.1.toLinearMap)
  map_add' z w := by
    funext τ i j
    rw [Pi.add_apply, Pi.add_apply, Pi.add_apply, mulM_apply, mulM_apply, mulM_apply]
    have e : zM (z + w) τ = zM z τ + zM w τ := rfl
    rw [e, Matrix.mul_add, Matrix.add_mul, Matrix.add_apply]
  map_smul' c z := by
    funext τ i j
    rw [Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, mulM_apply, mulM_apply, RingHom.id_apply]
    have e : zM (c • z) τ = c • zM z τ := rfl
    rw [e, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply]
  left_inv z := by
    show mulM _ _ (mulM _ _ z) = z
    rw [mulM_mulM]
    simp only [mL_equiv']
    exact mulM_one z
  right_inv z := by
    show mulM _ _ (mulM _ _ z) = z
    rw [mulM_mulM]
    simp only [mL_equiv]
    exact mulM_one z
end RVdef
section Iso
variable {X : Fields} (A : Amb X) {a b : ℕ}
end Iso
end Formalism.L2.Ker.TI


