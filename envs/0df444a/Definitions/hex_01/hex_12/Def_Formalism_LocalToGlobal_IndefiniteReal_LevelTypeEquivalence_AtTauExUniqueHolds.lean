-- Prove2me | Definitions.hex_01.hex_12.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_AtTauExUniqueHolds
-- name    : Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_AtTauExUniqueHolds
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T12:47:59.48051+00:00
-- url     : https://prove2.me/theorems/0112be51-b3c1-5f51-b2ba-6147198f59a2
-- title:
--   At Tau Ex Unique Holds
-- statement:
--   Definitions and structural lemmas for At Tau Ex Unique Holds, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/AtTauExUniqueHolds.lean

import Definitions.hex_30.hex_87.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_InfFam
import Definitions.hex_82.hex_65.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_ContinuousTensMap
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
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
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta NumberField Matrix
open scoped TensorProduct
namespace Formalism.IndefR.Eqv
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 200000
open Classical
variable (D : D7)
def basAF : Module.Basis (Fin 2) (AF D.host.F) (AE D) := Algebra.TensorProduct.basis (AF D.host.F) (basE D)
def basAf : Module.Basis (Fin 2) (Af D.host.F) (Af D.host.F ⊗[D.host.F] D.host.E) :=
  Algebra.TensorProduct.basis (Af D.host.F) (basE D)
theorem repr_infPart (x : AE D) (k : Fin 2) :
    (basA D).repr (infPart D x) k = fstA D.host.F ((basAF D).repr x k) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a e => simp [infPart, basA, basAF, Algebra.TensorProduct.basis_repr_tmul]
  | add x y hx hy => simp only [map_add, Finsupp.add_apply, hx, hy]
theorem repr_finPart (x : AE D) (k : Fin 2) :
    (basAf D).repr (finPart D x) k = sndA D.host.F ((basAF D).repr x k) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a e => simp [finPart, basAf, basAF, Algebra.TensorProduct.basis_repr_tmul]
  | add x y hx hy => simp only [map_add, Finsupp.add_apply, hx, hy]
theorem ae_ext {x x' : AE D} (h1 : infPart D x = infPart D x') (h2 : finPart D x = finPart D x') : x = x' := by
  apply (basAF D).ext_elem
  intro k
  have e1 := congrArg (fun y => (basA D).repr y k) h1
  have e2 := congrArg (fun y => (basAf D).repr y k) h2
  simp only [repr_infPart, repr_finPart] at e1 e2
  exact Prod.ext e1 e2
def glueA (y : Ainf D.host.F ⊗[D.host.F] D.host.E) (z : Af D.host.F ⊗[D.host.F] D.host.E) : AE D :=
  (basAF D).equivFun.symm fun k => pairA D.host.F ((basA D).repr y k) ((basAf D).repr z k)
theorem repr_glueA (y : Ainf D.host.F ⊗[D.host.F] D.host.E) (z : Af D.host.F ⊗[D.host.F] D.host.E) (k : Fin 2) :
    (basAF D).repr (glueA D y z) k = pairA D.host.F ((basA D).repr y k) ((basAf D).repr z k) := by
  unfold glueA
  rw [← (basAF D).equivFun_apply, LinearEquiv.apply_symm_apply]
theorem infPart_glueA (y : Ainf D.host.F ⊗[D.host.F] D.host.E) (z : Af D.host.F ⊗[D.host.F] D.host.E) :
    infPart D (glueA D y z) = y := by
  apply (basA D).ext_elem
  intro k
  rw [repr_infPart, repr_glueA]
  rfl
theorem finPart_glueA (y : Ainf D.host.F ⊗[D.host.F] D.host.E) (z : Af D.host.F ⊗[D.host.F] D.host.E) :
    finPart D (glueA D y z) = z := by
  apply (basAf D).ext_elem
  intro k
  rw [repr_finPart, repr_glueA]
  rfl
def psiT (τ : D.what₂.Tau) : AE D →+* ℂ := (thetaC D τ).comp (infPart D)
theorem psiT_glueA (τ : D.what₂.Tau) (f : D.what₂.Tau → ℂ) (z : Af D.host.F ⊗[D.host.F] D.host.E) :
    psiT D τ (glueA D (splitInv D f) z) = f τ := by
  show thetaC D τ (infPart D (glueA D (splitInv D f) z)) = f τ
  rw [infPart_glueA, thetaC_splitInv]
theorem ae_ext' {x x' : AE D} (h1 : ∀ τ, psiT D τ x = psiT D τ x') (h2 : finPart D x = finPart D x') : x = x' := by
  refine ae_ext D ?_ h2
  rw [← sub_eq_zero]
  apply thetaC_inj D
  intro τ
  rw [map_sub, sub_eq_zero]
  exact h1 τ
theorem mat_ext {m n : ℕ} {A B : Matrix (Fin m) (Fin n) (AE D)} (h1 : ∀ τ, A.map (psiT D τ) = B.map (psiT D τ))
    (h2 : A.map (finPart D) = B.map (finPart D)) : A = B := by
  ext i j
  apply ae_ext' D
  · intro τ
    exact congrArg (fun M => M i j) (h1 τ)
  · exact congrArg (fun M => M i j) h2
theorem infPart_sigR (x : AE D) :
    infPart D (sigR (AF D.host.F) D.sp.cm.sig x) = sigR (Ainf D.host.F) D.sp.cm.sig (infPart D x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a e => simp [infPart, sigR]
  | add x y hx hy => simp only [map_add, hx, hy]
theorem finPart_sigR (x : AE D) :
    finPart D (sigR (AF D.host.F) D.sp.cm.sig x) = sigR (Af D.host.F) D.sp.cm.sig (finPart D x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a e => simp [finPart, sigR]
  | add x y hx hy => simp only [map_add, hx, hy]
theorem thetaC_sigR (τ : D.what₂.Tau) (y : Ainf D.host.F ⊗[D.host.F] D.host.E) :
    thetaC D τ (sigR (Ainf D.host.F) D.sp.cm.sig y) = starRingEnd ℂ (thetaC D τ y) := by
  induction y using TensorProduct.induction_on with
  | zero => simp
  | tmul a e =>
    have hs : sigR (Ainf D.host.F) D.sp.cm.sig (a ⊗ₜ[D.host.F] e) = a ⊗ₜ[D.host.F] (D.sp.cm.sig e) := by
      simp [sigR]
    rw [hs, thetaC_tmul, thetaC_tmul, map_mul, gW_real, Complex.conj_ofReal]
    congr 1
    have he : D.sp.cm.sig e = star e := rfl
    rw [he, tauE_star]
  | add x y hx hy => simp only [map_add, hx, hy]
theorem psiT_sigR (τ : D.what₂.Tau) (x : AE D) :
    psiT D τ (sigR (AF D.host.F) D.sp.cm.sig x) = starRingEnd ℂ (psiT D τ x) := by
  show thetaC D τ (infPart D (sigR (AF D.host.F) D.sp.cm.sig x)) = starRingEnd ℂ (thetaC D τ (infPart D x))
  rw [infPart_sigR, thetaC_sigR]
theorem psiT_inclR (τ : D.what₂.Tau) (e : D.host.E) : psiT D τ (inclR (AF D.host.F) e) = tauE D τ e := by
  simp [psiT, inclR, infPart, thetaC]
  rfl
theorem finPart_inclR (e : D.host.E) : finPart D (inclR (AF D.host.F) e) = inclR (Af D.host.F) e := by
  simp [finPart, inclR]
variable (V : HSp D)
theorem cT_map_psiT (τ : D.what₂.Tau) (M : Matrix (Fin V.rank) (Fin V.rank) (AE D)) :
    (Formalism.UG.cT (sigR (AF D.host.F) D.sp.cm.sig) M).map (psiT D τ) = (M.map (psiT D τ))ᴴ := by
  ext i j
  simp [Formalism.UG.cT, psiT_sigR]
theorem cT_map_fin (M : Matrix (Fin V.rank) (Fin V.rank) (AE D)) :
    (Formalism.UG.cT (sigR (AF D.host.F) D.sp.cm.sig) M).map (finPart D) =
      Formalism.UG.cT (sigR (Af D.host.F) D.sp.cm.sig) (M.map (finPart D)) := by
  ext i j
  simp [Formalism.UG.cT, finPart_sigR]
theorem JR_map_psiT (τ : D.what₂.Tau) : (JR (AF D.host.F) V.gram).map (psiT D τ) = gramAt D V τ := by
  ext i j
  simp [JR, gramAt, psiT_inclR]
theorem JR_map_fin : (JR (AF D.host.F) V.gram).map (finPart D) = JR (Af D.host.F) V.gram := by
  ext i j
  simp [JR, finPart_inclR]
def atM (τ : D.what₂.Tau) (g : Matrix (Fin V.rank) (Fin V.rank) ℂ) : Matrix (Fin V.rank) (Fin V.rank) (AE D) :=
  Matrix.of fun i j => glueA D (splitInv D fun τ' => if τ' = τ then g i j else (1 : Matrix (Fin V.rank) (Fin V.rank) ℂ) i j)
    ((1 : Matrix (Fin V.rank) (Fin V.rank) (Af D.host.F ⊗[D.host.F] D.host.E)) i j)
theorem psi_atM (τ τ' : D.what₂.Tau) (g : Matrix (Fin V.rank) (Fin V.rank) ℂ) :
    (atM D V τ g).map (psiT D τ') = if τ' = τ then g else 1 := by
  ext i j
  simp only [atM, Matrix.map_apply, Matrix.of_apply, psiT_glueA]
  split_ifs <;> rfl
theorem fin_atM (τ : D.what₂.Tau) (g : Matrix (Fin V.rank) (Fin V.rank) ℂ) : (atM D V τ g).map (finPart D) = 1 := by
  ext i j
  simp only [atM, Matrix.map_apply, Matrix.of_apply, finPart_glueA]
theorem atM_mul (τ : D.what₂.Tau) (g g' : Matrix (Fin V.rank) (Fin V.rank) ℂ) :
    atM D V τ (g * g') = atM D V τ g * atM D V τ g' := by
  apply mat_ext D
  · intro τ'
    rw [Matrix.map_mul, psi_atM, psi_atM, psi_atM]
    split_ifs <;> simp
  · rw [Matrix.map_mul, fin_atM, fin_atM, fin_atM, mul_one]
theorem atM_one (τ : D.what₂.Tau) : atM D V τ 1 = 1 := by
  apply mat_ext D
  · intro τ'
    rw [psi_atM]
    simp
  · rw [fin_atM]
    simp
theorem atM_unitary (τ : D.what₂.Tau) (g : Matrix (Fin V.rank) (Fin V.rank) ℂ)
    (hg : gᴴ * gramAt D V τ * g = gramAt D V τ) :
    Formalism.UG.cT (sigR (AF D.host.F) D.sp.cm.sig) (atM D V τ g) * JR (AF D.host.F) V.gram * atM D V τ g =
      JR (AF D.host.F) V.gram := by
  apply mat_ext D
  · intro τ'
    rw [Matrix.map_mul, Matrix.map_mul, cT_map_psiT, JR_map_psiT, psi_atM]
    split_ifs with h
    · subst h
      exact hg
    · simp
  · rw [Matrix.map_mul, Matrix.map_mul, cT_map_fin, JR_map_fin, fin_atM]
    simp [Formalism.UG.cT]
theorem gram_det_ne' : V.gram.det ≠ 0 := by
  intro h
  obtain ⟨c, hc0, hc⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
  apply hc0
  have hi : ∀ i, V.hT (V.frame i) (∑ j, c j • V.frame j) = 0 := by
    intro i
    have h1 := congrFun hc i
    simp only [Matrix.mulVec, dotProduct, Formalism.BasicNotions.HSpace.gram, Pi.zero_apply] at h1
    rw [map_sum]
    simp only [map_smul, smul_eq_mul]
    rw [← h1]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hker : ∀ x, V.hT x (∑ j, c j • V.frame j) = 0 := by
    intro x
    have hx : x = ∑ i, V.frame.repr x i • V.frame i := (V.frame.sum_repr x).symm
    rw [hx, map_sum V.hT, LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [LinearMap.map_smulₛₗ, LinearMap.smul_apply, hi i, smul_zero]
  have hy0 : ∑ j, c j • V.frame j = 0 := V.nondeg.2 _ hker
  funext j
  exact Fintype.linearIndependent_iff.1 V.frame.linearIndependent c hy0 j
theorem gramAt_isUnit (τ : D.what₂.Tau) : IsUnit (gramAt D V τ).det := by
  have hd : (gramAt D V τ).det = tauE D τ V.gram.det := (RingHom.map_det (tauE D τ) V.gram).symm
  rw [isUnit_iff_ne_zero, hd]
  exact (map_ne_zero _).mpr (gram_det_ne' D V)
def ginv (τ : D.what₂.Tau) (g : Matrix (Fin V.rank) (Fin V.rank) ℂ) : Matrix (Fin V.rank) (Fin V.rank) ℂ :=
  (gramAt D V τ)⁻¹ * gᴴ * gramAt D V τ
theorem ginv_mul (τ : D.what₂.Tau) (g : Matrix (Fin V.rank) (Fin V.rank) ℂ) (hg : gᴴ * gramAt D V τ * g = gramAt D V τ) :
    ginv D V τ g * g = 1 := by
  unfold ginv
  rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc gᴴ, hg,
    Matrix.nonsing_inv_mul _ (gramAt_isUnit D V τ)]
theorem mul_ginv (τ : D.what₂.Tau) (g : Matrix (Fin V.rank) (Fin V.rank) ℂ) (hg : gᴴ * gramAt D V τ * g = gramAt D V τ) :
    g * ginv D V τ g = 1 := by
  have h1 := ginv_mul D V τ g hg
  rw [← Matrix.inv_eq_left_inv h1]
  exact Matrix.mul_nonsing_inv g (Matrix.isUnit_det_of_left_inverse h1)
def atGL (τ : D.what₂.Tau) (g : Matrix (Fin V.rank) (Fin V.rank) ℂ) (hg : gᴴ * gramAt D V τ * g = gramAt D V τ) :
    GL (Fin V.rank) (AE D) :=
  ⟨atM D V τ g, atM D V τ (ginv D V τ g), by rw [← atM_mul, mul_ginv D V τ g hg, atM_one],
    by rw [← atM_mul, ginv_mul D V τ g hg, atM_one]⟩
def atH (τ : D.what₂.Tau) (g : Matrix (Fin V.rank) (Fin V.rank) ℂ) (hg : gᴴ * gramAt D V τ * g = gramAt D V τ) : GA D V :=
  (⟨atGL D V τ g hg, atM_unitary D V τ g hg⟩ : HR (AF D.host.F) D.sp.cm.sig V.gram)
def matA (h : GA D V) : Matrix (Fin V.rank) (Fin V.rank) (AE D) :=
  (HA.mat (AF D.host.F) D.sp.cm.sig V.gram h).1
end Formalism.IndefR.Eqv
end


