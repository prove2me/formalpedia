-- Prove2me | Definitions.hex_ca.hex_d6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_LocIdxLift
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_LocIdxLift
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T13:31:34.210837+00:00
-- url     : https://prove2.me/theorems/cad6ac50-b31f-5170-a2de-3022d7080d16
-- title:
--   Loc Idx Lift
-- statement:
--   Definitions and structural lemmas for Loc Idx Lift, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalVolumeIndices/LocIdxLift.lean

import Mathlib
import Definitions.hex_6b.hex_70.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_CompPiVLocGSame
import Definitions.hex_0c.hex_b3.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_BridgeFinK
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_63.hex_e8.Thm_PI_FinKW_local_vector_injective
import Theorems.hex_1a.hex_d4.Thm_PI_MassDataKppVolLemmas_Comp_evalV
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
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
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
namespace PI.MassDataKppVolLemmas
open scoped TensorProduct Matrix
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Measures Formalism.L2.SG.Sub NumberField IsDedekindDomain
open Formalism.MainNotions.S (AutInst)
variable (I : AutInst)
abbrev tV (v : HeightOneSpectrum (𝓞 I.F)) : Af I.F ⊗[I.F] I.E →+* Fv I.F v ⊗[I.F] I.E :=
  tensMap (E := I.E) (evalV I.F v)
theorem LocIdxLift_tV_theta_same (p : HeightOneSpectrum (𝓞 I.F)) (t : Fv I.F p ⊗[I.F] I.E) :
    tV I p (thetaP I p t) = t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a e =>
    show (Algebra.TensorProduct.map (evalV I.F p) (AlgHom.id I.F I.E))
      (TensorProduct.map (sL I p) LinearMap.id (a ⊗ₜ[I.F] e)) = a ⊗ₜ[I.F] e
    rw [TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul]
    show evalV I.F p (singleV I.F p a) ⊗ₜ[I.F] e = a ⊗ₜ[I.F] e
    rw [Comp_evalV, Comp_single_same]
  | add x y hx hy => rw [map_add, map_add, hx, hy]
theorem LocIdxLift_tV_theta_ne (p v : HeightOneSpectrum (𝓞 I.F)) (h : v ≠ p) (t : Fv I.F p ⊗[I.F] I.E) :
    tV I v (thetaP I p t) = 0 := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a e =>
    show (Algebra.TensorProduct.map (evalV I.F v) (AlgHom.id I.F I.E))
      (TensorProduct.map (sL I p) LinearMap.id (a ⊗ₜ[I.F] e)) = 0
    rw [TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul]
    show evalV I.F v (singleV I.F p a) ⊗ₜ[I.F] e = 0
    rw [Comp_evalV, Comp_single_ne I p v h, TensorProduct.zero_tmul]
  | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
theorem LocIdxLift_inj (t : Af I.F ⊗[I.F] I.E) (h : ∀ v, tV I v t = 0) : t = 0 := by
  have h0 := PI.FinKW.local_vector_injective I ((Algebra.TensorProduct.comm I.F I.E (Af I.F)).symm t) (fun v => by
    have e : PI.FinKW.psiV I v ((Algebra.TensorProduct.comm I.F I.E (Af I.F)).symm t) = tV I v t := by
      show (Algebra.TensorProduct.map (evalV I.F v) (AlgHom.id I.F I.E))
        ((Algebra.TensorProduct.comm I.F I.E (Af I.F)) ((Algebra.TensorProduct.comm I.F I.E (Af I.F)).symm t)) = _
      rw [AlgEquiv.apply_symm_apply]
      rfl
    rw [e]; exact h v)
  simpa using h0
theorem LocIdxLift_ext {m : ℕ} (M N : Matrix (Fin m) (Fin m) (Af I.F ⊗[I.F] I.E))
    (h : ∀ v, M.map (tV I v) = N.map (tV I v)) : M = N := by
  ext i j
  rw [← sub_eq_zero]
  apply LocIdxLift_inj I
  intro v
  rw [map_sub, sub_eq_zero]
  exact congrArg (fun A => A i j) (h v)
def liftM (p : HeightOneSpectrum (𝓞 I.F)) (Y : Matrix (Fin I.n) (Fin I.n) (Fv I.F p ⊗[I.F] I.E)) :
    Matrix (Fin I.n) (Fin I.n) (Af I.F ⊗[I.F] I.E) :=
  1 + (Y - 1).map (thetaP I p)
theorem LocIdxLift_liftM_same (p : HeightOneSpectrum (𝓞 I.F))
    (Y : Matrix (Fin I.n) (Fin I.n) (Fv I.F p ⊗[I.F] I.E)) : (liftM I p Y).map (tV I p) = Y := by
  ext i j
  simp only [liftM, Matrix.map_apply, Matrix.add_apply, map_add, LocIdxLift_tV_theta_same,
    Matrix.sub_apply, Matrix.one_apply]
  split_ifs <;> simp
theorem LocIdxLift_liftM_ne (p v : HeightOneSpectrum (𝓞 I.F)) (h : v ≠ p)
    (Y : Matrix (Fin I.n) (Fin I.n) (Fv I.F p ⊗[I.F] I.E)) : (liftM I p Y).map (tV I v) = 1 := by
  ext i j
  simp only [liftM, Matrix.map_apply, Matrix.add_apply, map_add, LocIdxLift_tV_theta_ne I p v h, add_zero,
    Matrix.one_apply]
  split_ifs <;> simp
theorem LocIdxLift_map_one (v : HeightOneSpectrum (𝓞 I.F)) :
    (1 : Matrix (Fin I.n) (Fin I.n) (Af I.F ⊗[I.F] I.E)).map (tV I v) = 1 :=
  Matrix.map_one _ (map_zero _) (map_one _)
def liftGL (p : HeightOneSpectrum (𝓞 I.F)) (y : GL (Fin I.n) (Fv I.F p ⊗[I.F] I.E)) :
    GL (Fin I.n) (Af I.F ⊗[I.F] I.E) where
  val := liftM I p y
  inv := liftM I p ↑y⁻¹
  val_inv := by
    apply LocIdxLift_ext I
    intro v
    rw [Matrix.map_mul, LocIdxLift_map_one]
    by_cases h : v = p
    · subst h; rw [LocIdxLift_liftM_same, LocIdxLift_liftM_same, Units.mul_inv]
    · rw [LocIdxLift_liftM_ne I p v h, LocIdxLift_liftM_ne I p v h, mul_one]
  inv_val := by
    apply LocIdxLift_ext I
    intro v
    rw [Matrix.map_mul, LocIdxLift_map_one]
    by_cases h : v = p
    · subst h; rw [LocIdxLift_liftM_same, LocIdxLift_liftM_same, Units.inv_mul]
    · rw [LocIdxLift_liftM_ne I p v h, LocIdxLift_liftM_ne I p v h, mul_one]
theorem LocIdxLift_cT_map {A B : Type} [CommRing A] [CommRing B] (s : A →+* A) (s' : B →+* B) (f : A →+* B)
    (hf : f.comp s = s'.comp f) {m : ℕ} (M : Matrix (Fin m) (Fin m) A) :
    (Formalism.UG.cT s M).map f = Formalism.UG.cT s' (M.map f) := by
  ext i j
  simp only [Formalism.UG.cT, Matrix.map_apply, Matrix.transpose_apply]
  exact congrArg (fun φ : A →+* B => φ (M j i)) hf
theorem LocIdxLift_mem (p : HeightOneSpectrum (𝓞 I.F)) (y : HA (Fv I.F p) I.cm.sig I.J) :
    liftGL I p (HA.mat (Fv I.F p) I.cm.sig I.J y) ∈ HR (Af I.F) I.cm.sig I.J := by
  show Formalism.UG.cT (sigR (Af I.F) I.cm.sig) (liftM I p _) * JR (Af I.F) I.J * liftM I p _ = JR (Af I.F) I.J
  apply LocIdxLift_ext I
  intro v
  have hJ : (JR (Af I.F) I.J).map (tV I v) = JR (Fv I.F v) I.J := by
    ext i j
    simp [JR, tV, tensMap_inclR]
  rw [Matrix.map_mul, Matrix.map_mul,
    LocIdxLift_cT_map _ (sigR (Fv I.F v) I.cm.sig) _ (tensMap_sigR (evalV I.F v) I.cm.sig), hJ]
  by_cases h : v = p
  · subst h
    rw [LocIdxLift_liftM_same]
    exact y.2
  · rw [LocIdxLift_liftM_ne I p v h, Formalism.UG.cT_one, one_mul, mul_one]
def liftHA (p : HeightOneSpectrum (𝓞 I.F)) (y : HA (Fv I.F p) I.cm.sig I.J) : HA (Af I.F) I.cm.sig I.J :=
  ⟨liftGL I p (HA.mat (Fv I.F p) I.cm.sig I.J y), LocIdxLift_mem I p y⟩
variable (hb : Formalism.L2.SG.AdBridge.AdBridgeIso I)
end PI.MassDataKppVolLemmas


