-- Prove2me | Definitions.hex_14.hex_5b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_HelpSng
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_HelpSng
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T13:32:05.116061+00:00
-- url     : https://prove2.me/theorems/145b6296-5b38-4235-8453-39582b346896
-- title:
--   Help Sng
-- statement:
--   Definitions and structural lemmas for Help Sng, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalVolumeIndices/HelpSng.lean

import Mathlib
import Definitions.hex_fd.hex_7b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_Single
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Measures Formalism.L2.SG.Sub Formalism.L2.SG.TypedSets NumberField IsDedekindDomain
open Formalism.MainNotions.S (AutInst)
variable (I : AutInst) (p : HeightOneSpectrum (𝓞 I.F))
abbrev eP : Af I.F ⊗[I.F] I.E := chi I p ⊗ₜ[I.F] (1 : I.E)
theorem HelpSng_sL_mul (a b : Fv I.F p) : sL I p (a * b) = sL I p a * sL I p b := by
  show singleV I.F p (a * b) = singleV I.F p a * singleV I.F p b
  apply FiniteAdeleRing.ext; intro v
  rw [Comp_mul_apply]
  by_cases h : v = p
  · subst h; simp only [Comp_single_same]
  · simp only [Comp_single_ne I p v h, mul_zero]
theorem localTheta_tmul (a : Fv I.F p) (b : I.E) :
    thetaP I p (a ⊗ₜ[I.F] b) = sL I p a ⊗ₜ[I.F] b := rfl
theorem HelpSng_theta_mul (x y : Fv I.F p ⊗[I.F] I.E) :
    thetaP I p (x * y) = thetaP I p x * thetaP I p y := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [zero_mul, map_zero]
  | tmul a b =>
    induction y using TensorProduct.induction_on with
    | zero => simp only [mul_zero, map_zero]
    | tmul c d =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, localTheta_tmul, localTheta_tmul, localTheta_tmul,
        Algebra.TensorProduct.tmul_mul_tmul, HelpSng_sL_mul]
    | add y1 y2 h1 h2 => simp only [mul_add, map_add, h1, h2]
  | add x1 x2 h1 h2 => simp only [add_mul, map_add, h1, h2]
theorem HelpSng_theta_one : thetaP I p 1 = eP I p := by
  rw [Algebra.TensorProduct.one_def, localTheta_tmul]
  rfl
theorem HelpSng_theta_inclR (x : I.E) :
    thetaP I p (inclR (Fv I.F p) x) = eP I p * inclR (Af I.F) x := by
  have h1 : inclR (Fv I.F p) x = (1 : Fv I.F p) ⊗ₜ[I.F] x := rfl
  have h2 : inclR (Af I.F) x = (1 : Af I.F) ⊗ₜ[I.F] x := rfl
  rw [h1, h2, localTheta_tmul]
  show sL I p 1 ⊗ₜ[I.F] x = (chi I p ⊗ₜ[I.F] (1 : I.E)) * ((1 : Af I.F) ⊗ₜ[I.F] x)
  rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  rfl
theorem HelpSng_e_theta (t : Fv I.F p ⊗[I.F] I.E) : eP I p * thetaP I p t = thetaP I p t := by
  induction t using TensorProduct.induction_on with
  | zero => simp only [mul_zero, map_zero]
  | tmul a b =>
    rw [localTheta_tmul]
    show (chi I p ⊗ₜ[I.F] (1 : I.E)) * (sL I p a ⊗ₜ[I.F] b) = sL I p a ⊗ₜ[I.F] b
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, show chi I p = sL I p 1 from rfl,
      ← HelpSng_sL_mul, one_mul]
  | add x y hx hy => simp only [mul_add, map_add, hx, hy]
theorem idempotent_complement_mul (t : Fv I.F p ⊗[I.F] I.E) : (1 - eP I p) * thetaP I p t = 0 := by
  rw [sub_mul, one_mul, HelpSng_e_theta, sub_self]
theorem HelpSng_e_idem : eP I p * eP I p = eP I p := by
  have h := HelpSng_e_theta I p 1
  rwa [HelpSng_theta_one] at h
theorem idempotent_complement_idem : (1 - eP I p) * (1 - eP I p) = 1 - eP I p := by
  rw [sub_mul, one_mul, mul_sub, mul_one, HelpSng_e_idem, sub_self, sub_zero]
theorem sigR_tmul_lemma_3 {R : Type} [CommRing R] [Algebra I.F R] (a : R) (b : I.E) :
    sigR R I.cm.sig (a ⊗ₜ[I.F] b) = a ⊗ₜ[I.F] I.cm.sig b := rfl
theorem HelpSng_sig_e : sigR (Af I.F) I.cm.sig (eP I p) = eP I p := by
  show sigR (Af I.F) I.cm.sig (chi I p ⊗ₜ[I.F] (1 : I.E)) = chi I p ⊗ₜ[I.F] (1 : I.E)
  rw [sigR_tmul_lemma_3, map_one]
theorem HelpSng_sig_theta (t : Fv I.F p ⊗[I.F] I.E) :
    sigR (Af I.F) I.cm.sig (thetaP I p t) = thetaP I p (sigR (Fv I.F p) I.cm.sig t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul a b => rw [localTheta_tmul, sigR_tmul_lemma_3, sigR_tmul_lemma_3, localTheta_tmul]
  | add x y hx hy => simp only [map_add, hx, hy]
def mixM {m o : Type} (A : Matrix m o (Af I.F ⊗[I.F] I.E)) (K : Matrix m o (Fv I.F p ⊗[I.F] I.E)) :
    Matrix m o (Af I.F ⊗[I.F] I.E) :=
  (1 - eP I p) • A + K.map (thetaP I p)
theorem HelpSng_mix_mul {m o q : Type} [Fintype o] (A : Matrix m o (Af I.F ⊗[I.F] I.E))
    (K : Matrix m o (Fv I.F p ⊗[I.F] I.E)) (B : Matrix o q (Af I.F ⊗[I.F] I.E))
    (L : Matrix o q (Fv I.F p ⊗[I.F] I.E)) :
    mixM I p A K * mixM I p B L = mixM I p (A * B) (K * L) := by
  ext i j
  simp only [mixM, Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
    map_sum, Finset.mul_sum, HelpSng_theta_mul]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  linear_combination (A i k * B k j) * idempotent_complement_idem I p + A i k * idempotent_complement_mul I p (L k j) +
    B k j * idempotent_complement_mul I p (K i k)
theorem HelpSng_mix_one {m : Type} [DecidableEq m] :
    mixM I p (1 : Matrix m m (Af I.F ⊗[I.F] I.E)) (1 : Matrix m m (Fv I.F p ⊗[I.F] I.E)) = 1 := by
  ext i j
  simp only [mixM, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, Matrix.one_apply]
  split_ifs
  · rw [HelpSng_theta_one]; ring
  · rw [map_zero]; ring
theorem HelpSng_JR_split :
    mixM I p (JR (Af I.F) I.J) (JR (Fv I.F p) I.J) = JR (Af I.F) I.J := by
  ext i j
  show (1 - eP I p) * inclR (Af I.F) (I.J i j) + thetaP I p (inclR (Fv I.F p) (I.J i j)) =
    inclR (Af I.F) (I.J i j)
  rw [HelpSng_theta_inclR]
  ring
theorem HelpSng_cT_mix {m o : Type} (A : Matrix m o (Af I.F ⊗[I.F] I.E))
    (K : Matrix m o (Fv I.F p ⊗[I.F] I.E)) :
    Formalism.UG.cT (sigR (Af I.F) I.cm.sig) (mixM I p A K) =
      mixM I p (Formalism.UG.cT (sigR (Af I.F) I.cm.sig) A) (Formalism.UG.cT (sigR (Fv I.F p) I.cm.sig) K) := by
  ext i j
  show sigR (Af I.F) I.cm.sig (mixM I p A K j i) = mixM I p (Formalism.UG.cT (sigR (Af I.F) I.cm.sig) A)
    (Formalism.UG.cT (sigR (Fv I.F p) I.cm.sig) K) i j
  simp only [mixM, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, map_add, map_mul,
    map_sub, map_one, HelpSng_sig_e, HelpSng_sig_theta]
  rfl
theorem HelpSng_cT_one :
    Formalism.UG.cT (sigR (Af I.F) I.cm.sig) (1 : Matrix (Fin I.n) (Fin I.n) (Af I.F ⊗[I.F] I.E)) = 1 := by
  show ((1 : Matrix (Fin I.n) (Fin I.n) (Af I.F ⊗[I.F] I.E)).map (sigR (Af I.F) I.cm.sig))ᵀ = 1
  rw [Matrix.map_one _ (map_zero _) (map_one _), Matrix.transpose_one]
def sngGL (k : GL (Fin I.n) (Fv I.F p ⊗[I.F] I.E)) : GL (Fin I.n) (Af I.F ⊗[I.F] I.E) where
  val := mixM I p 1 (k : Matrix (Fin I.n) (Fin I.n) (Fv I.F p ⊗[I.F] I.E))
  inv := mixM I p 1 ((k⁻¹ : GL (Fin I.n) (Fv I.F p ⊗[I.F] I.E)) : Matrix (Fin I.n) (Fin I.n) _)
  val_inv := by rw [HelpSng_mix_mul, Matrix.one_mul, Units.mul_inv, HelpSng_mix_one]
  inv_val := by rw [HelpSng_mix_mul, Matrix.one_mul, Units.inv_mul, HelpSng_mix_one]
theorem HelpSng_unitary (k : HA (Fv I.F p) I.cm.sig I.J) :
    sngGL I p (HA.mat (Fv I.F p) I.cm.sig I.J k) ∈ HR (Af I.F) I.cm.sig I.J := by
  have hK : Formalism.UG.cT (sigR (Fv I.F p) I.cm.sig)
      ((HA.mat (Fv I.F p) I.cm.sig I.J k : GL (Fin I.n) (Fv I.F p ⊗[I.F] I.E)) :
        Matrix (Fin I.n) (Fin I.n) (Fv I.F p ⊗[I.F] I.E)) * JR (Fv I.F p) I.J *
      ((HA.mat (Fv I.F p) I.cm.sig I.J k : GL (Fin I.n) (Fv I.F p ⊗[I.F] I.E)) :
        Matrix (Fin I.n) (Fin I.n) (Fv I.F p ⊗[I.F] I.E)) = JR (Fv I.F p) I.J := k.2
  show Formalism.UG.cT (sigR (Af I.F) I.cm.sig) (mixM I p 1 _) * JR (Af I.F) I.J * mixM I p 1 _ = JR (Af I.F) I.J
  conv_lhs => rw [← HelpSng_JR_split I p]
  rw [HelpSng_cT_mix, HelpSng_mix_mul, HelpSng_mix_mul, hK, HelpSng_cT_one, Matrix.one_mul,
    Matrix.mul_one, HelpSng_JR_split]
def sngHA (k : HA (Fv I.F p) I.cm.sig I.J) : HA (Af I.F) I.cm.sig I.J :=
  ⟨sngGL I p (HA.mat (Fv I.F p) I.cm.sig I.J k), HelpSng_unitary I p k⟩
end PI.MassDataKppVolLemmas


