-- Prove2me | Definitions.hex_21.hex_b6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_EvalVOpen
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_EvalVOpen
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T12:34:51.655055+00:00
-- url     : https://prove2.me/theorems/21b6262a-766a-53e0-a8f9-92341a07b779
-- title:
--   Eval VOpen
-- statement:
--   Definitions and structural lemmas for Eval VOpen, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LevelStructures/EvalVOpen.lean

import Mathlib
import Definitions.hex_42.hex_ff.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_FinProjOpen
import Definitions.hex_40.hex_6f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_SdUniq
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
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
namespace MassDataLevelSSteps
namespace EvalVW
open scoped TensorProduct
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Measures
variable {F E : Type} [Field F] [Field E] [Algebra F E]
variable {R R' : Type} [CommRing R] [Algebra F R] [CommRing R'] [Algebra F R']
variable (j : R' →ₗ[F] R)
def Jt : R' ⊗[F] E →ₗ[F] R ⊗[F] E := TensorProduct.map j LinearMap.id
theorem Jt_tmul (a : R') (e : E) : Jt (E := E) j (a ⊗ₜ e) = j a ⊗ₜ e := rfl
variable {j}
theorem Jt_mul (hj : ∀ x y, j (x * y) = j x * j y) (x y : R' ⊗[F] E) :
    Jt j (x * y) = Jt j x * Jt j y := by
  induction x using TensorProduct.induction_on with
  | zero => rw [zero_mul, map_zero, zero_mul]
  | tmul a e =>
    induction y using TensorProduct.induction_on with
    | zero => rw [mul_zero, map_zero, mul_zero]
    | tmul b e' =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, Jt_tmul, Jt_tmul, Jt_tmul, hj, Algebra.TensorProduct.tmul_mul_tmul]
    | add y y' hy hy' => rw [mul_add, map_add, hy, hy', map_add, mul_add]
  | add x x' hx hx' => rw [add_mul, map_add, hx, hx', map_add, add_mul]
def eps (j : R' →ₗ[F] R) : R ⊗[F] E := Jt j 1
theorem Jt_mul_eps (hj : ∀ x y, j (x * y) = j x * j y) (x : R' ⊗[F] E) : Jt j x * eps (E := E) j = Jt j x := by
  rw [eps, ← Jt_mul hj, mul_one]
theorem eps_mul_Jt (hj : ∀ x y, j (x * y) = j x * j y) (x : R' ⊗[F] E) : eps (E := E) j * Jt j x = Jt j x := by
  rw [eps, ← Jt_mul hj, one_mul]
theorem eps_mul_eps (hj : ∀ x y, j (x * y) = j x * j y) : eps (E := E) j * eps (E := E) j = eps (E := E) j :=
  Jt_mul_eps hj 1
theorem Jt_inclR (e : E) : Jt j (inclR R' e) = eps (E := E) j * inclR R e := by
  show Jt j ((1 : R') ⊗ₜ e) = Jt j ((1 : R') ⊗ₜ (1 : E)) * ((1 : R) ⊗ₜ e)
  rw [Jt_tmul, Jt_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
theorem sigR_Jt (σ : E →ₐ[F] E) (x : R' ⊗[F] E) : sigR R σ (Jt j x) = Jt j (sigR R' σ x) := by
  induction x using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero, map_zero, map_zero]
  | tmul a e =>
    show Algebra.TensorProduct.map (AlgHom.id F R) σ (Jt j (a ⊗ₜ e)) =
      Jt j (Algebra.TensorProduct.map (AlgHom.id F R') σ (a ⊗ₜ e))
    rw [Jt_tmul, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul, Jt_tmul]
    rfl
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
section Mat
variable {n : ℕ}
def secM (j : R' →ₗ[F] R) (M : Matrix (Fin n) (Fin n) (R' ⊗[F] E)) : Matrix (Fin n) (Fin n) (R ⊗[F] E) :=
  M.map (Jt j) + (1 - eps (E := E) j) • (1 : Matrix (Fin n) (Fin n) (R ⊗[F] E))
variable (hj : ∀ x y, j (x * y) = j x * j y)
include hj
theorem mapJ_mul (A B : Matrix (Fin n) (Fin n) (R' ⊗[F] E)) :
    (A * B).map (Jt j) = A.map (Jt j) * B.map (Jt j) := by
  ext i k
  simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, Jt_mul hj]
theorem eps_smul_mapJ (A : Matrix (Fin n) (Fin n) (R' ⊗[F] E)) : eps (E := E) j • A.map (Jt j) = A.map (Jt j) := by
  ext i k
  rw [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, eps_mul_Jt hj]
theorem c_smul_mapJ (A : Matrix (Fin n) (Fin n) (R' ⊗[F] E)) : (1 - eps (E := E) j) • A.map (Jt j) = 0 := by
  rw [sub_smul, one_smul, eps_smul_mapJ hj, sub_self]
theorem JR_mapJ (J : Matrix (Fin n) (Fin n) E) : (JR (F := F) R' J).map (Jt j) = eps (E := E) j • JR (F := F) R J := by
  ext i k
  rw [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
  exact Jt_inclR (J i k)
theorem mapJ_mul_JR (J : Matrix (Fin n) (Fin n) E) (A : Matrix (Fin n) (Fin n) (R' ⊗[F] E)) :
    A.map (Jt j) * JR (F := F) R J = (A * JR (F := F) R' J).map (Jt j) := by
  rw [mapJ_mul hj, JR_mapJ hj, Matrix.mul_smul, ← Matrix.smul_mul, eps_smul_mapJ hj]
theorem JR_mul_mapJ (J : Matrix (Fin n) (Fin n) E) (A : Matrix (Fin n) (Fin n) (R' ⊗[F] E)) :
    JR (F := F) R J * A.map (Jt j) = (JR (F := F) R' J * A).map (Jt j) := by
  rw [mapJ_mul hj, JR_mapJ hj, Matrix.smul_mul, ← Matrix.mul_smul, eps_smul_mapJ hj]
theorem c_mul_c : (1 - eps (E := E) j) * (1 - eps (E := E) j) = 1 - eps (E := E) j := by
  linear_combination eps_mul_eps (E := E) hj
theorem secM_mul (M N : Matrix (Fin n) (Fin n) (R' ⊗[F] E)) :
    secM j (M * N) = secM j M * secM j N := by
  simp only [secM, mapJ_mul hj, add_mul, mul_add, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul,
    c_smul_mapJ hj, smul_smul, c_mul_c hj, add_zero, zero_add]
theorem secM_one : secM j (1 : Matrix (Fin n) (Fin n) (R' ⊗[F] E)) = 1 := by
  have h1 : (1 : Matrix (Fin n) (Fin n) (R' ⊗[F] E)).map (Jt j) = eps (E := E) j • 1 := by
    ext i k
    rw [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.one_apply]
    split_ifs <;> simp [eps]
  rw [secM, h1, ← add_smul, add_sub_cancel, one_smul]
theorem cT_secM (σ : E →ₐ[F] E) (M : Matrix (Fin n) (Fin n) (R' ⊗[F] E)) :
    Formalism.UG.cT (sigR R σ) (secM j M) = secM j (Formalism.UG.cT (sigR R' σ) M) := by
  have hc : sigR R σ (1 - eps (E := E) j) = 1 - eps (E := E) j := by
    rw [map_sub, map_one, eps, sigR_Jt, map_one]
  ext i k
  simp only [Formalism.UG.cT, secM, Matrix.transpose_apply, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul, map_add, map_mul, hc, sigR_Jt]
  rcases eq_or_ne i k with rfl | h
  · simp
  · simp [Matrix.one_apply_ne h, Matrix.one_apply_ne (Ne.symm h)]
theorem secM_unitary (σ : E →ₐ[F] E) (J : Matrix (Fin n) (Fin n) E) (M : Matrix (Fin n) (Fin n) (R' ⊗[F] E))
    (hM : Formalism.UG.cT (sigR R' σ) M * JR (F := F) R' J * M = JR (F := F) R' J) :
    Formalism.UG.cT (sigR R σ) (secM j M) * JR (F := F) R J * secM j M = JR (F := F) R J := by
  rw [cT_secM hj]
  simp only [secM]
  rw [add_mul, Matrix.smul_mul, Matrix.one_mul, mapJ_mul_JR hj, add_mul, mul_add, mul_add, ← mapJ_mul hj, hM,
    JR_mapJ hj, Matrix.mul_smul, Matrix.mul_one, c_smul_mapJ hj, Matrix.smul_mul, JR_mul_mapJ hj, c_smul_mapJ hj,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul, c_mul_c hj, add_zero, zero_add,
    ← add_smul, add_sub_cancel, one_smul]
end Mat
section Grp
variable {n : ℕ} (σ : E →ₐ[F] E) (J : Matrix (Fin n) (Fin n) E)
variable (hj : ∀ x y, j (x * y) = j x * j y)
def secGL (g : GL (Fin n) (R' ⊗[F] E)) : GL (Fin n) (R ⊗[F] E) where
  val := secM j g
  inv := secM j (g⁻¹ : GL (Fin n) (R' ⊗[F] E))
  val_inv := by rw [← secM_mul hj, Units.mul_inv, secM_one hj]
  inv_val := by rw [← secM_mul hj, Units.inv_mul, secM_one hj]
def secHA (h : HA R' σ J) : HA R σ J :=
  (⟨secGL hj (HA.mat R' σ J h), secM_unitary hj σ J _ (show ↥(HR R' σ J) from h).2⟩ : HR R σ J)
end Grp
end EvalVW
end MassDataLevelSSteps
namespace MassDataLevelSSteps
namespace EvalVSpec
open scoped TensorProduct
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Measures
open Formalism.MainNotions.S (AutInst)
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E]
open Classical in

def singleL (v : HeightOneSpectrum (𝓞 F)) : Fv F v →ₗ[F] Af F where
  toFun := singleV F v
  map_add' x y := by
    unfold singleV
    exact RestrictedProduct.single_add _ v x y
  map_smul' c x := by
    simp only [RingHom.id_apply, Algebra.smul_def]
    unfold singleV
    exact RestrictedProduct.mul_single _ v x (algebraMap F (Af F) c)
open Classical in
theorem singleV_self (v : HeightOneSpectrum (𝓞 F)) (x : Fv F v) : (singleV F v x) v = x := by
  unfold singleV
  exact RestrictedProduct.single_eq_same _ v x
open Classical in
theorem singleL_mul (v : HeightOneSpectrum (𝓞 F)) (x y : Fv F v) :
    singleL v (x * y) = singleL v x * singleL v y := by
  have h := RestrictedProduct.single_mul (fun w : HeightOneSpectrum (𝓞 F) => w.adicCompletionIntegers F) v x
    (singleV F v y)
  have e : x * y = x * (singleV F v y) v := by rw [singleV_self]
  exact (congrArg (singleV F v) e).trans h
def uHom (v : HeightOneSpectrum (𝓞 F)) : Fv F v →* Af F where
  toFun a := singleL v a + (1 - singleL v 1)
  map_one' := add_sub_cancel _ _
  map_mul' a b := by
    have hab := singleL_mul v a b
    have h1 : singleL v a * singleL v 1 = singleL v a := by rw [← singleL_mul, mul_one]
    have h2 : singleL v b * singleL v 1 = singleL v b := by rw [← singleL_mul, mul_one]
    have h3 : singleL v (1 : Fv F v) * singleL v 1 = singleL v 1 := by rw [← singleL_mul, mul_one]
    linear_combination hab + h1 + h2 - h3
end EvalVSpec
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Measures NumberField IsDedekindDomain
open Formalism.MainNotions.S (AutInst)
open scoped TensorProduct
end MassDataLevelSSteps


