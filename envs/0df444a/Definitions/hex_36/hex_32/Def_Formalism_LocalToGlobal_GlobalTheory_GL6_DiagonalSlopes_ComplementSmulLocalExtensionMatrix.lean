-- Prove2me | Definitions.hex_36.hex_32.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_ComplementSmulLocalExtensionMatrix
-- name    : Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_ComplementSmulLocalExtensionMatrix
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T18:30:58.954272+00:00
-- url     : https://prove2.me/theorems/3632e812-ff4a-53a8-bf4e-ab1d5de1e7a8
-- title:
--   Complement Smul Local Extension Matrix
-- statement:
--   Definitions and structural lemmas for Complement Smul Local Extension Matrix, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/DiagonalSlopes/ComplementSmulLocalExtensionMatrix.lean

import Definitions.hex_ad.hex_13.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_AdelicFunctionRightTranslateDiamond
import Definitions.hex_f5.hex_f9.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_CharacterFiniteLevelZeroOfForms
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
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
namespace Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0
open NumberField IsDedekindDomain Formalism.UG Classical Matrix Formalism.BasicNotions Formalism.L2.Forms
open scoped TensorProduct
section Ext
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
def localAdeleSingle (v : HeightOneSpectrum (𝓞 F)) : v.adicCompletion F →ₗ[F] FiniteAdeleRing (𝓞 F) F where
  toFun x := (RestrictedProduct.single (fun w : HeightOneSpectrum (𝓞 F) => w.adicCompletionIntegers F) v x :
    FiniteAdeleRing (𝓞 F) F)
  map_add' x y := by
    apply RestrictedProduct.ext
    intro w
    change Pi.single v (x + y) w = Pi.single v x w + Pi.single v y w
    rw [Pi.single_add]; rfl
  map_smul' c x := by
    apply RestrictedProduct.ext
    intro w
    change Pi.single v (c • x) w = (algebraMap F (w.adicCompletion F) c) * Pi.single v x w
    by_cases h : w = v
    · subst h; simp [Algebra.smul_def]
    · simp [Pi.single_eq_of_ne h]
theorem local_adele_single_mul (v : HeightOneSpectrum (𝓞 F)) (x y : v.adicCompletion F) :
    localAdeleSingle v (x * y) = localAdeleSingle v x * localAdeleSingle v y := by
  apply RestrictedProduct.ext
  intro w
  change Pi.single v (x * y) w = Pi.single v x w * Pi.single v y w
  by_cases h : w = v
  · subst h; simp
  · simp [Pi.single_eq_of_ne h]
def localExtensionTensor (v : HeightOneSpectrum (𝓞 F)) : E ⊗[F] v.adicCompletion F →ₗ[F] E ⊗[F] FiniteAdeleRing (𝓞 F) F :=
  TensorProduct.map LinearMap.id (localAdeleSingle v)
theorem local_extension_tensor_tmul (v : HeightOneSpectrum (𝓞 F)) (x : E) (y : v.adicCompletion F) :
    localExtensionTensor v (x ⊗ₜ y) = x ⊗ₜ localAdeleSingle v y := rfl
theorem local_extension_tensor_mul (v : HeightOneSpectrum (𝓞 F)) (t t' : E ⊗[F] v.adicCompletion F) :
    localExtensionTensor v (t * t') = localExtensionTensor v t * localExtensionTensor v t' := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    induction t' using TensorProduct.induction_on with
    | zero => simp
    | tmul x' y' =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, local_extension_tensor_tmul, local_extension_tensor_tmul, local_extension_tensor_tmul, Algebra.TensorProduct.tmul_mul_tmul,
        local_adele_single_mul]
    | add a b ha hb => rw [mul_add, map_add, map_add, ha, hb, mul_add]
  | add a b ha hb => rw [add_mul, map_add, map_add, ha, hb, add_mul]
section Mat
variable {n : ℕ} (v : HeightOneSpectrum (𝓞 F))
def localIdempotent : E ⊗[F] FiniteAdeleRing (𝓞 F) F := localExtensionTensor v 1
def localExtensionMatrix (M : Matrix (Fin n) (Fin n) (E ⊗[F] v.adicCompletion F)) : Matrix (Fin n) (Fin n) (E ⊗[F] FiniteAdeleRing (𝓞 F) F) :=
  M.map (localExtensionTensor v)
def localDiagMatrix (M : Matrix (Fin n) (Fin n) (E ⊗[F] v.adicCompletion F)) : Matrix (Fin n) (Fin n) (E ⊗[F] FiniteAdeleRing (𝓞 F) F) :=
  (1 - localIdempotent (E := E) v) • (1 : Matrix (Fin n) (Fin n) (E ⊗[F] FiniteAdeleRing (𝓞 F) F)) + localExtensionMatrix v M
theorem local_idempotent_mul_extension (t : E ⊗[F] v.adicCompletion F) : localIdempotent (E := E) v * localExtensionTensor v t = localExtensionTensor v t := by
  rw [localIdempotent, ← local_extension_tensor_mul, one_mul]
theorem complement_idempotent_mul_extension (t : E ⊗[F] v.adicCompletion F) : (1 - localIdempotent (E := E) v) * localExtensionTensor v t = 0 := by
  rw [sub_mul, one_mul, local_idempotent_mul_extension, sub_self]
theorem complement_local_idempotent_idem : (1 - localIdempotent (E := E) v) * (1 - localIdempotent (E := E) v) = 1 - localIdempotent (E := E) v := by
  have h : localIdempotent (E := E) v * localIdempotent (E := E) v = localIdempotent (E := E) v := local_idempotent_mul_extension v 1
  rw [sub_mul, one_mul, mul_sub, mul_one, h, sub_self, sub_zero]
theorem local_extension_matrix_mul (M N : Matrix (Fin n) (Fin n) (E ⊗[F] v.adicCompletion F)) : localExtensionMatrix v M * localExtensionMatrix v N = localExtensionMatrix v (M * N) := by
  ext i j
  simp only [localExtensionMatrix, Matrix.mul_apply, Matrix.map_apply, map_sum, local_extension_tensor_mul]
theorem complement_smul_local_extension_matrix (M : Matrix (Fin n) (Fin n) (E ⊗[F] v.adicCompletion F)) : (1 - localIdempotent (E := E) v) • localExtensionMatrix v M = 0 := by
  ext i j
  simp only [localExtensionMatrix, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, complement_idempotent_mul_extension, Matrix.zero_apply]
theorem local_extension_matrix_one : localExtensionMatrix (E := E) v (1 : Matrix (Fin n) (Fin n) (E ⊗[F] v.adicCompletion F)) = localIdempotent (E := E) v • 1 := by
  ext i j
  by_cases h : i = j
  · subst h; simp [localExtensionMatrix, localIdempotent]
  · simp [localExtensionMatrix, Matrix.one_apply_ne h]
theorem local_diag_matrix_mul (M N : Matrix (Fin n) (Fin n) (E ⊗[F] v.adicCompletion F)) : localDiagMatrix v M * localDiagMatrix v N = localDiagMatrix v (M * N) := by
  simp only [localDiagMatrix, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul,
    local_extension_matrix_mul, complement_smul_local_extension_matrix, complement_local_idempotent_idem, add_zero, zero_add]
theorem local_diag_matrix_one : localDiagMatrix (E := E) v (1 : Matrix (Fin n) (Fin n) (E ⊗[F] v.adicCompletion F)) = 1 := by
  rw [localDiagMatrix, local_extension_matrix_one, ← add_smul, sub_add_cancel, one_smul]
def localExtensionGL (M : GL (Fin n) (E ⊗[F] v.adicCompletion F)) : GL (Fin n) (E ⊗[F] FiniteAdeleRing (𝓞 F) F) :=
  ⟨localDiagMatrix v M, localDiagMatrix v ↑M⁻¹, by rw [local_diag_matrix_mul, Units.mul_inv, local_diag_matrix_one], by rw [local_diag_matrix_mul, Units.inv_mul, local_diag_matrix_one]⟩
end Mat
section Unit
variable {n : ℕ} (v : HeightOneSpectrum (𝓞 F)) (σ : E →ₐ[F] E)
end Unit
section Assemble
variable {n : ℕ} {σ : E →ₐ[F] E} {J : Matrix (Fin n) (Fin n) E} {T f : ℕ} {bad : Set (HeightOneSpectrum (𝓞 F))}
def IsLocalDiamond (S : Formalism.L2.Forms.StepLevel F E σ J T f bad) (v : HeightOneSpectrum (𝓞 F))
    (hv : (T : 𝓞 F) ∈ v.asIdeal) (k : ℤ) : Prop :=
  ∃ M : GL (Fin n) (E ⊗[F] v.adicCompletion F), M ∈ levelVL σ J v S.Lb ∧
    ∃ hg : M ∈ stabGL (latS (F := F) (v.adicCompletion F) (intV E v)
      (Submodule.span (𝓞 E) (dualSet (σ : E →+* E) J S.Lb))),
      ∀ x, k • S.fT v hv ⟨(M : Matrix (Fin n) (Fin n) _) *ᵥ x.1, (hg x.1).1 x.2⟩ = S.fT v hv x
end Assemble
end Ext
section Tied
open Formalism.BasicNotions Formalism.L2.Forms
variable {D : D7} {u : D.what₂.Word}
def LocalDiamondElementsExist (Tf : Forms0 D u) : Prop :=
  ∀ i (hi : i ≤ D.R.m) (h0 : i = 0) (v : (D.mem u).A.vT) (a : ((D.mem u).A.Fv v)ˣ), ∃ k : ℤ, (k : (D.mem u).A.Fv v) = a ∧
    IsLocalDiamond (Tf.cls i hi h0).lev (Tf.atT.eV v).1 (Tf.atT.eV v).2 k
end Tied
end Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0


