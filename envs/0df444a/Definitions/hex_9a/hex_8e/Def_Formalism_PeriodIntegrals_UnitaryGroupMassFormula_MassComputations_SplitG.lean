-- Prove2me | Definitions.hex_9a.hex_8e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_SplitG
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_SplitG
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T10:10:08.343593+00:00
-- url     : https://prove2.me/theorems/9a8ecf53-657c-475d-8032-581eb0a3cffe
-- title:
--   Split G
-- statement:
--   Definitions and structural lemmas for Split G, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/MassComputations/SplitG.lean

import Definitions.hex_dc.hex_5c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_ProdFirstProjectionSmul
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_68.hex_75.Thm_MassDataMassesW_SplitW_QQ_apply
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
namespace MassDataMassesW.SplitW
open scoped TensorProduct
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Measures
variable {F E : Type} [Field F] [Field E] [Algebra F E]
variable (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E)
variable (R1 R2 : Type) [CommRing R1] [Algebra F R1] [CommRing R2] [Algebra F R2]
def mix (M1 : Matrix (Fin n) (Fin n) (R1 ⊗[F] E)) (M2 : Matrix (Fin n) (Fin n) (R2 ⊗[F] E)) :
    Matrix (Fin n) (Fin n) ((R1 × R2) ⊗[F] E) :=
  Matrix.of fun i j => (QQ R1 R2).symm (M1 i j, M2 i j)
theorem mix_mul (M1 N1 : Matrix (Fin n) (Fin n) (R1 ⊗[F] E)) (M2 N2 : Matrix (Fin n) (Fin n) (R2 ⊗[F] E)) :
    mix R1 R2 M1 M2 * mix R1 R2 N1 N2 = mix R1 R2 (M1 * N1) (M2 * N2) := by
  ext i j
  simp only [mix, Matrix.mul_apply, Matrix.of_apply, ← map_mul, Prod.mk_mul_mk, ← map_sum]
  congr 1
  ext
  · simp only [Prod.fst_sum]
  · simp only [Prod.snd_sum]
theorem mix_one : mix (n := n) (F := F) (E := E) R1 R2 1 1 = 1 := by
  ext i j
  simp only [mix, Matrix.of_apply, Matrix.one_apply]
  split_ifs
  · exact map_one _
  · exact map_zero _
theorem mixMatrix_map_first (M1 : Matrix (Fin n) (Fin n) (R1 ⊗[F] E)) (M2 : Matrix (Fin n) (Fin n) (R2 ⊗[F] E)) :
    (mix R1 R2 M1 M2).map (q1 R1 R2) = M1 := by
  ext i j
  simp only [Matrix.map_apply, mix, Matrix.of_apply]
  exact congrArg Prod.fst ((QQ R1 R2).apply_symm_apply (M1 i j, M2 i j))
theorem mixMatrix_map_second (M1 : Matrix (Fin n) (Fin n) (R1 ⊗[F] E)) (M2 : Matrix (Fin n) (Fin n) (R2 ⊗[F] E)) :
    (mix R1 R2 M1 M2).map (q2 R1 R2) = M2 := by
  ext i j
  simp only [Matrix.map_apply, mix, Matrix.of_apply]
  exact congrArg Prod.snd ((QQ R1 R2).apply_symm_apply (M1 i j, M2 i j))
def mixGL (g1 : GL (Fin n) (R1 ⊗[F] E)) (g2 : GL (Fin n) (R2 ⊗[F] E)) : GL (Fin n) ((R1 × R2) ⊗[F] E) where
  val := mix R1 R2 (g1 : Matrix (Fin n) (Fin n) (R1 ⊗[F] E)) g2
  inv := mix R1 R2 ((g1⁻¹ : GL (Fin n) (R1 ⊗[F] E)) : Matrix (Fin n) (Fin n) (R1 ⊗[F] E)) (g2⁻¹ : GL (Fin n) (R2 ⊗[F] E))
  val_inv := by rw [mix_mul, Units.mul_inv, Units.mul_inv, mix_one]
  inv_val := by rw [mix_mul, Units.inv_mul, Units.inv_mul, mix_one]
theorem formMatrix_map_first : (JR (R1 × R2) J).map (q1 (F := F) R1 R2) = JR R1 J := by
  ext i j
  simp [JR, inclR, q1, tensMap, Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.map_tmul]
theorem formMatrix_map_second : (JR (R1 × R2) J).map (q2 (F := F) R1 R2) = JR R2 J := by
  ext i j
  simp [JR, inclR, q2, tensMap, Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.map_tmul]
theorem unitary_map {R R' : Type} [CommRing R] [Algebra F R] [CommRing R'] [Algebra F R'] (φ : R →ₐ[F] R')
    (X : Matrix (Fin n) (Fin n) (R ⊗[F] E)) :
    (Formalism.UG.cT (sigR R σ) X * JR R J * X).map (tensMap (E := E) φ) =
      Formalism.UG.cT (sigR R' σ) (X.map (tensMap φ)) * (JR R J).map (tensMap φ) * X.map (tensMap φ) := by
  have hc : ∀ x : R ⊗[F] E, tensMap (E := E) φ (sigR R σ x) = sigR R' σ (tensMap (E := E) φ x) := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul r e => simp [tensMap, sigR, Algebra.TensorProduct.map_tmul]
    | add x y hx hy => simp only [map_add, hx, hy]
  rw [Matrix.map_mul, Matrix.map_mul]
  congr 2
  ext i j
  simp only [Formalism.UG.cT, Matrix.map_apply, Matrix.transpose_apply, hc]
theorem mixGL_mem (g1 : GL (Fin n) (R1 ⊗[F] E)) (g2 : GL (Fin n) (R2 ⊗[F] E)) (h1 : g1 ∈ HR R1 σ J)
    (h2 : g2 ∈ HR R2 σ J) : mixGL R1 R2 g1 g2 ∈ HR (R1 × R2) σ J := by
  show Formalism.UG.cT (sigR (R1 × R2) σ) (mix R1 R2 (g1 : Matrix (Fin n) (Fin n) (R1 ⊗[F] E)) g2) *
      JR (R1 × R2) J * mix R1 R2 (g1 : Matrix (Fin n) (Fin n) (R1 ⊗[F] E)) g2 = JR (R1 × R2) J
  have e1 := unitary_map σ J (AlgHom.fst F R1 R2) (mix R1 R2 (g1 : Matrix (Fin n) (Fin n) (R1 ⊗[F] E)) g2)
  have e2 := unitary_map σ J (AlgHom.snd F R1 R2) (mix R1 R2 (g1 : Matrix (Fin n) (Fin n) (R1 ⊗[F] E)) g2)
  rw [mixMatrix_map_first, formMatrix_map_first] at e1
  rw [mixMatrix_map_second, formMatrix_map_second] at e2
  have h1' : Formalism.UG.cT (sigR R1 σ) (g1 : Matrix (Fin n) (Fin n) (R1 ⊗[F] E)) * JR R1 J *
      (g1 : Matrix (Fin n) (Fin n) (R1 ⊗[F] E)) = JR R1 J := h1
  have h2' : Formalism.UG.cT (sigR R2 σ) (g2 : Matrix (Fin n) (Fin n) (R2 ⊗[F] E)) * JR R2 J *
      (g2 : Matrix (Fin n) (Fin n) (R2 ⊗[F] E)) = JR R2 J := h2
  rw [h1', ← formMatrix_map_first J R1 R2] at e1
  rw [h2', ← formMatrix_map_second J R1 R2] at e2
  ext i j
  apply (QQ R1 R2).injective
  rw [QQ_apply, QQ_apply]
  exact Prod.ext (congrFun (congrFun e1 i) j) (congrFun (congrFun e2 i) j)
def unsplit (p : HA R1 σ J × HA R2 σ J) : HA (R1 × R2) σ J :=
  (⟨mixGL R1 R2 (HA.mat R1 σ J p.1) (HA.mat R2 σ J p.2),
    mixGL_mem σ J R1 R2 _ _ (show ↥(HR R1 σ J) from p.1).2 (show ↥(HR R2 σ J) from p.2).2⟩ : HR (R1 × R2) σ J)
end MassDataMassesW.SplitW
namespace MassDataMassesW
open NumberField
end MassDataMassesW


