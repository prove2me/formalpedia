-- Prove2me | Definitions.hex_bb.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsScalarStableLatticeAutomorphismFundamental
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsScalarStableLatticeAutomorphismFundamental
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T07:05:00.708951+00:00
-- url     : https://prove2.me/theorems/bb9aea3f-10c2-4607-b87e-075387f10963
-- title:
--   Exists Scalar Stable Lattice Automorphism Fundamental
-- statement:
--   Definitions and structural lemmas for Exists Scalar Stable Lattice Automorphism Fundamental, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsScalarStableLatticeAutomorphismFundamental.lean

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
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
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase
noncomputable section
namespace GlobalTheory.LatDom
variable {E : Type} [Field E] [NumberField E] {j : ℕ}
theorem of_mul (x y : MatInf E j) (w : InfinitePlace E) :
    Matrix.of ((x * y) w) = Matrix.of (x w) * Matrix.of (y w) := rfl
theorem matInf_ext {x y : MatInf E j} (h : ∀ w, Matrix.of (x w) = Matrix.of (y w)) : x = y :=
  funext fun w => Matrix.of.injective (h w)
def mulLin (γ : MatInf E j) :
    (InfinitePlace E → Fin j → Fin j → ℂ) →ₗ[ℂ] (InfinitePlace E → Fin j → Fin j → ℂ) where
  toFun x := fun w a b => ∑ c, γ w a c * x w c b
  map_add' x y := by
    funext w a b
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' t x := by
    funext w a b
    simp [Finset.mul_sum, mul_left_comm]
def reidx (E : Type) [Field E] (j : ℕ) :
    (InfinitePlace E → Fin j → Fin j → ℂ) ≃ₗ[ℂ] (Fin j × (InfinitePlace E × Fin j) → ℂ) where
  toFun x := fun p => x p.2.1 p.1 p.2.2
  invFun y := fun w a b => y (a, (w, b))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl
def emb (γ : GL (Fin j) E) : MatInf E j := fun w a b => w.embedding ((γ : Matrix (Fin j) (Fin j) E) a b)
theorem of_emb (γ : GL (Fin j) E) (w : InfinitePlace E) :
    Matrix.of (emb γ w) = w.embedding.mapMatrix (γ : Matrix (Fin j) (Fin j) E) := rfl
theorem matInf_mul_assoc (x y z : MatInf E j) : x * y * z = x * (y * z) :=
  matInf_ext fun w => by simp only [of_mul, Matrix.mul_assoc]
theorem emb_mul (γ δ : GL (Fin j) E) : emb (γ * δ) = emb γ * emb δ :=
  matInf_ext fun w => by simp only [of_mul, of_emb, Units.val_mul, map_mul]
theorem emb_one_mul (x : MatInf E j) : emb (1 : GL (Fin j) E) * x = x :=
  matInf_ext fun w => by simp only [of_mul, of_emb, Units.val_one, map_one, Matrix.one_mul]
def autSub (Λ : Submodule (𝓞 E) (Fin j → E)) : Subgroup (GL (Fin j) E) where
  carrier := {γ | ∀ y, (γ : Matrix (Fin j) (Fin j) E) *ᵥ y ∈ Λ ↔ y ∈ Λ}
  one_mem' := by intro y; simp
  mul_mem' := by
    intro γ δ hγ hδ y
    rw [Units.val_mul, ← Matrix.mulVec_mulVec, hγ, hδ]
  inv_mem' := by
    intro γ hγ y
    rw [← hγ, Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec]
def nrm (x : MatInf E j) : ℝ := ‖(show InfinitePlace E → Fin j → Fin j → ℂ from x)‖
def scl (t : ℝ) (x : MatInf E j) : MatInf E j := fun w a b => (t : ℂ) * x w a b
instance standardBorel : StandardBorelSpace (InfinitePlace E → Fin j → Fin j → ℂ) :=
  haveI : StandardBorelSpace (Fin j → ℂ) := StandardBorelSpace.pi_countable
  haveI : StandardBorelSpace (Fin j → Fin j → ℂ) := StandardBorelSpace.pi_countable
  StandardBorelSpace.pi_countable
def dir (x : MatInf E j) : ℝ :=
  embeddingReal (InfinitePlace E → Fin j → Fin j → ℂ) (scl (nrm x)⁻¹ x)
def key (x : MatInf E j) : ℝ ×ₗ ℝ := toLex (nrm x, dir x)
def dom (Λ : Submodule (𝓞 E) (Fin j → E)) : Set (MatInf E j) :=
  {x | 0 < detNorm E j x ∧ ∀ γ : autSub Λ, key x ≤ key (emb (γ : GL (Fin j) E) * x)}
@[reducible] def act (Λ : Submodule (𝓞 E) (Fin j → E)) : MulAction (autSub Λ) (MatInf E j) where
  smul γ x := emb (γ : GL (Fin j) E) * x
  one_smul x := emb_one_mul x
  mul_smul γ δ x := by
    change emb ((γ : GL (Fin j) E) * (δ : GL (Fin j) E)) * x = emb (γ : GL (Fin j) E) * (emb (δ : GL (Fin j) E) * x)
    rw [emb_mul, matInf_mul_assoc]
end GlobalTheory.LatDom


