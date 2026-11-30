-- Prove2me | Definitions.hex_bb.hex_72.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PderivEqZeroOfColOp
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_PderivEqZeroOfColOp
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T08:52:56.702419+00:00
-- url     : https://prove2.me/theorems/bb7207fa-79cb-4d07-a02d-ef18de941caa
-- title:
--   Pderiv Eq Zero Of Col Op
-- statement:
--   Definitions and structural lemmas for Pderiv Eq Zero Of Col Op, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/PderivEqZeroOfColOp.lean

import Mathlib
import Definitions.hex_60.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LineKroneckerRightMatrixConjTranspose
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_6c.hex_f3.Thm_GlobalTheory_Capelli_polar_apply
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act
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
attribute [local simp] GlobalTheory.Capelli.polar_apply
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
open MvPolynomial GlobalTheory.Capelli Formalism.BasicNotions.TH GlobalTheory.FockAlg
namespace GlobalTheory.JointHarm
section Pair
variable {σ : Type} {k l n : ℕ}
def harmSub (z : Fin k × Fin n → σ) (y : Fin l × Fin n → σ) : Submodule ℂ (MvPolynomial σ ℂ) where
  carrier := {P | ∀ i j, ∑ t, pderiv (z (i, t)) (pderiv (y (j, t)) P) = 0}
  add_mem' := fun ha hb i j => by simp only [map_add, Finset.sum_add_distrib, ha i j, hb i j, add_zero]
  zero_mem' := fun i j => by simp
  smul_mem' := fun c _ ha i j => by
    simp only [Derivation.map_smul, ← Finset.smul_sum, ha i j, smul_zero]
def Sep (z : Fin k × Fin n → σ) (y : Fin l × Fin n → σ) (A B : Fin n → ℕ)
    (P : MvPolynomial σ ℂ) : Prop :=
  (∀ t, colOp ℂ z t t P = (A t : ℂ) • P) ∧ (∀ t, colOp ℂ y t t P = (B t : ℂ) • P) ∧
    (∀ i j, i < j → colOp ℂ z i j P = 0) ∧ ∀ i j, i < j → colOp ℂ y j i P = 0
end Pair
section Side
variable {σ : Type} {p q r s : ℕ}
def zA (e : Ln p q r s → σ) : Fin r × Fin p → σ := fun w => e (.inl w.2, .inl w.1)
def zB (e : Ln p q r s → σ) : Fin s × Fin p → σ := fun w => e (.inl w.2, .inr w.1)
def zC (e : Ln p q r s → σ) : Fin s × Fin q → σ := fun w => e (.inr w.2, .inr w.1)
def zD (e : Ln p q r s → σ) : Fin r × Fin q → σ := fun w => e (.inr w.2, .inl w.1)
variable {e : Ln p q r s → σ} (he : Function.Injective e)
include he
omit he
def IsSide (e : Ln p q r s → σ) (act : Mat p q →ₗ[ℂ] Module.End ℂ (MvPolynomial σ ℂ)) : Prop :=
  (∀ a b P, act (Eab (.inl a) (.inl b)) P =
    mixedOp ℂ (zA e) (zB e) a b P + (if a = b then (cPair r s : ℂ) else 0) • P) ∧
  (∀ a b P, act (Eab (.inr a) (.inr b)) P =
    mixedOp ℂ (zC e) (zD e) a b P - (if a = b then (cPair r s : ℂ) else 0) • P)
variable {act : Mat p q →ₗ[ℂ] Module.End ℂ (MvPolynomial σ ℂ)}
end Side
end GlobalTheory.JointHarm


