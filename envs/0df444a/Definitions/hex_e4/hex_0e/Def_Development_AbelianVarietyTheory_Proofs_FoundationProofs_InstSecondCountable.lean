-- Prove2me | Definitions.hex_e4.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InstSecondCountable
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_InstSecondCountable
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T15:04:00.96149+00:00
-- url     : https://prove2.me/theorems/e40ee77c-a653-5fa7-8982-5fd1d6da8907
-- title:
--   Inst Second Countable
-- statement:
--   Definitions and structural lemmas for Inst Second Countable, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/InstSecondCountable.lean

import Mathlib
import Definitions.hex_38.hex_1d.Def_Formalism_LocalToGlobal_BesselHermitianTheta_AllTied
import Definitions.hex_ae.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_BlockOrderedSquareIntegrable
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_cd.hex_f7.Thm_GlobalTheory_RealPar_SqInt_isClosedEmbedding_emb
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Matrix MeasureTheory
open scoped ComplexOrder
noncomputable section
namespace GlobalTheory.HolDS
variable {p q : ℕ}
abbrev PolB (p q : ℕ) : Type := MvPolynomial (Fin p × Fin q) ℂ
def InU (x : Mat p q) : Prop := xᴴ * Jm p q * x = Jm p q
def zOf (x : Mat p q) : Fin p × Fin q → ℂ := fun ij => (x.toBlocks₁₂ * (x.toBlocks₂₂)⁻¹) ij.1 ij.2
def Phi (k : ℕ) (P : PolB p q) (x : Mat p q) : ℂ :=
  (x.toBlocks₂₂.det)⁻¹ ^ k * MvPolynomial.eval (zOf x) P
def col (Z : Fin p × Fin q → ℂ) : Mat p q := Matrix.fromBlocks 1 (Matrix.of fun i j => Z (i, j)) 0 1
def Zm (p q : ℕ) : Matrix (Fin p) (Fin q) (PolB p q) := Matrix.of fun i j => MvPolynomial.X (i, j)
def cM (p q : ℕ) {m n : Type} (A : Matrix m n ℂ) : Matrix m n (PolB p q) := A.map MvPolynomial.C
def vf (Y : Mat p q) : Matrix (Fin p) (Fin q) (PolB p q) :=
  cM p q Y.toBlocks₁₁ * Zm p q + cM p q Y.toBlocks₁₂ - Zm p q * cM p q Y.toBlocks₂₁ * Zm p q - Zm p q * cM p q Y.toBlocks₂₂
def tau (Y : Mat p q) : PolB p q := Matrix.trace (cM p q Y.toBlocks₂₁ * Zm p q + cM p q Y.toBlocks₂₂)
theorem cM_add {m n : Type} (A B : Matrix m n ℂ) : cM p q (A + B) = cM p q A + cM p q B := by
  ext i j : 1; simp [cM]
theorem cM_smul {m n : Type} (c : ℂ) (A : Matrix m n ℂ) : cM p q (c • A) = c • cM p q A := by
  ext i j : 1; simp [cM, MvPolynomial.smul_eq_C_mul]
theorem vf_add (X Y : Mat p q) : vf (X + Y) = vf X + vf Y := by
  have h1 : (X + Y).toBlocks₁₁ = X.toBlocks₁₁ + Y.toBlocks₁₁ := rfl
  have h2 : (X + Y).toBlocks₁₂ = X.toBlocks₁₂ + Y.toBlocks₁₂ := rfl
  have h3 : (X + Y).toBlocks₂₁ = X.toBlocks₂₁ + Y.toBlocks₂₁ := rfl
  have h4 : (X + Y).toBlocks₂₂ = X.toBlocks₂₂ + Y.toBlocks₂₂ := rfl
  simp only [vf, h1, h2, h3, h4, cM_add, Matrix.add_mul, Matrix.mul_add]
  abel
theorem vf_smul (c : ℂ) (X : Mat p q) : vf (c • X) = c • vf X := by
  have h1 : (c • X).toBlocks₁₁ = c • X.toBlocks₁₁ := rfl
  have h2 : (c • X).toBlocks₁₂ = c • X.toBlocks₁₂ := rfl
  have h3 : (c • X).toBlocks₂₁ = c • X.toBlocks₂₁ := rfl
  have h4 : (c • X).toBlocks₂₂ = c • X.toBlocks₂₂ := rfl
  simp only [vf, h1, h2, h3, h4, cM_smul, Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_sub]
theorem tau_add (X Y : Mat p q) : tau (X + Y) = tau X + tau Y := by
  have h3 : (X + Y).toBlocks₂₁ = X.toBlocks₂₁ + Y.toBlocks₂₁ := rfl
  have h4 : (X + Y).toBlocks₂₂ = X.toBlocks₂₂ + Y.toBlocks₂₂ := rfl
  simp only [tau, h3, h4, cM_add, Matrix.add_mul, Matrix.trace_add]
  abel
theorem tau_smul (c : ℂ) (X : Mat p q) : tau (c • X) = c • tau X := by
  have h3 : (c • X).toBlocks₂₁ = c • X.toBlocks₂₁ := rfl
  have h4 : (c • X).toBlocks₂₂ = c • X.toBlocks₂₂ := rfl
  simp only [tau, h3, h4, cM_smul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul, smul_add]
def act (k : ℕ) : Mat p q →ₗ[ℂ] Module.End ℂ (PolB p q) where
  toFun Y := (k : ℂ) • LinearMap.mulLeft ℂ (tau Y) -
    ∑ ij : Fin p × Fin q, LinearMap.mulLeft ℂ (vf Y ij.1 ij.2) ∘ₗ (MvPolynomial.pderiv ij).toLinearMap
  map_add' X Y := by
    refine LinearMap.ext fun P => ?_
    simp [vf_add, tau_add, add_mul, Finset.sum_add_distrib, LinearMap.sum_apply]
    abel
  map_smul' c X := by
    refine LinearMap.ext fun P => ?_
    simp [vf_smul, tau_smul, LinearMap.sum_apply, smul_sub, Finset.smul_sum, smul_comm c (k : ℂ)]
def cm (T : GrpData p q) (g : T.G) : Mat p q := ((T.cov g : GL (Ix p q) ℂ) : Mat p q)
instance t2Space_cuspAdeles (T : GrpData p q) : T2Space T.G := T.emb.t2Space
instance instSecondCountable (T : GrpData p q) : SecondCountableTopology T.G := by
  haveI : SecondCountableTopology (Mat p q) := inferInstanceAs (SecondCountableTopology (Ix p q → Ix p q → ℂ))
  haveI : SecondCountableTopology (Mat p q)ᵐᵒᵖ := MulOpposite.opHomeomorph.symm.secondCountableTopology
  haveI : SecondCountableTopology (GL (Ix p q) ℂ) := Units.isEmbedding_embedProduct.secondCountableTopology
  haveI : SecondCountableTopology ℂˣ := Units.isEmbedding_val₀.secondCountableTopology
  exact T.emb.secondCountableTopology
instance instLocallyCompact (T : GrpData p q) : LocallyCompactSpace T.G := by
  haveI : LocallyCompactSpace (Mat p q) := inferInstanceAs (LocallyCompactSpace (Ix p q → Ix p q → ℂ))
  exact (GlobalTheory.RealPar.SqInt.isClosedEmbedding_emb T).locallyCompactSpace
end GlobalTheory.HolDS
end


