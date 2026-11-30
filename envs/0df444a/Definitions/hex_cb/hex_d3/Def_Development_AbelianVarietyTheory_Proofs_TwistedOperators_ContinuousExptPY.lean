-- Prove2me | Definitions.hex_cb.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContinuousExptPY
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContinuousExptPY
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T07:44:52.963068+00:00
-- url     : https://prove2.me/theorems/cbd3107f-bd4e-4fba-a7e2-d3beacbd4f6e
-- title:
--   Continuous Expt PY
-- statement:
--   Definitions and structural lemmas for Continuous Expt PY, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ContinuousExptPY.lean

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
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
noncomputable section
namespace GlobalTheory.PolarU
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible Matrix
variable {p q : ℕ}
def vecM (V : Mat p q) : Ix p q × Ix p q → ℂ := fun ab => V ab.1 ab.2
def sAd (Y V : Mat p q) : Mat p q := Matrix.of fun a b => (sinhcAd Y *ᵥ vecM V) (a, b)
def pY (B : Fin p → Fin q → ℂ) : Mat p q := pOf (Matrix.of B)
theorem pY_add (B C : Fin p → Fin q → ℂ) : pY (B + C) = pY B + pY C := by
  ext (i | i) (j | j) <;> simp [pY, pOf]
theorem pY_smul (t : ℝ) (B : Fin p → Fin q → ℂ) : pY (t • B) = t • pY B := by
  ext (i | i) (j | j) <;> simp [pY, pOf, Complex.real_smul, mul_comm]
theorem sAd_add (Y V W : Mat p q) : sAd Y (V + W) = sAd Y V + sAd Y W := by
  have h : vecM (V + W) = vecM V + vecM W := rfl
  ext a b
  simp [sAd, h, Matrix.mulVec_add]
theorem sAd_smul_real (Y V : Mat p q) (t : ℝ) : sAd Y (t • V) = t • sAd Y V := by
  have h : vecM (t • V) = (t : ℂ) • vecM V := by
    funext ab
    simp [vecM, Complex.real_smul]
  ext a b
  simp [sAd, h, Matrix.mulVec_smul, Complex.real_smul]
def sP (Y : Mat p q) : (Fin p → Fin q → ℂ) →ₗ[ℝ] (Fin p → Fin q → ℂ) where
  toFun B := fun i j => sAd Y (pY B) (Sum.inl i) (Sum.inr j)
  map_add' B C := by funext i j; simp [pY_add, sAd_add]
  map_smul' t B := by funext i j; simp [pY_smul, sAd_smul_real]
def posIx : Ix p q → ℕ := Sum.elim (fun i => i.val) (fun j => j.val)
def cutH (p q : ℕ) (h : ℕ → ℝ) (n : ℕ) : ℝ := if n < min p q then h n else 0
def rootP (h : ℕ → ℝ) (ab : Ix p q × Ix p q) : ℝ :=
  if ab.1.isLeft then cutH p q h (posIx ab.1) - cutH p q h (posIx ab.2)
  else cutH p q h (posIx ab.1) + cutH p q h (posIx ab.2)
def eigP (ab cd : Ix p q × Ix p q) : ℂ :=
  if cd = ab then 1
  else if ¬ sameBlock cd.1 cd.2 ∧ posIx cd.1 = posIx ab.1 ∧ posIx cd.2 = posIx ab.2 then
    (if ab.1.isLeft then 1 else -1)
  else 0
def matG (T : GrpData p q) (x : T.G) : Mat p q := ((T.cov x : GL (Ix p q) ℂ) : Mat p q)
theorem matG_mul (T : GrpData p q) (x y : T.G) : matG T (x * y) = matG T x * matG T y := by
  simp only [matG, map_mul, Units.val_mul]
theorem matG_J (T : GrpData p q) (x : T.G) : (matG T x)ᴴ * Jm p q * matG T x = Jm p q := by
  have h : Formalism.UG.cT (starRingEnd ℂ) (matG T x) * Formalism.UG.Jpq p q * matG T x = Formalism.UG.Jpq p q :=
    T.cov_mem x
  have hc : Formalism.UG.cT (starRingEnd ℂ) (matG T x) = (matG T x)ᴴ := by
    ext i j
    simp [Formalism.UG.cT]
  rw [hc] at h
  exact h
theorem matG_one (T : GrpData p q) : matG T 1 = 1 := by
  simp [matG]
theorem matG_inv (T : GrpData p q) (x : T.G) :
    matG T x⁻¹ = (((T.cov x)⁻¹ : GL (Ix p q) ℂ) : Mat p q) := by
  simp only [matG, map_inv]
theorem exists_blocks (T : GrpData p q) {k : T.G} (hk : k ∈ T.Kset) :
    ∃ U ∈ Matrix.unitaryGroup (Fin p) ℂ, ∃ V ∈ Matrix.unitaryGroup (Fin q) ℂ,
      matG T k = Matrix.fromBlocks U 0 0 V := by
  have hK : IsKC (matG T k) := hk
  have h12 : (matG T k).toBlocks₁₂ = 0 := by
    ext i j
    exact hK (Sum.inl i) (Sum.inr j) (by simp [sameBlock])
  have h21 : (matG T k).toBlocks₂₁ = 0 := by
    ext i j
    exact hK (Sum.inr i) (Sum.inl j) (by simp [sameBlock])
  have hMe : matG T k = Matrix.fromBlocks (matG T k).toBlocks₁₁ 0 0 (matG T k).toBlocks₂₂ := by
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks (matG T k)]
    rw [h12, h21]
  have hJ := matG_J T k
  rw [hMe] at hJ
  generalize (matG T k).toBlocks₁₁ = A at hJ hMe
  generalize (matG T k).toBlocks₂₂ = D at hJ hMe
  simp only [Jm, Formalism.UG.Jpq, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply] at hJ
  simp [Matrix.fromBlocks_inj] at hJ
  obtain ⟨hA, hD⟩ := hJ
  refine ⟨A, ?_, D, ?_, hMe⟩
  · rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
    exact hA
  · rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
    exact hD
theorem matG_star_mul (T : GrpData p q) {k : T.G} (hk : k ∈ T.Kset) :
    (matG T k)ᴴ * matG T k = 1 := by
  obtain ⟨U, hU, V, hV, h⟩ := exists_blocks T hk
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose] at hU hV
  rw [h, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply]
  simp [hU, hV]
theorem matG_inv_of_mem (T : GrpData p q) {k : T.G} (hk : k ∈ T.Kset) :
    matG T k⁻¹ = (matG T k)ᴴ := by
  rw [matG_inv]
  exact Units.inv_eq_of_mul_eq_one_left (matG_star_mul T hk)
def Ksub (T : GrpData p q) : Subgroup T.G where
  carrier := T.Kset
  one_mem' := by
    show IsKC (matG T 1)
    rw [matG_one]; intro a b h
    have : a ≠ b := by rintro rfl; cases a <;> simp [sameBlock] at h
    simp [Matrix.one_apply, this]
  mul_mem' := by
    intro x y hx hy
    obtain ⟨U, -, V, -, h⟩ := exists_blocks T hx
    obtain ⟨U', -, V', -, h'⟩ := exists_blocks T hy
    show IsKC (matG T (x * y))
    rw [matG_mul, h, h', Matrix.fromBlocks_multiply]
    intro a b hab
    cases a <;> cases b <;> simp_all [sameBlock]
  inv_mem' := by
    intro x hx
    show IsKC (matG T x⁻¹)
    rw [matG_inv_of_mem T hx]
    have hx' : IsKC (matG T x) := hx
    intro a b hab
    have : ¬ sameBlock b a := by cases a <;> cases b <;> simp_all [sameBlock]
    simp [hx' b a this]
end GlobalTheory.PolarU


