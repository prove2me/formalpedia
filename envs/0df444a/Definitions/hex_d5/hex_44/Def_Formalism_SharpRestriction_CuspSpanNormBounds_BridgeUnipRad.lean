-- Prove2me | Definitions.hex_d5.hex_44.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeUnipRad
-- name    : Formalism_SharpRestriction_CuspSpanNormBounds_BridgeUnipRad
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T07:41:26.642483+00:00
-- url     : https://prove2.me/theorems/d5445754-a5ff-41a0-9ebe-d01ebcb46f5c
-- title:
--   Bridge Unip Rad
-- statement:
--   Definitions and structural lemmas for Bridge Unip Rad, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BridgeUnipRad.lean

import Definitions.hex_39.hex_5e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CuspidalRangeOfReproUnipotent
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ac.hex_09.Thm_Formalism_NormUnitaryCountingLemmas_CoefficientBoundLemmas_key
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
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
namespace Formalism.MainNotions.BridgeUnipRad
open MeasureTheory NumberField Matrix
open Formalism.MainNotions.S
section CM
variable (I : AutInst)
end CM
section Form
variable {n : ℕ}
theorem hform_eq (J : Matrix (Fin n) (Fin n) ℂ) (x y : Fin n → ℂ) :
    Formalism.UG.hform (starRingEnd ℂ) J x y = star x ⬝ᵥ (J *ᵥ y) := by
  rw [Formalism.UG.hform.eq_1]
  simp [dotProduct, mulVec, Finset.mul_sum, mul_assoc]
end Form
section Span
variable (I : AutInst)
def WC (v : InfinitePlace I.F) (W : Submodule I.E (Fin I.n → I.E)) : Submodule ℂ (Fin I.n → ℂ) :=
  Submodule.span ℂ ((fun w : Fin I.n → I.E => fun i => I.φ v (w i)) '' (W : Set (Fin I.n → I.E)))
end Span
section Rad
variable {n : ℕ}
def UPerp (J' : Matrix (Fin n) (Fin n) ℂ) (U : Submodule ℂ (Fin n → ℂ)) : Set (Fin n → ℂ) :=
  {y | ∀ x ∈ U, Formalism.UG.hform (starRingEnd ℂ) J' x y = 0}
def URad (J' : Matrix (Fin n) (Fin n) ℂ) (U : Submodule ℂ (Fin n → ℂ)) (g : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  (∀ x ∈ U, (g - 1) *ᵥ x = 0) ∧ (∀ y ∈ UPerp J' U, (g - 1) *ᵥ y ∈ U) ∧ ∀ y, (g - 1) *ᵥ y ∈ UPerp J' U
variable {J' : Matrix (Fin n) (Fin n) ℂ} {U : Submodule ℂ (Fin n → ℂ)}
theorem uperp_add {y y' : Fin n → ℂ} (hy : y ∈ UPerp J' U) (hy' : y' ∈ UPerp J' U) : y + y' ∈ UPerp J' U := by
  simp only [UPerp, Set.mem_setOf_eq] at hy hy' ⊢
  intro x hx
  have h1 := hy x hx
  have h2 := hy' x hx
  rw [hform_eq] at h1 h2 ⊢
  rw [mulVec_add, dotProduct_add, h1, h2, add_zero]
theorem uperp_neg {y : Fin n → ℂ} (hy : y ∈ UPerp J' U) : -y ∈ UPerp J' U := by
  simp only [UPerp, Set.mem_setOf_eq] at hy ⊢
  intro x hx
  have h1 := hy x hx
  rw [hform_eq] at h1 ⊢
  rw [mulVec_neg, dotProduct_neg, h1, neg_zero]
theorem uperp_zero : (0 : Fin n → ℂ) ∈ UPerp J' U := by
  simp only [UPerp, Set.mem_setOf_eq]
  intro x _
  rw [hform_eq, mulVec_zero, dotProduct_zero]
theorem urad_one : URad J' U 1 := by
  unfold URad
  refine ⟨fun x _ => by simp, fun y _ => by simp, fun y => ?_⟩
  simpa using (uperp_zero : (0 : Fin n → ℂ) ∈ UPerp J' U)
theorem urad_mul {A B : Matrix (Fin n) (Fin n) ℂ} (hA : URad J' U A) (hB : URad J' U B) : URad J' U (A * B) := by
  unfold URad at hA hB ⊢
  obtain ⟨a1, a2, a3⟩ := hA
  obtain ⟨b1, b2, b3⟩ := hB
  have key : ∀ v, (A * B - 1) *ᵥ v = (A - 1) *ᵥ v + (A - 1) *ᵥ ((B - 1) *ᵥ v) + (B - 1) *ᵥ v := by
    intro v
    simp only [sub_mulVec, one_mulVec, mulVec_sub, ← mulVec_mulVec]
    abel
  refine ⟨fun x hx => ?_, fun y hy => ?_, fun y => ?_⟩
  · rw [key, a1 x hx, b1 x hx, mulVec_zero, add_zero, add_zero]
  · rw [key, a1 _ (b2 y hy), add_zero]
    exact U.add_mem (a2 y hy) (b2 y hy)
  · rw [key]
    exact uperp_add (uperp_add (a3 y) (a3 _)) (b3 y)
theorem urad_inv {A A' : Matrix (Fin n) (Fin n) ℂ} (hA : URad J' U A) (h1 : A' * A = 1) (h2 : A * A' = 1)
    (hu : ∀ a b, Formalism.UG.hform (starRingEnd ℂ) J' (A *ᵥ a) (A *ᵥ b) = Formalism.UG.hform (starRingEnd ℂ) J' a b) :
    URad J' U A' := by
  unfold URad at hA ⊢
  obtain ⟨a1, a2, a3⟩ := hA
  have key : ∀ v, (A' - 1) *ᵥ v = -(A' *ᵥ ((A - 1) *ᵥ v)) := by
    intro v
    simp only [sub_mulVec, one_mulVec, mulVec_sub, mulVec_mulVec, h1]
    abel
  have fixA : ∀ x ∈ U, A *ᵥ x = x := by
    intro x hx
    have := a1 x hx
    rw [sub_mulVec, one_mulVec, sub_eq_zero] at this
    exact this
  have hA'A : ∀ z, A' *ᵥ (A *ᵥ z) = z := by
    intro z
    rw [mulVec_mulVec, h1, one_mulVec]
  have hAA' : ∀ z, A *ᵥ (A' *ᵥ z) = z := by
    intro z
    rw [mulVec_mulVec, h2, one_mulVec]
  have fixU : ∀ x ∈ U, A' *ᵥ x = x := by
    intro x hx
    conv_lhs => rw [← fixA x hx]
    exact hA'A x
  refine ⟨fun x hx => ?_, fun y hy => ?_, fun y => ?_⟩
  · rw [sub_mulVec, one_mulVec, fixU x hx, sub_self]
  · rw [key, fixU _ (a2 y hy)]
    exact U.neg_mem (a2 y hy)
  · rw [key]
    apply uperp_neg
    have hz := a3 y
    simp only [UPerp, Set.mem_setOf_eq] at hz ⊢
    intro x hx
    rw [← hu x (A' *ᵥ ((A - 1) *ᵥ y)), fixA x hx, hAA']
    exact hz x hx
end Rad
section Sub
variable {n : ℕ} (ε : Fin n → Bool) {P J' : Matrix (Fin n) (Fin n) ℂ}
theorem conj_mat_mul (hP : IsUnit P) (g h : Formalism.REAL.UJ ε) :
    P * uMat (g * h) * P⁻¹ = (P * uMat g * P⁻¹) * (P * uMat h * P⁻¹) := by
  have hd : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP
  have hPP : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P hd
  have hm : uMat (g * h) = uMat g * uMat h := by first | rfl | simp [uMat]
  rw [hm]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc P⁻¹ P, hPP, Matrix.one_mul]
theorem conj_mat_one (hP : IsUnit P) : P * uMat (1 : Formalism.REAL.UJ ε) * P⁻¹ = 1 := by
  have hd : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP
  have h1 : uMat (1 : Formalism.REAL.UJ ε) = 1 := by first | rfl | simp [uMat]
  rw [h1, Matrix.mul_one, Matrix.mul_nonsing_inv P hd]
theorem conj_mat_unitary (hP : IsUnit P) (hJ : Pᴴ * J' * P = Formalism.REAL.Jm ε) (g : Formalism.REAL.UJ ε) (a b : Fin n → ℂ) :
    Formalism.UG.hform (starRingEnd ℂ) J' ((P * uMat g * P⁻¹) *ᵥ a) ((P * uMat g * P⁻¹) *ᵥ b) =
      Formalism.UG.hform (starRingEnd ℂ) J' a b := by
  have hd : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP
  have hPi : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P hd
  have hPiH : (P⁻¹)ᴴ * Pᴴ = 1 := by rw [← Matrix.conjTranspose_mul, hPi, Matrix.conjTranspose_one]
  have hg : (uMat g)ᴴ * Formalism.REAL.Jm ε * uMat g = Formalism.REAL.Jm ε := by
    first
      | exact g.2
      | (have h := g.prop; rw [Formalism.REAL.UJ.eq_1] at h; exact h)
  set Q := P * uMat g * P⁻¹ with hQdef
  have hQ : Qᴴ * J' * Q = J' := by
    rw [hQdef, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
    calc (P⁻¹)ᴴ * ((uMat g)ᴴ * Pᴴ) * J' * (P * uMat g * P⁻¹)
        = (P⁻¹)ᴴ * ((uMat g)ᴴ * (Pᴴ * J' * P) * uMat g) * P⁻¹ := by simp only [Matrix.mul_assoc]
      _ = (P⁻¹)ᴴ * (Pᴴ * J' * P) * P⁻¹ := by rw [hJ, hg]
      _ = ((P⁻¹)ᴴ * Pᴴ) * J' * (P * P⁻¹) := by simp only [Matrix.mul_assoc]
      _ = J' := by rw [hPiH, hPi, Matrix.one_mul, Matrix.mul_one]
  simp only [hform_eq, Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hQ]
def NSub (hP : IsUnit P) (hJ : Pᴴ * J' * P = Formalism.REAL.Jm ε) (U : Submodule ℂ (Fin n → ℂ)) :
    Subgroup (Formalism.REAL.UJ ε) where
  carrier := {g | URad J' U (P * uMat g * P⁻¹)}
  one_mem' := by
    show URad J' U (P * uMat (1 : Formalism.REAL.UJ ε) * P⁻¹)
    rw [conj_mat_one ε hP]
    exact urad_one
  mul_mem' := by
    intro g h hg hh
    show URad J' U (P * uMat (g * h) * P⁻¹)
    rw [conj_mat_mul ε hP]
    exact urad_mul hg hh
  inv_mem' := by
    intro g hg
    show URad J' U (P * uMat g⁻¹ * P⁻¹)
    refine urad_inv hg ?_ ?_ (conj_mat_unitary ε hP hJ g)
    · rw [← conj_mat_mul ε hP, inv_mul_cancel, conj_mat_one ε hP]
    · rw [← conj_mat_mul ε hP, mul_inv_cancel, conj_mat_one ε hP]
end Sub
def HCCusp : Prop :=
  ∀ (n : ℕ) (ε : Fin n → Bool) (lam : Fin n → ℝ) (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)), IsDS ε lam σ →
    ∀ u w : H, u ∈ lowKSub ε lam σ → w ∈ lowKSub ε lam σ →
    ∀ P J' : Matrix (Fin n) (Fin n) ℂ, IsUnit P → Pᴴ * J' * P = Formalism.REAL.Jm ε →
    ∀ U : Submodule ℂ (Fin n → ℂ), U ≠ ⊥ → (∀ x ∈ U, ∀ y ∈ U, Formalism.UG.hform (starRingEnd ℂ) J' x y = 0) →
    ∀ N : Subgroup (Formalism.REAL.UJ ε), (N : Set (Formalism.REAL.UJ ε)) = {g | URad J' U (P * uMat g * P⁻¹)} →
    ∀ ν : Measure N, ν.IsHaarMeasure →
    ∀ x y : Formalism.REAL.UJ ε, ∫ m, coefOn σ u w (x * (m : Formalism.REAL.UJ ε) * y) ∂ν = 0
def URadUnimod : Prop :=
  ∀ (n : ℕ) (ε : Fin n → Bool) (P J' : Matrix (Fin n) (Fin n) ℂ), IsUnit P → Pᴴ * J' * P = Formalism.REAL.Jm ε →
    ∀ U : Submodule ℂ (Fin n → ℂ), U ≠ ⊥ → (∀ x ∈ U, ∀ y ∈ U, Formalism.UG.hform (starRingEnd ℂ) J' x y = 0) →
    ∀ N : Subgroup (Formalism.REAL.UJ ε), (N : Set (Formalism.REAL.UJ ε)) = {g | URad J' U (P * uMat g * P⁻¹)} →
    ∀ ν : Measure N, ν.IsHaarMeasure → ν.IsMulRightInvariant
end Formalism.MainNotions.BridgeUnipRad
end


