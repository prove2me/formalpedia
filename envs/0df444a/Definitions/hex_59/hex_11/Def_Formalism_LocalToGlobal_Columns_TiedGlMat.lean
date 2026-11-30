-- Prove2me | Definitions.hex_59.hex_11.Def_Formalism_LocalToGlobal_Columns_TiedGlMat
-- name    : Formalism_LocalToGlobal_Columns_TiedGlMat
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T17:49:20.131391+00:00
-- url     : https://prove2.me/theorems/5911cb07-40e0-4a6a-9efc-49eed5261619
-- title:
--   Tied Gl Mat
-- statement:
--   Definitions and structural lemmas for Tied Gl Mat, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedGlMat.lean

import Definitions.hex_b4.hex_4d.Def_Formalism_LocalToGlobal_Columns_GenericUnipotentCharacter
import Definitions.hex_9c.hex_a7.Def_Formalism_LocalToGlobal_HermitianForms_PsiZeroNontrivialCharacter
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
open Matrix
noncomputable section
namespace Formalism.L2.Col
open Formalism.L2.Forms (blkOf entN InJ blkMat)
theorem glm_blkIdx {t : ℕ} (ht : 0 < t) (j x : ℕ) : blkIdx (List.replicate j t) x = min (x / t) j := by
  induction j generalizing x with
  | zero => simp [blkIdx]
  | succ j ih =>
    simp only [List.replicate_succ, blkIdx]
    split_ifs with h
    · rw [Nat.div_eq_of_lt h]; omega
    · have hx : x / t = (x - t) / t + 1 := Nat.div_eq_sub_div ht (by omega)
      rw [ih, hx]; omega
section Grp
variable {κ k' : Type} [CommRing κ] [Field k'] {n : ℕ}
def glmInJ (a t fc : ℕ) (zl : Bool) (M : Matrix (Fin n) (Fin n) κ) : Prop :=
  (∀ x y : Fin n, blkOf a t y < blkOf a t x → M x y = 0) ∧ (∀ x : Fin n, (x : ℕ) < a → M x x = 1) ∧
  (∀ x y : Fin n, (y : ℕ) = fc → M x y = if x = y then 1 else 0) ∧
  (zl = true → ∀ x y : Fin n, (y : ℕ) + 1 = n →
    M x y = (if x = y then 1 else 0) ∧ M y x = (if x = y then 1 else 0))
end Grp
section Chr
variable {κ k' K : Type} [CommRing κ] [Field k'] [Field K] {n : ℕ}
def glmPsi (e : κ ≃+* k') (σ₀ : K →+* ℂ) (ψ : AddChar κ K) : AddChar k' ℂ where
  toFun x := σ₀ (ψ (e.symm x))
  map_zero_eq_one' := by rw [map_zero, AddChar.map_zero_eq_one, map_one]
  map_add_eq_mul' x y := by rw [map_add, AddChar.map_add_eq_mul, map_mul]
open Classical in

def glmChi (e : κ ≃+* k') (σ₀ : K →+* ℂ) (χ : κˣ →* Kˣ) : MulChar k' ℂ :=
  MulChar.ofUnitHom ((Units.map σ₀.toMonoidHom).comp (χ.comp (Units.map e.symm.toRingHom.toMonoidHom)))
def equalBlockPositionsEquiv {a t j s : ℕ} (ht : 0 < t) (hs : s < j) (hn : a + j * t ≤ n) :
    Fin t ≃ {i : Fin n // coarse a (List.replicate j t) i.val = s + 1} where
  toFun c := ⟨⟨a + s * t + c, by
      have h1 : (s + 1) * t ≤ j * t := Nat.mul_le_mul_right t hs
      have := c.2
      rw [Nat.add_mul, Nat.one_mul] at h1
      omega⟩, by
    show coarse a (List.replicate j t) (a + s * t + c) = s + 1
    rw [coarse_of_le (by omega), glm_blkIdx ht]
    have h2 : (a + s * t + c - a) / t = s := by
      rw [show a + s * t + c - a = c + t * s by rw [Nat.mul_comm t s]; omega, Nat.add_mul_div_left _ _ ht,
        Nat.div_eq_of_lt c.2, Nat.zero_add]
    rw [h2]; omega⟩
  invFun i := ⟨i.1.val - (a + s * t), by
    have h := i.2
    have ha : a ≤ i.1.val := by
      by_contra hlt
      rw [coarse_of_lt (Nat.not_le.1 hlt)] at h
      omega
    rw [coarse_of_le ha, glm_blkIdx ht] at h
    have h3 : (i.1.val - a) / t = s := by omega
    have h4 := Nat.div_add_mod (i.1.val - a) t
    have h5 := Nat.mod_lt (i.1.val - a) ht
    rw [h3, Nat.mul_comm] at h4
    omega⟩
  left_inv c := by
    apply Fin.ext
    show a + s * t + c - (a + s * t) = c
    omega
  right_inv i := by
    apply Subtype.ext
    apply Fin.ext
    show a + s * t + (i.1.val - (a + s * t)) = i.1.val
    have h := i.2
    have ha : a ≤ i.1.val := by
      by_contra hlt
      rw [coarse_of_lt (Nat.not_le.1 hlt)] at h
      omega
    rw [coarse_of_le ha, glm_blkIdx ht] at h
    have h3 : (i.1.val - a) / t = s := by omega
    have h4 := Nat.div_add_mod (i.1.val - a) t
    rw [h3, Nat.mul_comm] at h4
    omega
end Chr
end Formalism.L2.Col


