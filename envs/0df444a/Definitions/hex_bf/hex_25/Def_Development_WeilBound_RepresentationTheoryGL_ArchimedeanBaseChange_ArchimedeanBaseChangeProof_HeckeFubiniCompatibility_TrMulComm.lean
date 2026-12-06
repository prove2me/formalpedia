-- Prove2me | Definitions.hex_bf.hex_25.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_TrMulComm
-- name    : Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_TrMulComm
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T00:33:03.764764+00:00
-- url     : https://prove2.me/theorems/bf25d832-50be-5de5-8109-3adb4c901c4d
-- title:
--   Tr Mul Comm
-- statement:
--   Definitions and structural lemmas for Tr Mul Comm, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/HeckeFubiniCompatibility/TrMulComm.lean

import Definitions.hex_9f.hex_e3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_CompatFub
import Theorems.hex_a0.hex_5e.Thm_Formalism_L2_Col_IsFrameMod_sub
import Theorems.hex_b9.hex_84.Thm_Formalism_L2_Host_HChar_IsUnitary_inv
import Theorems.hex_6d.hex_1a.Thm_Formalism_L2_Host_HChar_LevelLe_inv
import Theorems.hex_9d.hex_77.Thm_Formalism_L2_Host_HChar_TrivOn_inv
import Theorems.hex_e5.hex_e8.Thm_Formalism_L2_Host_HChar_UnrAt_inv
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_ee.hex_9a.Thm_GlobalTheory_Mem_Chr_HChar_IsUnitary_inv
import Theorems.hex_44.hex_2b.Thm_GlobalTheory_Mem_Chr_HChar_LevelLe_inv
import Theorems.hex_c5.hex_c0.Thm_GlobalTheory_Mem_Chr_HChar_TrivOn_inv
import Theorems.hex_fa.hex_0b.Thm_GlobalTheory_Mem_Chr_HChar_UnrAt_inv
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_b2.hex_34.Thm_GlobalTheory_SmGL_IsSmoothChar_inv
import Theorems.hex_2e.hex_43.Thm_GlobalTheory_SplitHecke_GInt_inv
import Theorems.hex_b4.hex_e7.Thm_GlobalTheory_SplitHecke_IntM_sub
import Theorems.hex_55.hex_b0.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_comp
import Theorems.hex_ba.hex_ac.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_sub
import Theorems.hex_9a.hex_48.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_comp
import Theorems.hex_5c.hex_13.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_sub
import Theorems.hex_a5.hex_9a.Thm_GroundTheory_Automorphic_Sobolev_OpBound_comp
import Theorems.hex_5a.hex_e9.Thm_GroundTheory_Automorphic_Sobolev_OpBound_sub
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_c4.hex_5d.Thm_ReciprocityTheory_L2DbarEstimates_Ck_sub
import Theorems.hex_73.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_Holo_sub
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_9e.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_sub

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open PositivityTheory.RgTw (Mat G)
namespace PositivityTheory.Rg.BcB.CG
namespace PVC
variable {n : ℕ}
theorem mem_nilrad {W₁ W₂ : Submodule ℂ (Fin n → ℂ)} {X : Matrix (Fin n) (Fin n) ℂ} :
    X ∈ nilrad W₁ W₂ ↔ (∀ y, X *ᵥ y ∈ W₂) ∧ (∀ y ∈ W₂, X *ᵥ y ∈ W₁) ∧ ∀ y ∈ W₁, X *ᵥ y = 0 := Iff.rfl
theorem nil_mul_mem {W₁ W₂ : Submodule ℂ (Fin n → ℂ)} {X Y : Matrix (Fin n) (Fin n) ℂ}
    (hX : X ∈ nilrad W₁ W₂) (hY : Y ∈ nilrad W₁ W₂) : X * Y ∈ nilrad W₁ W₂ := by
  rw [mem_nilrad] at hX hY ⊢
  refine ⟨fun y => ?_, fun y _ => ?_, fun y hy => ?_⟩
  · rw [← Matrix.mulVec_mulVec]; exact hX.1 _
  · rw [← Matrix.mulVec_mulVec]; exact hX.2.1 _ (hY.1 y)
  · rw [← Matrix.mulVec_mulVec, hY.2.2 y hy, Matrix.mulVec_zero]
theorem nil_cube {W₁ W₂ : Submodule ℂ (Fin n → ℂ)} {X : Matrix (Fin n) (Fin n) ℂ}
    (hX : X ∈ nilrad W₁ W₂) : X * X * X = 0 := by
  rw [mem_nilrad] at hX
  refine Matrix.toLin'.injective (LinearMap.ext fun v => ?_)
  rw [Matrix.toLin'_apply, Matrix.toLin'_apply, Matrix.zero_mulVec, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec]
  exact hX.2.2 _ (hX.2.1 _ (hX.1 v))
def uOf {W₁ W₂ : Submodule ℂ (Fin n → ℂ)} (X : nilrad W₁ W₂) : G n where
  val := 1 + X.1
  inv := 1 - X.1 + X.1 * X.1
  val_inv := by
    calc (1 + X.1) * (1 - X.1 + X.1 * X.1) = 1 + X.1 * X.1 * X.1 := by noncomm_ring
      _ = 1 := by rw [nil_cube X.2, add_zero]
  inv_val := by
    calc (1 - X.1 + X.1 * X.1) * (1 + X.1) = 1 + X.1 * X.1 * X.1 := by noncomm_ring
      _ = 1 := by rw [nil_cube X.2, add_zero]
def nilSub (W₁ W₂ : Submodule ℂ (Fin n → ℂ)) : Subgroup (G n) where
  carrier := PositivityTheory.RgBcC.nilSet W₁ W₂
  one_mem' := by
    show ((1 : G n).val - 1) ∈ nilrad W₁ W₂
    rw [Units.val_one, sub_self]; exact zero_mem _
  mul_mem' := by
    intro a b ha hb
    have ha' : a.val - 1 ∈ nilrad W₁ W₂ := ha
    have hb' : b.val - 1 ∈ nilrad W₁ W₂ := hb
    show (a * b).val - 1 ∈ nilrad W₁ W₂
    have e : (a * b).val - 1 = (a.val - 1) + (b.val - 1) + (a.val - 1) * (b.val - 1) := by
      rw [Units.val_mul]; noncomm_ring
    rw [e]; exact add_mem (add_mem ha' hb') (nil_mul_mem ha' hb')
  inv_mem' := by
    intro a ha
    have ha' : a.val - 1 ∈ nilrad W₁ W₂ := ha
    show (a⁻¹ : G n).val - 1 ∈ nilrad W₁ W₂
    have h3 := nil_cube ha'
    have hinv : (a⁻¹ : G n).val = 1 - (a.val - 1) + (a.val - 1) * (a.val - 1) := by
      have e : a.val * (1 - (a.val - 1) + (a.val - 1) * (a.val - 1)) = 1 := by
        calc a.val * (1 - (a.val - 1) + (a.val - 1) * (a.val - 1))
            = 1 + (a.val - 1) * (a.val - 1) * (a.val - 1) := by noncomm_ring
          _ = 1 := by rw [h3, add_zero]
      calc (a⁻¹ : G n).val = (a⁻¹ : G n).val * (a.val * (1 - (a.val - 1) + (a.val - 1) * (a.val - 1))) := by
            rw [e, mul_one]
        _ = _ := by rw [← mul_assoc, Units.inv_mul, one_mul]
    rw [hinv]
    have e2 : 1 - (a.val - 1) + (a.val - 1) * (a.val - 1) - 1 = -(a.val - 1) + (a.val - 1) * (a.val - 1) := by
      abel
    rw [e2]; exact add_mem (neg_mem ha') (nil_mul_mem ha' ha')
def eN (W₁ W₂ : Submodule ℂ (Fin n → ℂ)) (X : nilrad W₁ W₂) : nilSub W₁ W₂ :=
  ⟨uOf X, show (1 + X.1) - 1 ∈ nilrad W₁ W₂ by rw [add_sub_cancel_left]; exact X.2⟩
def eH (W₁ W₂ : Submodule ℂ (Fin n → ℂ)) : nilrad W₁ W₂ ≃ₜ nilSub W₁ W₂ where
  toFun := eN W₁ W₂
  invFun w := ⟨w.1.val - 1, w.2⟩
  left_inv X := Subtype.ext (show 1 + X.1 - 1 = X.1 by rw [add_sub_cancel_left])
  right_inv w := Subtype.ext (Units.ext (show 1 + (w.1.val - 1) = w.1.val by rw [add_sub_cancel]))
  continuous_toFun := by
    apply Continuous.subtype_mk
    rw [Units.continuous_iff]
    constructor
    · show Continuous fun X : nilrad W₁ W₂ => 1 + X.1
      fun_prop
    · show Continuous fun X : nilrad W₁ W₂ => 1 - X.1 + X.1 * X.1
      fun_prop
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact (Units.continuous_val.comp continuous_subtype_val).sub continuous_const
section Haar
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {W₁ W₂ : Submodule ℂ (Fin n → ℂ)}
end Haar
end PVC
end PositivityTheory.Rg.BcB.CG
end


