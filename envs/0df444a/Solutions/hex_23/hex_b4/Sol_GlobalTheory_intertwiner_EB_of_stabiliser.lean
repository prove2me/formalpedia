-- Prove2me | solution 1 for GlobalTheory.intertwiner_EB_of_stabiliser
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T07:38:30.654679+00:00
-- url     : https://prove2.me/submissions/ddd72733-4b2b-4a98-bd90-d8588a6c5aa7

import Mathlib
import Definitions.hex_33.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DifferentialOperatorBracket
import Definitions.hex_03.hex_15.Def_Formalism_RealPlaceAnalysis_ThirdArithmeticHolds
import Definitions.hex_38.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IntertwinerDOpOfStabiliser
import Theorems.hex_3e.hex_00.Thm_GlobalTheory_intertwiner_dOp_of_stabiliser
import Theorems.hex_f4.hex_73.Thm_Formalism_FourierDecayAlt_P_QrD_frame_lie
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_55.hex_70.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_add
import Theorems.hex_c6.hex_87.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Qr
open Formalism.REAL (qdet GlRel IsHW)
open Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.QrD
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution : ∀ (V₁ : Type) [NormedAddCommGroup V₁] [NormedSpace ℂ V₁] [FiniteDimensional ℂ V₁] (V₂ : Type) [NormedAddCommGroup V₂] [NormedSpace ℂ V₂] [FiniteDimensional ℂ V₂] (k r m : ℕ) (z e : (Fin (2 * r + k + 1) → ℂ)) (π₁ : Mx k r → (V₁ →L[ℂ] V₁)) (π₂ : Mx k r → (V₂ →L[ℂ] V₂)) (T : V₁ →L[ℂ] V₂) (B : Fin m → (Fin (2 * r + k + 1) → ℂ)), IsRepW k r z π₁ → IsRepW k r z π₂ → IsFrameOf k r [z, e] B → (∀ h ∈ UWset k r z, h *ᵥ e = e → ∀ v, T (π₁ h v) = π₂ h (T v)) → ∀ a b v, T (EB π₁ B a b v) = EB π₂ B a b (T v) := by
  intro V₁ _ _ _ V₂ _ _ _ k r m z e π₁ π₂ T B h₁ h₂ hB hT a b v
  have hz : IsFrameOf k r [z] B := ⟨hB.1, hB.2.1, fun c y hy => hB.2.2 c y (by simp at hy; simp [hy])⟩
  have he : IsFrameOf k r [e] B := ⟨hB.1, hB.2.1, fun c y hy => hB.2.2 c y (by simp at hy; simp [hy])⟩
  have lz := frame_lie hz a b
  have le := frame_lie he a b
  have p1 := intertwiner_dOp_of_stabiliser T h₁ h₂ hT lz.1 le.1.2 v
  have p2 := intertwiner_dOp_of_stabiliser T h₁ h₂ hT lz.2 le.2.2 v
  show T (ecOp π₁ (unitB (Hpk k r) B a b) v) = ecOp π₂ (unitB (Hpk k r) B a b) (T v)
  unfold ecOp
  simp only [_root_.add_apply, _root_.smul_apply, map_add, map_smul, p1, p2]
end GlobalTheory
