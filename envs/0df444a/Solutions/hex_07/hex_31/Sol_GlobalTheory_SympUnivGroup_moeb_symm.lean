-- Prove2me | solution 1 for GlobalTheory.SympUnivGroup.moeb_symm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T12:26:34.757341+00:00
-- url     : https://prove2.me/submissions/48fa31cd-98a2-40ce-8f7d-45b02fa0dc71

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_c5.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsMoreLast
import Definitions.hex_b2.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapOfRealAdd
import Definitions.hex_05.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsFurtherAlt
import Definitions.hex_31.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapOfRealOne
import Definitions.hex_cb.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelActionIsMulAction
import Theorems.hex_cc.hex_f1.Thm_GlobalTheory_SympUnivGroup_den_eq
import Theorems.hex_eb.hex_a1.Thm_GlobalTheory_SympUnivGroup_moeb_eq
import Theorems.hex_8d.hex_9c.Thm_GlobalTheory_SympUnivGroup_rels
import Theorems.hex_25.hex_84.Thm_GlobalTheory_SympUnivGroup_skew

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
open GlobalTheory GlobalTheory.SympUnivGroup
variable {g : ℕ}
namespace GlobalTheory.SympUnivGroup
theorem _root_.solution (γ : Sp g) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm)
    (hd : (den γ τ).det ≠ 0) : (moeb γ τ).IsSymm := by
  obtain ⟨h1, h2, h3⟩ := rels γ
  have hs := skew h1 h2 h3 τ τ
  rw [sub_self, sub_eq_zero] at hs
  have hτ' : τᵀ = τ := hτ
  have hD : (den γ τ)ᵀ = τ * (cx γ.mat.toBlocks₂₁)ᵀ + (cx γ.mat.toBlocks₂₂)ᵀ := by
    rw [den_eq, transpose_add, transpose_mul, hτ']
  have hN : (cx γ.mat.toBlocks₁₁ * τ + cx γ.mat.toBlocks₁₂)ᵀ =
      τ * (cx γ.mat.toBlocks₁₁)ᵀ + (cx γ.mat.toBlocks₁₂)ᵀ := by
    rw [transpose_add, transpose_mul, hτ']
  rw [← hD, ← hN, ← den_eq] at hs

  have hu : IsUnit (den γ τ).det := Ne.isUnit hd
  have hut : IsUnit (den γ τ)ᵀ.det := by rwa [det_transpose]
  show (moeb γ τ)ᵀ = moeb γ τ
  rw [moeb_eq, transpose_mul, transpose_nonsing_inv]
  set D := den γ τ
  set N := cx γ.mat.toBlocks₁₁ * τ + cx γ.mat.toBlocks₁₂
  calc Dᵀ⁻¹ * Nᵀ = Dᵀ⁻¹ * (Nᵀ * D) * D⁻¹ := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, mul_nonsing_inv _ hu, Matrix.mul_one]
    _ = Dᵀ⁻¹ * (Dᵀ * N) * D⁻¹ := by rw [hs]
    _ = N * D⁻¹ := by rw [← Matrix.mul_assoc, nonsing_inv_mul _ hut, Matrix.one_mul]
end GlobalTheory.SympUnivGroup
