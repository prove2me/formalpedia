-- Prove2me | solution 1 for GlobalTheory.CyclotomicQExpansion.sub_mul_and_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:10:16.784577+00:00
-- url     : https://prove2.me/submissions/412e8b1b-1bad-4251-bc80-08179ee63c1c

import Mathlib
import Definitions.hex_6c.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsRootOfIsAlgClosed
import Definitions.hex_17.hex_56.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SubstUpperTriangularHahnMulAndOne
import Theorems.hex_be.hex_6b.Thm_GlobalTheory_CyclotomicQExpansion_eOm_add
import Theorems.hex_06.hex_09.Thm_GlobalTheory_CyclotomicQExpansion_eOm_zero
import Theorems.hex_7c.hex_9a.Thm_GlobalTheory_CyclotomicQExpansion_cm_mul
import Theorems.hex_2c.hex_4c.Thm_GlobalTheory_CyclotomicQExpansion_cm_one
import Theorems.hex_6f.hex_1d.Thm_GlobalTheory_CyclotomicQExpansion_scale_mul
import Theorems.hex_9a.hex_11.Thm_GlobalTheory_CyclotomicQExpansion_scale_one
import Theorems.hex_05.hex_f9.Thm_GlobalTheory_CyclotomicQExpansion_Api_scale_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.KZ GlobalTheory.CyclotomicQExpansion
open GlobalTheory GlobalTheory.CyclotomicQExpansion
namespace GlobalTheory.CyclotomicQExpansion
theorem _root_.solution : ∀ (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosed Ω] (ε : Ω →+* ℂ) (a b d : ℚ), 0 < a / d →
    ∀ φ ψ : HahnSeries ℚ Ω,
  sub ε a b d (φ * ψ) = sub ε a b d φ * sub ε a b d ψ ∧ sub ε a b d 1 = 1 := by
  intro Ω _ _ _ ε a b d h φ ψ
  have hc : ∀ r s : ℚ, eOm ε ((r + s) * b / d) = eOm ε (r * b / d) * eOm ε (s * b / d) := by
    intro r s; rw [← eOm_add]; congr 1; ring
  have h0 : eOm ε (0 * b / d) = 1 := by rw [zero_mul, zero_div, eOm_zero]
  refine ⟨?_, ?_⟩
  · simp only [sub]; rw [cm_mul _ hc, scale_mul h]
  · simp only [sub]; rw [cm_one _ h0, scale_one h]
end GlobalTheory.CyclotomicQExpansion
