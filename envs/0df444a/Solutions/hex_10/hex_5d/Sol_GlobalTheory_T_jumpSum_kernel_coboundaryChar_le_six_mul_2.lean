-- Prove2me | solution 2 for GlobalTheory.T.jumpSum_kernel_coboundaryChar_le_six_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T00:57:47.423842+00:00
-- url     : https://prove2.me/submissions/4f29f176-f330-4342-a377-9e1f5eda4ba8

import Mathlib
import Definitions.hex_79.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_JumpSumKernelCoboundaryCharLeSixMul
import Definitions.hex_59.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NoTowerQ
import Definitions.hex_a3.hex_70.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_JumpSumKernelCoboundaryCharLeSixMulStatement
import Theorems.hex_56.hex_54.Thm_GlobalTheory_PMon_Ram_jumpSum_kernel_le_six_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc ValuativeRel GroundTheory.LocalField GlobalTheory.PMon.Ram
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F L : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra F L] [ValuativeExtension F L] [FiniteDimensional F L] [IsGalois F L] (p E r : ℕ) (x : L) (a : (L ≃ₐ[F] L) → ℤ), p.Prime → 0 < E → OrdIs L p E → AxIn F L p → (∀ σ : L ≃ₐ[F] L, ∃ z ∈ 𝒪[L], σ x - x = (a σ : L) + (p : L) ^ r * z) → (∃ σ, ¬ (p : ℤ) ^ r ∣ a σ) → ∃ J : Subgroup (L ≃ₐ[F] L), (∀ σ, σ ∈ J ↔ (p : ℤ) ^ r ∣ a σ) ∧ jumpSum (wild F L) ⊤ J ≤ 6 * E := by
  first | exact @GlobalTheory.PMon.Ram.jumpSum_kernel_le_six_mul | exact GlobalTheory.PMon.Ram.jumpSum_kernel_le_six_mul | (intros; apply GlobalTheory.PMon.Ram.jumpSum_kernel_le_six_mul <;> assumption)
end _root_.GlobalTheory.T
