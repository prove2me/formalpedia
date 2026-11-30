-- Prove2me | solution 1 for GlobalTheory.Mom.Standing.isHCParam
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T03:04:24.851265+00:00
-- url     : https://prove2.me/submissions/d5770102-831f-4387-828d-f7d2820ac070

import Mathlib
import Definitions.hex_a8.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SubsingletonIdxZero
import Definitions.hex_12.hex_62.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_PrCloudAddPrNode
import Theorems.hex_dd.hex_88.Thm_GlobalTheory_Mom_Standing_setup
import Theorems.hex_b6.hex_7e.Thm_GlobalTheory_Mom_Standing_four_le_gap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Finset Formalism.QuantumDeterminants Formalism.MainNotions.S
open scoped InnerProductSpace ENNReal
noncomputable section
open GlobalTheory GlobalTheory.Mom
variable {k r : ℕ}
attribute [instance] Flag.nG Flag.iP
variable {c Ch Cg C₀ bv h q : ℝ} {P : Mat k r} {lam μ : Fin (2 * r + k + 1) → ℝ}
  {R : (Fin (2 * r + k + 1) → ℝ) → HRep k r}
open GlobalTheory.Mom.Standing
namespace GlobalTheory.Mom.Standing
theorem _root_.solution (H : Standing k r c Ch Cg C₀ P lam bv h q R) (hμ : InPP lam (q + r + 2) μ) : IsHCParam μ := by
  refine ⟨fun a b hab => by linarith [H.four_le_gap hμ hab], fun a => ?_⟩
  obtain ⟨m, hm⟩ := hμ.1 a
  obtain ⟨m', hm'⟩ := H.setup.2.1.1.2 a
  exact ⟨m + m', by rw [Int.cast_add]; linarith⟩
end GlobalTheory.Mom.Standing
