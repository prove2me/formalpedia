-- Prove2me | solution 1 for GlobalTheory.Mom.Standing.gapAtLeast
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:14:13.030496+00:00
-- url     : https://prove2.me/submissions/affa6ff9-8288-4e7d-9627-ca8b15c4db84

import Mathlib
import Definitions.hex_a8.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SubsingletonIdxZero
import Definitions.hex_12.hex_62.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_PrCloudAddPrNode
import Theorems.hex_dd.hex_88.Thm_GlobalTheory_Mom_Standing_setup
import Theorems.hex_a7.hex_ad.Thm_GlobalTheory_Mom_Standing_gap_ge
import Theorems.hex_4f.hex_c1.Thm_GlobalTheory_Mom_InPP_gap_ge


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
theorem _root_.solution (H : Standing k r c Ch Cg C₀ P lam bv h q R) (hμ : InPP lam q μ) :
    GapAtLeast (sgnCN k r) μ (0.98 * h) := by
  intro a b hab
  have h1 := H.setup.2.2.1.2.1 a b hab
  rcases lt_trichotomy a b with e | e | e
  · rw [abs_of_pos (sub_pos.2 (H.setup.2.1.1.1 e))] at h1
    linarith [H.gap_ge hμ e, le_abs_self (μ a - μ b)]
  · exact absurd (e ▸ rfl) hab
  · rw [abs_sub_comm, abs_of_pos (sub_pos.2 (H.setup.2.1.1.1 e))] at h1
    linarith [H.gap_ge hμ e, neg_abs_le (μ a - μ b)]
end GlobalTheory.Mom.Standing
