-- Prove2me | solution 1 for GlobalTheory.Mom.IsRange.gap_opp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T06:44:39.086196+00:00
-- url     : https://prove2.me/submissions/11d7cd01-e699-46fe-9969-e38a9d57cab7

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_a8.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SubsingletonIdxZero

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
attribute [instance] HRep.nG HRep.iP
variable {k r : ℕ}
namespace GlobalTheory.Mom
namespace IsRange
theorem _root_.solution {lam : Fin (2 * r + k + 1) → ℝ} {c h q : ℝ} (H : IsRange k r lam c h q)
    {a b : Fin (2 * r + k + 1)} (hab : sgnCN k r a ≠ sgnCN k r b) : 100 * q ≤ |lam a - lam b| := by
  obtain ⟨hc, hg, hq, -⟩ := H
  rcases le_or_gt q 0 with h0 | h0
  · exact le_trans (by linarith) (abs_nonneg _)
  refine le_trans ?_ (hg a b hab)
  have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hs : 1 ≤ Real.sqrt (2 * r + 2) := Real.one_le_sqrt.2 (by linarith)
  have hm : c ≤ max 1 c := le_max_right _ _
  have h1 : c * (100 * q) ≤ 100 * max 1 c * q := by nlinarith
  have h2 : 100 * max 1 c * q ≤ 100 * max 1 c * q * Real.sqrt (2 * r + 2) :=
    le_mul_of_one_le_right (by positivity) hs
  exact le_of_mul_le_mul_left (h1.trans (h2.trans hq)) hc
end IsRange
end GlobalTheory.Mom
