-- Prove2me | solution 1 for GlobalTheory.Survey.MatrixExponentialEntries.compact_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T03:33:56.854775+00:00
-- url     : https://prove2.me/submissions/19404f9a-90f9-46dc-a943-fc96d3d3f206

import Mathlib
import Definitions.hex_9b.hex_12.Def_Formalism_PeriodIntegrals_CapelliEig
import Definitions.hex_69.hex_5c.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_MatrixExponentialEntries
import Theorems.hex_38.hex_79.Thm_GlobalTheory_Survey_MatrixExponentialEntries_norm_entry
import Theorems.hex_c5.hex_28.Thm_Formalism_REAL_isClosedEmbeddingMatrix


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory
noncomputable section
open GlobalTheory GlobalTheory.Survey GlobalTheory.Survey.MatrixExponentialEntries
open PI.UpqRep
namespace GlobalTheory.Survey.MatrixExponentialEntries
theorem _root_.solution (ε : Fin 1 → Bool) : CompactSpace (UJ ε) := by
  have hc : IsCompact (Set.pi Set.univ fun _ : Fin 1 => Set.pi Set.univ fun _ : Fin 1 => Metric.closedBall (0 : ℂ) 1) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _
  have h := (isClosedEmbeddingMatrix 1 ε).1.isCompact_preimage hc
  refine ⟨h.of_isClosed_subset isClosed_univ ?_⟩
  intro g _ i _ j _
  obtain rfl : i = 0 := Subsingleton.elim _ _
  obtain rfl : j = 0 := Subsingleton.elim _ _
  simpa using (norm_entry g.2).le
end GlobalTheory.Survey.MatrixExponentialEntries
