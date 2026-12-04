-- Prove2me | solution 1 for GlobalTheory.Published.TemperedComplex.exists_haar_glPart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T12:17:05.541792+00:00
-- url     : https://prove2.me/submissions/8073df40-9131-4581-88c1-55fff6f5fbcc

import Mathlib
import Definitions.hex_7f.hex_57.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_TemperedSubrepresentationComplex
import Definitions.hex_69.hex_fd.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ConclusionOfStepsOne
import Definitions.hex_bd.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_NegNotMemSpecialLinearPartUnitaryOneOne
import Definitions.hex_c8.hex_38.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HypothesesDet
import Theorems.hex_31.hex_52.Thm_GlobalTheory_Published_TemperedComplex_isClosed_glPart

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagLeviGroup GlobalTheory.GKModule GlobalTheory.RealInd
open GlobalTheory.LeviFactor GlobalTheory.FlagMeas.Model
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.Published GlobalTheory.Published.TemperedComplex
variable {n a : ℕ} {ε : Fin n → Bool}
namespace GlobalTheory.Published.TemperedComplex
theorem _root_.solution {j : Fin a → ℕ} {W : Flag n a} (hW : IsIsoFlag ε j W) (hj : ∀ i, 1 ≤ j i) :
    ∃ ν : Measure (glPart ε W), ν.IsHaarMeasure := by
  haveI : LocallyCompactSpace (glPart ε W) := (isClosed_glPart hW hj).locallyCompactSpace
  exact ⟨Measure.haar, inferInstance⟩
end GlobalTheory.Published.TemperedComplex
