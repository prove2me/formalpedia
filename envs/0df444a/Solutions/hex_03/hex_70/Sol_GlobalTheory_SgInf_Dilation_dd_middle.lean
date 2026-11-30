-- Prove2me | solution 1 for GlobalTheory.SgInf.Dilation.dd_middle
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T14:34:13.816048+00:00
-- url     : https://prove2.me/submissions/e5a424dc-69a1-48f1-8eb9-354dbb87d6d7

import Mathlib
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
import Definitions.hex_13.hex_c0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentUpperFacts
import Definitions.hex_b0.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselRootDilationNormalizesContractsUnipotent

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.SgInf GlobalTheory.SgInf.Dilation
variable {k r : ℕ}
namespace GlobalTheory.SgInf.Dilation
theorem _root_.solution (τ : ℝ) {i : Fin (2 * r + k + 1)} (h1 : r ≤ i.val) (h2 : i.val ≤ r + k) :
    dd k r τ i = 1 := by
  unfold dd
  rw [if_neg (by omega), if_pos h2]
end GlobalTheory.SgInf.Dilation
