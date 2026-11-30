-- Prove2me | solution 1 for GlobalTheory.T.rational_points_dense_in_wall
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T05:05:24.445266+00:00
-- url     : https://prove2.me/submissions/d295dc18-1ba4-4d0d-b8c9-a5d2a8dec885

import Mathlib
import Definitions.hex_74.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalPointsDenseInWall
import Definitions.hex_aa.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SlopeTestRemainingChoices
import Definitions.hex_6b.hex_9a.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ComponentMean
import Definitions.hex_c9.hex_08.Def_Formalism_SharpRestriction_Divisibility_LatticeTransfer
import Definitions.hex_b2.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalPointsDenseInWallStatement
import Theorems.hex_7e.hex_1c.Thm_GlobalTheory_Mean4_wallSet_subset_closure_rat


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.WeightThresholdDefs Filter Topology Classical GlobalTheory.FlagPoly GlobalTheory.FlagAr GlobalTheory.Mean4
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (N j : ℕ) (τ₀ : ι), 1 ≤ j → j < N → wallSet (N := N) j τ₀ (1 / (4 * (N : ℝ))) ⊆ closure {u | u ∈ wallSet (N := N) j τ₀ (1 / (4 * (N : ℝ))) ∧ ∀ τ i, ∃ q : ℚ, u τ i = (q : ℝ)} := by
  first | exact @GlobalTheory.Mean4.wallSet_subset_closure_rat | exact GlobalTheory.Mean4.wallSet_subset_closure_rat | (intros; apply GlobalTheory.Mean4.wallSet_subset_closure_rat <;> assumption)
end _root_.GlobalTheory.T
