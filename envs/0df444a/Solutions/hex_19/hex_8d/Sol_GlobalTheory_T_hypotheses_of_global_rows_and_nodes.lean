-- Prove2me | solution 1 for GlobalTheory.T.hypotheses_of_global_rows_and_nodes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T05:23:26.82396+00:00
-- url     : https://prove2.me/submissions/ecdf4a85-6b28-4058-abd9-d380380bbeb6

import Mathlib
import Definitions.hex_d2.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HypothesesOfGlobalRowsAndNodes
import Definitions.hex_b8.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ToGlob0
import Definitions.hex_51.hex_40.Def_Formalism_SharpRestriction_CuspSpanNormBounds_StandingHypothesesHoldFamily
import Definitions.hex_c2.hex_60.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HypothesesOfGlobalRowsAndNodesStatement
import Theorems.hex_23.hex_90.Thm_GlobalTheory_Diag_PG_standingHypotheses_of_glob0_nodes_Tr_bounds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S GlobalTheory.Diag.PG
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ eps CD : ℝ, 0 < eps → eps < 1 / 52 → 3 ≤ CD → ∀ C' Cl Cg : ℝ, 0 < Cl → Cl ≤ CD → ∃ x0 : ℝ, ∀ x, x0 ≤ x → ∀ (D : D7) (large₂ : SizeData₂ D) (cT CT : ℝ), large₂.sc.L = x ^ eps → 8 * large₂.CGam ≤ C' → Glob0 D x eps CD Cg → Nodes D x eps → (∀ u, large₂.sc.b ^ (cT * (D.R.m : ℝ)) ≤ Tr D u ∧ Tr D u ≤ large₂.sc.b ^ (CT * (D.R.m : ℝ))) → StandingHypotheses D large₂ C' Cl Cg (1 / 4) 3 cT CT := by
  first | exact @GlobalTheory.Diag.PG.standingHypotheses_of_glob0_nodes_Tr_bounds | exact GlobalTheory.Diag.PG.standingHypotheses_of_glob0_nodes_Tr_bounds | (intros; apply GlobalTheory.Diag.PG.standingHypotheses_of_glob0_nodes_Tr_bounds <;> assumption)
end _root_.GlobalTheory.T
