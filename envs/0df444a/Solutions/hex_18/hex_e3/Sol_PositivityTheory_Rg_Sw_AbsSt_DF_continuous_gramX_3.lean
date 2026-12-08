-- Prove2me | solution 3 for PositivityTheory.Rg.Sw.AbsSt.DF.continuous_gramX
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:22:53.378603+00:00
-- url     : https://prove2.me/submissions/a262168b-bc63-4f87-9913-e1f233c2b7d0

import Mathlib
import Definitions.hex_5a.hex_dd.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_HasDerivAtPhi
import Definitions.hex_6b.hex_7e.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_ContinuousGramX
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Set Filter Topology MvPolynomial
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.AbsSt PositivityTheory.Rg.Sw.AbsSt.DF
open PositivityTheory.Rg.Sw
variable {m n : ℕ}
theorem solution (ε : Fin m → Bool) : Continuous (gramX (n := n) ε) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
