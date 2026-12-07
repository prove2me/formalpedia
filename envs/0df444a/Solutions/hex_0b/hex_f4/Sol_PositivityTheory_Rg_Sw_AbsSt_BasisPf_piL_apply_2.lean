-- Prove2me | solution 2 for PositivityTheory.Rg.Sw.AbsSt.BasisPf.piL_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T04:37:58.443841+00:00
-- url     : https://prove2.me/submissions/2dab1f77-3da9-4320-bc7a-73801f654c2e

import Mathlib
import Definitions.hex_16.hex_0c.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_BasisA
import Definitions.hex_85.hex_2e.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_FirstCountableBlockMatrices
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Set Filter Topology
open scoped NNReal
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.AbsSt PositivityTheory.Rg.Sw.AbsSt.BasisPf
open PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.AbsSt
variable {m n : ℕ}
variable [MeasurableSpace (KR n)] [BorelSpace (KR n)] (ν : Measure (KR n)) [IsFiniteMeasure ν]
theorem solution (κ h : C(KR n, ℂ)) (k' : KR n) : piL ν κ h k' = ∫ k, κ k * h (k' * k) ∂ν := by 
  rfl
