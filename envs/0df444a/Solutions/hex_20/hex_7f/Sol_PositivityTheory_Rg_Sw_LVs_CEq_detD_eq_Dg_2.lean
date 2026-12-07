-- Prove2me | solution 2 for PositivityTheory.Rg.Sw.LVs.CEq.detD_eq_Dg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:24:17.030657+00:00
-- url     : https://prove2.me/submissions/3336b218-0f3b-4ee7-8b22-6cb8e200be5a

import Mathlib
import Definitions.hex_1c.hex_7d.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AnalyticDeterminants_CayleyA
import Definitions.hex_e0.hex_50.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AnalyticDeterminants_CayleyEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped ContDiff
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.LVs PositivityTheory.Rg.Sw.LVs.CEq
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
omit [DecidableEq ι]
theorem solution (F : Matrix κ κ ℂ → ℂ) : detD F = Dg (Fintype.equivFin κ) F := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
