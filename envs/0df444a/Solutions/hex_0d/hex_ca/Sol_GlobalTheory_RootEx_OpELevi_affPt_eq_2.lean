-- Prove2me | solution 2 for GlobalTheory.RootEx.OpELevi.affPt_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:03:09.860701+00:00
-- url     : https://prove2.me/submissions/b40e7c3b-9a20-46ae-bc0c-16bf5fd1e2bf

import Mathlib
import Definitions.hex_49.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SimpleSum
import Definitions.hex_2b.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LinearChangeOfVariablesLocalFieldMatrix
import Definitions.hex_77.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralCompBlocks
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.SplitWeil GlobalTheory.RootEx
noncomputable section
open GlobalTheory GlobalTheory.RootEx GlobalTheory.RootEx.OpELevi
variable {k : Type} [Field k] {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] {c : ℕ}
omit [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
theorem solution (p : ℕ) (x₀ : Matrix n n' k) (e) :
    affPt (c := c) p x₀ e = basePt c x₀ + ext p e := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
