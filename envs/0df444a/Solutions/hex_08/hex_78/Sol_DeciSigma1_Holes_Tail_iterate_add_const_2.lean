-- Prove2me | solution 2 for DeciSigma1.Holes.Tail.iterate_add_const
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:20:53.731892+00:00
-- url     : https://prove2.me/submissions/9355765c-e833-42f8-b992-8827c1226571

module
public import Definitions.hex_66.hex_90.Def_LeanPool_DeciSigma1_Arithmetic_FinitePaths
public import Definitions.hex_a0.hex_5f.Def_LeanPool_DeciSigma1_Holes_Tail_Levels
public import Mathlib.Tactic.Ring.RingNF
public import Definitions.hex_63.hex_20.Def_LeanPool_DeciSigma1_Holes_Tail_TerminalRays
set_option autoImplicit true
@[expose] public section
public section
open DeciSigma1 DeciSigma1.Holes DeciSigma1.Holes.Tail
open DeciSigma1.Readers DeciSigma1.Words
open DeciSigma1.Automata DeciSigma1.Readers.Table
variable {α S : Type} {k : ℕ}
theorem solution (h b0 : ℕ) : ∀ n, (fun b => b + h)^[n] b0 = b0 + n * h
  := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
