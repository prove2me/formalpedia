-- Prove2me | Definitions.hex_12.hex_a5.Def_BackreferenceMatching_ExpectedTime
-- name    : BackreferenceMatching_ExpectedTime
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-01T16:14:10.600335+00:00
-- url     : https://prove2.me/theorems/12a5c911-6956-5a5c-ae6d-e7d4f31425da
-- title:
--   Expected running time and the triangle-detection hypothesis
-- statement:
--   A randomized word RAM may draw an independent uniform word in one instruction. It decides a problem in expected time $T$ if all halting outputs give the correct answer and the expected instruction count up to every finite horizon is at most $T$.
--
--   The triangle hypothesis asserts a positive exponent gap above linear in the number of edges of a simple undirected graph. Word length is logarithmic in the vertex count. An analogous decision predicate measures the expected time for matching a fixed expression as a function of the input word length.
-- source:
--   Soh Kumabe and Yuya Uezato, On the Complexity of the Matching Problem of Regular Expressions with Backreferences, arXiv:2605.07289, §3.2. https://arxiv.org/abs/2605.07289

import Definitions.hex_67.hex_d4.Def_BackreferenceMatching_Hardness

namespace BackreferenceMatching

open Lax808846.Ram

inductive RandomInstr where
  | ordinary (i : Instr)
  | draw (cell : ℕ)

abbrev RandomProgram := List RandomInstr

def randomStep (p : RandomProgram) (bits : ℕ) (s : State) (b : Fin (2^bits)) :
    Option State :=
  match p[s.pc]? with
  | none => none
  | some (.ordinary i) => i.effect bits s
  | some (.draw cell) => some { s with pc := s.pc + 1, mem := setCell bits s.mem cell b.val }

inductive RandomReach (p : RandomProgram) (bits : ℕ) (input : List ℕ) : State → Prop where
  | start : RandomReach p bits input (initState input)
  | next {s u : State} (h : RandomReach p bits input s) (b : Fin (2^bits))
      (hstep : randomStep p bits s b = some u) : RandomReach p bits input u

/-- Expected number of instructions executed up to a finite horizon. -/
noncomputable def truncatedTime (p : RandomProgram) (bits : ℕ) : ℕ → State → ℝ
  | 0, _ => 0
  | h + 1, s =>
      match p[s.pc]? with
      | none => 0
      | some (.ordinary i) =>
          1 + (i.effect bits s).elim 0 (truncatedTime p bits h)
      | some (.draw cell) =>
          1 + (∑ b : Fin (2^bits), truncatedTime p bits h
            { s with pc := s.pc + 1, mem := setCell bits s.mem cell b.val }) / (2 : ℝ)^bits

def ExpectedDecision (p : RandomProgram) (bits : ℕ) (input : List ℕ) (claim : Prop)
    (budget : ℝ) : Prop :=
  (∀ (s : State), RandomReach p bits input s →
    (∃ b : Fin (2^bits), randomStep p bits s b = none) → CorrectBit claim s.out) ∧
  ∀ h, truncatedTime p bits h (initState input) ≤ budget

def ExpectedTriangleAlgorithm (exponent : ℝ) : Prop :=
  ∃ (p : RandomProgram) (a c : ℕ), ∀ g : InputGraph,
    ExpectedDecision p (wordBits a (g.vertices + 8)) g.code g.hasTriangle
      (c * ((g.edges.length : ℝ) + 2)^exponent)

def TriangleHypothesis : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ¬ ExpectedTriangleAlgorithm (1 + δ - ε)

def ExpectedFixedAlgorithm {q : ℕ} (e : Expr q) (exponent : ℝ) : Prop :=
  ∃ (p : RandomProgram) (a c : ℕ), ∀ w : Word q,
    ExpectedDecision p (wordBits a (w.length + q + 8)) (wordCode w) (Matches e w)
      (c * ((w.length : ℝ) + 2)^exponent)

end BackreferenceMatching


