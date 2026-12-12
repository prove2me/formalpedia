-- Prove2me | Definitions.hex_ad.hex_c8.Def_MUT_SuccinctTestProblems
-- name    : MUT_SuccinctTestProblems
-- status  : Definition
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T18:19:27.899167+00:00
-- url     : https://prove2.me/theorems/adc881d9-f598-5d12-9a6b-3f33d70e85a8
-- title:
--   Succinct deterministic comparison experiments
-- statement:
--   A finite tuple of Boolean formulas computes the next n-bit state, and a separate formula computes the alarm. The initial state and all formulas are explicit, while the horizon is binary encoded. The decision language asks whether the alarm occurs by that horizon; invalid widths, variables, and array lengths are excluded.
-- source:
--   Yasufumi Nakata, Mind-Uploading Theory Problem Book (2026-11-30), explicitly specified model for the remaining questions, 2026-12-02. https://docs.google.com/document/d/1tNn7H1qVfmDUnRgBVG-o4zIns6SOpEzdpRaRYveNSSU A05: deterministic circuit-compressed state representation, separately from explicit rational-state tables.

import Definitions.hex_93.hex_94.Def_MUT_TestResources

noncomputable section
namespace MindUploadingTheory

inductive TestBooleanCircuit where
  | input : ℕ → TestBooleanCircuit
  | constant : Bool → TestBooleanCircuit
  | neg : TestBooleanCircuit → TestBooleanCircuit
  | conj : TestBooleanCircuit → TestBooleanCircuit → TestBooleanCircuit
  | disj : TestBooleanCircuit → TestBooleanCircuit → TestBooleanCircuit

def TestBooleanCircuit.eval (x : List Bool) : TestBooleanCircuit → Bool
  | .input i => x.getD i false
  | .constant b => b
  | .neg c => !(c.eval x)
  | .conj c d => c.eval x && d.eval x
  | .disj c d => c.eval x || d.eval x

def TestBooleanCircuit.valid (n : ℕ) : TestBooleanCircuit → Prop
  | .input i => i < n
  | .constant _ => True
  | .neg c => c.valid n
  | .conj c d => c.valid n ∧ d.valid n
  | .disj c d => c.valid n ∧ d.valid n

def TestBooleanCircuit.code : TestBooleanCircuit → List ℕ
  | .input i => [0,i]
  | .constant false => [1]
  | .constant true => [2]
  | .neg c => 3 :: c.code
  | .conj c d => [4] ++ c.code ++ d.code
  | .disj c d => [5] ++ c.code ++ d.code

structure SuccinctTestData where
  width : ℕ
  initial : List Bool
  next : List TestBooleanCircuit
  alarm : TestBooleanCircuit
  horizon : ℕ

def ValidSuccinctTest (d : SuccinctTestData) : Prop :=
  0 < d.width ∧ d.initial.length = d.width ∧
  d.next.length = d.width ∧
  (∀ c ∈ d.next, c.valid d.width) ∧ d.alarm.valid d.width

def succinctTestStep (d : SuccinctTestData) (x : List Bool) : List Bool :=
  d.next.map (fun c => c.eval x)

def succinctTestRun (d : SuccinctTestData) : ℕ → List Bool
  | 0 => d.initial
  | n+1 => succinctTestStep d (succinctTestRun d n)

def succinctTestCode (d : SuccinctTestData) : List Bool :=
  testNatCode d.width ++ testBoolListCode d.initial ++
  testNatCode d.next.length ++
  d.next.flatMap (fun c => testNatListCode c.code) ++
  testNatListCode d.alarm.code ++ testNatCode d.horizon

def SuccinctDeterministicTest : TestLanguage := fun w =>
  ∃ d : SuccinctTestData, succinctTestCode d = w ∧ ValidSuccinctTest d ∧
    ∃ t : ℕ, t ≤ d.horizon ∧ d.alarm.eval (succinctTestRun d t) = true

end MindUploadingTheory


