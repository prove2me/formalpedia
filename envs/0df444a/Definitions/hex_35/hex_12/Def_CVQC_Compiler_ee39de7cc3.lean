-- Prove2me | Definitions.hex_35.hex_12.Def_CVQC_Compiler_ee39de7cc3
-- name    : CVQC_Compiler_ee39de7cc3
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-16T21:11:01.288839+00:00
-- url     : https://prove2.me/theorems/35123b14-3ad8-58c2-8329-fcede9882e89
-- title:
--   Bounded-stack history serialization and a uniform real compiler
-- statement:
--   - **Bounded Stack Native Serialization.** Exact fixed-template stream for the truth table stage of a bounded native transition.
--   - **Bounded Stack History Serialization.** Generate the bounded native history by serializing every transition in its own workspace and copying its output into the next slot.
--   - **Uniform Real Compiler.** The exact H/CCZ compiler serializes an arbitrary target word in polynomial time. The register width, precision, target instructions, and local T word all come from one published verifier input.
--
--   The corresponding formal source files are [Lem_QSampVerif_BoundedStackNativeSerialization](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_BoundedStackNativeSerialization.lean), [Lem_QSampVerif_BoundedStackHistorySerialization](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_BoundedStackHistorySerialization.lean), [Lem_QSampVerif_UniformRealCompiler](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_UniformRealCompiler.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_BoundedStackNativeSerialization.lean

/-
MIT License

Copyright (c) 2026 Yi Lee

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

import Definitions.hex_4c.hex_25.Def_CVQC_Compiler_4613863376
import Definitions.hex_60.hex_31.Def_CVQC_QuantumCircuits_0d10a08110
import Definitions.hex_11.hex_da.Def_CVQC_Compiler_9a003403a2
import Definitions.hex_7f.hex_42.Def_CVQC_QuantumCircuits_6fec1fad9e
import Definitions.hex_73.hex_a9.Def_CVQC_StatePreparation_c4e6007985
import Definitions.hex_63.hex_59.Def_CVQC_QuantumCircuits_0e8aa9c30b


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_BoundedStackNativeSerialization


set_option autoImplicit false
set_option maxHeartbeats 800000

namespace QSampVerif.BoundedStackExecution

open Turing.TM2 QAlgorithms.Complexity
open NativeRoundSerializer UnaryTupleArithmetic

noncomputable section

variable {K Λ σ : Type} {Γ : K → Type}
variable [DecidableEq K] [Fintype K] [Fintype Λ] [Fintype σ] [∀ k, Fintype (Γ k)]

private abbrev cvqcPrivate1_nFields (cap : ℕ) := fieldCount Γ Λ σ cap

private def cvqcPrivate1_lookupJobs (M : Λ → Stmt Γ Λ σ) (cap : ℕ) (i : Fin (cvqcPrivate1_nFields (Γ := Γ) (Λ := Λ) (σ := σ) cap)) :
    List (CircuitTemplate (nativeStepWidth M cap)) :=
  NativeTemplateStream.jobs
    ((NativeProgramInterpreter.lookupRowEmbedding _ _ i).trans (nativeStepLayout M cap).lookup)
    ((NativeParallelLookup.lookupCodes (bitTable M cap i)).map NativeProgramInterpreter.lookupRowTemplate)

private abbrev cvqcPrivate1_LookupRow (Γ : K → Type) (Λ σ : Type) [Fintype Λ] [Fintype σ] [∀ k, Fintype (Γ k)] :=
  Σ cap : ℕ, Fin (fieldCount Γ Λ σ cap)

private def cvqcPrivate1_rowArgs (d : cvqcPrivate1_LookupRow Γ Λ σ) : Fin 2 → ℕ := ![d.1, d.2.val]

private theorem cvqcPrivate1_input_pair (a b : ℕ) : input ![a, b] = tup [unary a, unary b] := rfl

private theorem cvqcPrivate1_lookupJobRow_polytime (M : Λ → Stmt Γ Λ σ) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ cap (i : Fin (cvqcPrivate1_nFields (Γ := Γ) (Λ := Λ) (σ := σ) cap)),
      f (tup [unary cap, unary i.val]) = tup ((cvqcPrivate1_lookupJobs M cap i).map CircuitTemplate.input) := by
  let arity := lookupArity M
  let wires (d : cvqcPrivate1_LookupRow Γ Λ σ) :=
    (NativeProgramInterpreter.lookupRowEmbedding _ arity d.2).trans (nativeStepLayout M d.1).lookup
  let n := fun a : Fin 2 → ℕ => cvqcPrivate1_nFields (Γ := Γ) (Λ := Λ) (σ := σ) (a 0)
  let value := fun (j : Fin (NativeProgramInterpreter.width 1 1 arity)) a =>
    n a + NativeProgramInterpreter.lookupRowWire (n a) arity (a 1) j.val
  have hCap : HasProgram (fun a : Fin 2 → ℕ => a 0) := argument 0
  have hI : HasProgram (fun a : Fin 2 → ℕ => a 1) := argument 1
  have hn : HasProgram n := fieldCount_hasProgram hCap
  have hValue : ∀ j, HasProgram (value j) := by
    intro j
    simp only [value, NativeProgramInterpreter.lookupRowWire]
    by_cases h0 : j.val = 0
    · simp only [if_pos h0]
      exact add hn hI
    · simp only [if_neg h0]
      by_cases hj : j.val < 1 + arity
      · simp only [if_pos hj]
        exact add hn (add (add hn (mul hI (constant _))) (constant _))
      · simp only [if_neg hj]
        exact add hn (add (add hn (mul hn (constant _))) (constant _))
  let templates (i : Fin (tableClassCount M)) :=
    let c := (tableClassIndex M).symm i
    (NativeParallelLookup.lookupCodes (classBitTable M c.1 c.2)).map NativeProgramInterpreter.lookupRowTemplate
  obtain ⟨f, hf, hSpec⟩ := NativeTemplateStream.jobs_polytime (cvqcPrivate1_rowArgs (Γ := Γ) (Λ := Λ) (σ := σ))
    wires value hValue (fun _ _ => rfl) templates (tableClassNumber_hasProgram M hCap hI)
    (fun d => tableClassNumber_bound M d.1 d.2)
  refine ⟨f, hf, fun cap i => ?_⟩
  have h := hSpec ⟨cap, i⟩
  change f (tup [unary cap, unary i.val]) = _ at h
  unfold cvqcPrivate1_lookupJobs
  rw [bitTable_eq_classNumber M cap i]
  exact h

private theorem cvqcPrivate1_gatherSizeInput_polytime {size : (Fin 1 → ℕ) → ℕ} (hSize : HasProgram size) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ cap, f (unary cap) = tup [unary cap, unary (size ![cap])] := by
  obtain ⟨n, hn, hnSpec⟩ := hSize
  let count := n ∘ selfDelim
  have hCount : PolyTimeComputable count := hn.comp StringTransducers.selfDelim_polytime
  have hIdEq : StringTransducers.rewriteBits [] [] (fun b => [b]) = id := by
    funext w
    simp [StringTransducers.rewriteBits]
  have hId : PolyTimeComputable id := hIdEq ▸ StringTransducers.rewriteBits_polytime ..
  refine ⟨fun w => tup [id w, count w], hId.tup2 hCount, fun cap => ?_⟩
  have hInput : input ![cap] = selfDelim (unary cap) := by simp [input, tup, List.ofFn_succ]
  change tup [unary cap, n (selfDelim (unary cap))] = _
  rw [← hInput, hnSpec]

theorem familyRows_polytime {width : ℕ → ℕ} {count : ℕ → ℕ}
    (hCount : HasProgram (fun a : Fin 1 → ℕ => count (a 0)))
    (jobs : ∀ cap, Fin (count cap) → List (CircuitTemplate (width cap)))
    (hRow : ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ cap i, f (tup [unary cap, unary i.val]) =
      tup ((jobs cap i).map CircuitTemplate.input)) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ cap,
      f (unary cap) = tup (((List.finRange (count cap)).flatMap (jobs cap)).map CircuitTemplate.input) := by
  obtain ⟨row, hRow, hSpec⟩ := hRow
  obtain ⟨emit, hEmit, hEmitted⟩ := NativeTemplateStream.indexedRows_polytime hRow
  obtain ⟨size, hSize, hSizeSpec⟩ := cvqcPrivate1_gatherSizeInput_polytime hCount
  refine ⟨emit ∘ size, hEmit.comp hSize, fun cap => ?_⟩
  change emit (size (unary cap)) = _
  rw [hSizeSpec, hEmitted, ← TicketRows.finRange_values, List.flatMap_map, List.map_flatMap, tup, List.flatMap_assoc]
  apply List.flatMap_congr
  intro i hi
  exact hSpec cap i

/-- Exact fixed-template stream for the truth table stage of a bounded native transition. -/
theorem lookupJobs_polytime (M : Λ → Stmt Γ Λ σ) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ cap,
      f (unary cap) = tup (((List.finRange (cvqcPrivate1_nFields (Γ := Γ) (Λ := Λ) (σ := σ) cap)).flatMap
        (cvqcPrivate1_lookupJobs M cap)).map CircuitTemplate.input) :=
  familyRows_polytime (fieldCount_hasProgram (argument 0)) (cvqcPrivate1_lookupJobs M) (cvqcPrivate1_lookupJobRow_polytime M)

private abbrev cvqcPrivate1_GatherRow (M : Λ → Stmt Γ Λ σ) :=
  Σ cap : ℕ, Fin (cvqcPrivate1_nFields (Γ := Γ) (Λ := Λ) (σ := σ) cap * lookupArity M)

private def cvqcPrivate1_gatherWires (M : Λ → Stmt Γ Λ σ) (d : cvqcPrivate1_GatherRow M) : Fin 2 ↪ Fin (nativeStepWidth M d.1) :=
  let L := (nativeStepLayout M d.1).gather
  let s := (L.route d.2).getD ⟨0, by
    have hi := d.2.isLt
    apply Nat.pos_of_ne_zero
    intro hz
    change d.2.val < fieldCount Γ Λ σ d.1 * lookupArity M at hi
    rw [hz, Nat.zero_mul] at hi
    exact Nat.not_lt_zero _ hi⟩
  NativeWireGather.pairEmbedding (L.input s) (L.output d.2) (L.disjoint s d.2)

private def cvqcPrivate1_gatherJobs (M : Λ → Stmt Γ Λ σ) (cap : ℕ)
    (s : Fin (cvqcPrivate1_nFields (Γ := Γ) (Λ := Λ) (σ := σ) cap * lookupArity M)) :
    List (CircuitTemplate (nativeStepWidth M cap)) :=
  NativeTemplateStream.jobs (cvqcPrivate1_gatherWires M ⟨cap, s⟩)
    (if ((nativeStepLayout M cap).gather.route s).isSome then [NativeWireGather.copyTemplate] else [])

private def cvqcPrivate1_gatherClass (M : Λ → Stmt Γ Λ σ) (cap slot : ℕ) : ℕ :=
  let i := slot / lookupArity M
  let j := slot % lookupArity M
  if j < fieldHeader Λ σ then 1 else if routePosition M i j < cap then 1 else 0

private def cvqcPrivate1_gatherInputNumber (M : Λ → Stmt Γ Λ σ) (cap slot : ℕ) : ℕ :=
  let i := slot / lookupArity M
  let j := slot % lookupArity M
  if j < fieldHeader Λ σ then j
  else
    let pos := routePosition M i j
    if pos < cap then kindNumber Γ Λ σ j + cellStride Γ * pos else 0

omit [DecidableEq K] in
private theorem cvqcPrivate1_gatherRoute_number (M : Λ → Stmt Γ Λ σ) (d : cvqcPrivate1_GatherRow M) :
    ((nativeStepLayout M d.1).gather.route d.2).map Fin.val =
      routeNumber M d.1 (d.2.val / lookupArity M) (d.2.val % lookupArity M) :=
  bitRoute_eq_number M d.1 (finProdFinEquiv.symm d.2).1 (finProdFinEquiv.symm d.2).2

omit [DecidableEq K] in
private theorem cvqcPrivate1_gatherClass_eq (M : Λ → Stmt Γ Λ σ) (d : cvqcPrivate1_GatherRow M) :
    cvqcPrivate1_gatherClass M d.1 d.2.val = if ((nativeStepLayout M d.1).gather.route d.2).isSome then 1 else 0 := by
  have ho : ((nativeStepLayout M d.1).gather.route d.2).isSome =
      (((nativeStepLayout M d.1).gather.route d.2).map Fin.val).isSome := Option.isSome_map.symm
  rw [ho, cvqcPrivate1_gatherRoute_number]
  by_cases hj : d.2.val % lookupArity M < fieldHeader Λ σ
  · simp [cvqcPrivate1_gatherClass, routeNumber, hj]
  · by_cases hp : routePosition M (d.2.val / lookupArity M) (d.2.val % lookupArity M) < d.1 <;>
      simp [cvqcPrivate1_gatherClass, routeNumber, hj, hp]

omit [DecidableEq K] in
private theorem cvqcPrivate1_gatherOutput_number (M : Λ → Stmt Γ Λ σ) (d : cvqcPrivate1_GatherRow M) :
    ((nativeStepLayout M d.1).gather.output d.2).val =
      cvqcPrivate1_nFields (Γ := Γ) (Λ := Λ) (σ := σ) d.1 + cvqcPrivate1_nFields (Γ := Γ) (Λ := Λ) (σ := σ) d.1 + d.2.val := by
  let n := cvqcPrivate1_nFields (Γ := Γ) (Λ := Λ) (σ := σ) d.1
  let r : Fin n × Fin (lookupArity M) := finProdFinEquiv.symm d.2
  have h := congrArg Fin.val (finProdFinEquiv.apply_symm_apply d.2)
  change r.2.val + lookupArity M * r.1.val = d.2.val at h
  change n + (n + r.1.val * lookupArity M + r.2.val) = n + n + d.2.val
  rw [Nat.mul_comm r.1.val]
  omega

omit [DecidableEq K] in
private theorem cvqcPrivate1_gatherWires_number (M : Λ → Stmt Γ Λ σ) (d : cvqcPrivate1_GatherRow M) (j : Fin 2) :
    (cvqcPrivate1_gatherWires M d j).val =
      if j = 0 then cvqcPrivate1_gatherInputNumber M d.1 d.2.val
      else cvqcPrivate1_nFields (Γ := Γ) (Λ := Λ) (σ := σ) d.1 + cvqcPrivate1_nFields (Γ := Γ) (Λ := Λ) (σ := σ) d.1 + d.2.val := by
  by_cases hZero : j = 0
  · rw [if_pos hZero]
    subst j
    let r := (nativeStepLayout M d.1).gather.route d.2
    have hGet (s : Fin (cvqcPrivate1_nFields (Γ := Γ) (Λ := Λ) (σ := σ) d.1)) (hs : s.val = 0) :
        (r.getD s).val = (r.map Fin.val).getD 0 := by cases r <;> simp [hs]
    have hVal : (cvqcPrivate1_gatherWires M d 0).val = (r.map Fin.val).getD 0 := hGet _ rfl
    rw [hVal, cvqcPrivate1_gatherRoute_number]
    by_cases hj : d.2.val % lookupArity M < fieldHeader Λ σ
    · simp [routeNumber, cvqcPrivate1_gatherInputNumber, hj]
    · by_cases hp : routePosition M (d.2.val / lookupArity M) (d.2.val % lookupArity M) < d.1 <;>
        simp [routeNumber, cvqcPrivate1_gatherInputNumber, hj, hp]
  · rw [if_neg hZero, ← cvqcPrivate1_gatherOutput_number M d]
    change (if j = 0 then _ else (nativeStepLayout M d.1).gather.output d.2).val = _
    rw [if_neg hZero]

omit [DecidableEq K] in
private theorem cvqcPrivate1_gatherJobRow_polytime (M : Λ → Stmt Γ Λ σ) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ cap
      (s : Fin (cvqcPrivate1_nFields (Γ := Γ) (Λ := Λ) (σ := σ) cap * lookupArity M)),
      f (tup [unary cap, unary s.val]) = tup ((cvqcPrivate1_gatherJobs M cap s).map CircuitTemplate.input) := by
  let D := cvqcPrivate1_GatherRow M
  let args (d : D) : Fin 2 → ℕ := ![d.1, d.2.val]
  let n (a : Fin 2 → ℕ) := cvqcPrivate1_nFields (Γ := Γ) (Λ := Λ) (σ := σ) (a 0)
  let value (j : Fin 2) (a : Fin 2 → ℕ) :=
    if j = 0 then cvqcPrivate1_gatherInputNumber M (a 0) (a 1) else n a + n a + a 1
  have hCap : HasProgram (fun a : Fin 2 → ℕ => a 0) := argument 0
  have hSlot : HasProgram (fun a : Fin 2 → ℕ => a 1) := argument 1
  have hn : HasProgram n := fieldCount_hasProgram hCap
  have hi := UnaryFixedDivision.div hSlot (lookupArity M)
  have hj := UnaryFixedDivision.mod hSlot (lookupArity M)
  have hpos := routePosition_hasProgram M hi hj
  have hValue : ∀ j, HasProgram (value j) := by
    intro j
    by_cases hz : j = 0
    · simp only [value, if_pos hz]
      exact ifLt hj (constant _) hj
        (ifLt hpos hCap (add (kindNumber_hasProgram hj) (mul (constant _) hpos)) (constant 0))
    · simp only [value, if_neg hz]
      exact add (add hn hn) hSlot
  have hClass : HasProgram (fun a => cvqcPrivate1_gatherClass M (a 0) (a 1)) :=
    ifLt hj (constant _) (constant 1) (ifLt hpos hCap (constant 1) (constant 0))
  have hBound (d : D) : cvqcPrivate1_gatherClass M (args d 0) (args d 1) < 2 := by
    change cvqcPrivate1_gatherClass M d.1 d.2.val < 2
    rw [cvqcPrivate1_gatherClass_eq]
    split <;> omega
  let table (i : Fin 2) : List (Layered 2) := if i.val = 0 then [] else [NativeWireGather.copyTemplate]
  obtain ⟨f, hf, hs⟩ := NativeTemplateStream.jobs_polytime args (cvqcPrivate1_gatherWires M) value hValue
    (fun d j => (cvqcPrivate1_gatherWires_number M d j).symm) table hClass hBound
  refine ⟨f, hf, fun cap s => ?_⟩
  have h := hs ⟨cap, s⟩
  change f (tup [unary cap, unary s.val]) =
    tup ((NativeTemplateStream.jobs (cvqcPrivate1_gatherWires M ⟨cap, s⟩)
      (table ⟨cvqcPrivate1_gatherClass M cap s.val, _⟩)).map CircuitTemplate.input) at h
  rw [cvqcPrivate1_gatherJobs, h]
  congr 3
  change (if cvqcPrivate1_gatherClass M cap s.val = 0 then [] else [NativeWireGather.copyTemplate]) = _
  rw [cvqcPrivate1_gatherClass_eq M ⟨cap, s⟩]
  split <;> simp_all

omit [DecidableEq K] in
private theorem cvqcPrivate1_gatherJobs_polytime (M : Λ → Stmt Γ Λ σ) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ cap,
      f (unary cap) = tup (((List.finRange (cvqcPrivate1_nFields (Γ := Γ) (Λ := Λ) (σ := σ) cap * lookupArity M)).flatMap
        (cvqcPrivate1_gatherJobs M cap)).map CircuitTemplate.input) := by
  let count := fun cap => cvqcPrivate1_nFields (Γ := Γ) (Λ := Λ) (σ := σ) cap * lookupArity M
  have hCount : HasProgram (fun a : Fin 1 → ℕ => count (a 0)) :=
    mul (fieldCount_hasProgram (Γ := Γ) (Λ := Λ) (σ := σ) (argument 0)) (constant (lookupArity M))
  exact familyRows_polytime (width := nativeStepWidth M) (count := count) hCount
    (cvqcPrivate1_gatherJobs M) (cvqcPrivate1_gatherJobRow_polytime M)

private theorem cvqcPrivate1_embedCircuit_comp {a b c : ℕ} (e : Fin a ↪ Fin b) (f : Fin b ↪ Fin c) (v : Layered a) :
    Steane.embedCircuit f (Steane.embedCircuit e v) = Steane.embedCircuit (e.trans f) v := by
  simp only [Steane.embedCircuit, List.map_map, Function.comp_def]
  apply List.map_congr_left
  intro layer _
  apply List.map_congr_left
  intro instr _
  cases instr <;> rfl

private theorem cvqcPrivate1_embedCircuit_flatMap {n m : ℕ} {α : Type} (e : Fin n ↪ Fin m)
    (xs : List α) (f : α → Layered n) :
    Steane.embedCircuit e (xs.flatMap f) = xs.flatMap (fun i => Steane.embedCircuit e (f i)) := by
  exact List.map_flatMap

theorem parallelJobs_eq_circuit {m n bits : ℕ}
    (e : Fin (NativeProgramInterpreter.width n n bits) ↪ Fin m)
    (f : Fin n → (Fin bits → Bool) → Bool) :
    ((List.finRange n).flatMap (fun i => NativeTemplateStream.jobs
      ((NativeProgramInterpreter.lookupRowEmbedding n bits i).trans e)
      ((NativeParallelLookup.lookupCodes (f i)).map NativeProgramInterpreter.lookupRowTemplate))).flatMap
      CircuitTemplate.instantiated = Steane.embedCircuit e (NativeParallelLookup.circuit f) := by
  rw [NativeParallelLookup.circuit_eq_templates, cvqcPrivate1_embedCircuit_flatMap, List.flatMap_assoc]
  apply List.flatMap_congr
  intro i hi
  rw [cvqcPrivate1_embedCircuit_flatMap]
  simp only [NativeTemplateStream.jobs, List.map_map, List.flatMap_map, Function.comp_def,
    CircuitTemplate.instantiated]
  apply List.flatMap_congr
  intro code hCode
  exact (cvqcPrivate1_embedCircuit_comp (NativeProgramInterpreter.lookupRowEmbedding n bits i) e
    (NativeProgramInterpreter.lookupRowTemplate code)).symm

private theorem cvqcPrivate1_lookupJobs_eq_circuit (M : Λ → Stmt Γ Λ σ) (cap : ℕ) :
    ((List.finRange (cvqcPrivate1_nFields (Γ := Γ) (Λ := Λ) (σ := σ) cap)).flatMap (cvqcPrivate1_lookupJobs M cap)).flatMap
      CircuitTemplate.instantiated =
      Steane.embedCircuit (nativeStepLayout M cap).lookup (NativeParallelLookup.circuit (bitTable M cap)) :=
  parallelJobs_eq_circuit (nativeStepLayout M cap).lookup (bitTable M cap)

omit [DecidableEq K] in
private theorem cvqcPrivate1_gatherJobs_eq_circuit (M : Λ → Stmt Γ Λ σ) (cap : ℕ) :
    ((List.finRange (cvqcPrivate1_nFields (Γ := Γ) (Λ := Λ) (σ := σ) cap * lookupArity M)).flatMap
        (cvqcPrivate1_gatherJobs M cap)).flatMap CircuitTemplate.instantiated =
      NativeWireGather.circuit (nativeStepLayout M cap).gather := by
  rw [NativeWireGather.circuit_eq_templates, List.flatMap_assoc]
  apply List.flatMap_congr
  intro s hs
  unfold cvqcPrivate1_gatherJobs NativeTemplateStream.jobs
  cases h : (nativeStepLayout M cap).gather.route s <;>
    simp [h, CircuitTemplate.instantiated, cvqcPrivate1_gatherWires, NativeWireGather.copyTemplate_embed]

/-- The existing bounded native transition circuit is uniformly serializable. -/
theorem nativeStep_polytime (M : Λ → Stmt Γ Λ σ) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ cap,
      f (unary cap) = encCirc (singletonLayers (nativeStep M cap)) := by
  obtain ⟨g, hg, hGather⟩ := cvqcPrivate1_gatherJobs_polytime M
  obtain ⟨l, hl, hLookup⟩ := lookupJobs_polytime M
  obtain ⟨build, hBuild, hSpec⟩ := instantiateCircuitTemplates_polytime
  refine ⟨build ∘ (fun w => g w ++ l w ++ g w), hBuild.comp ((hg.append hl).append hg), fun cap => ?_⟩
  let a := (List.finRange (cvqcPrivate1_nFields (Γ := Γ) (Λ := Λ) (σ := σ) cap * lookupArity M)).flatMap (cvqcPrivate1_gatherJobs M cap)
  let b := (List.finRange (cvqcPrivate1_nFields (Γ := Γ) (Λ := Λ) (σ := σ) cap)).flatMap (cvqcPrivate1_lookupJobs M cap)
  dsimp only [Function.comp_apply]
  rw [hGather, hLookup]
  have hTuple : tup (a.map CircuitTemplate.input) ++ tup (b.map CircuitTemplate.input) ++
      tup (a.map CircuitTemplate.input) = tup ((a ++ b ++ a).map CircuitTemplate.input) := by
    simp only [List.map_append, tup, List.flatMap_append]
  change build (tup (a.map CircuitTemplate.input) ++ tup (b.map CircuitTemplate.input) ++
    tup (a.map CircuitTemplate.input)) = _
  rw [hTuple, hSpec]
  change encCirc (singletonLayers ((a ++ b ++ a).flatMap CircuitTemplate.instantiated)) = _
  rw [List.flatMap_append, List.flatMap_append, cvqcPrivate1_gatherJobs_eq_circuit, cvqcPrivate1_lookupJobs_eq_circuit]
  rfl

end

end QSampVerif.BoundedStackExecution

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_BoundedStackHistorySerialization


set_option autoImplicit false

namespace QSampVerif.BoundedStackExecution

open Turing.TM2 QAlgorithms.Complexity
open NativeRoundSerializer UnaryTupleArithmetic

noncomputable section

variable {K Λ σ : Type} {Γ : K → Type}
variable [DecidableEq K] [Fintype K] [Fintype Λ] [Fintype σ] [∀ k, Fintype (Γ k)]

private abbrev cvqcPrivate2_count (cap : ℕ) := fieldCount Γ Λ σ cap

omit [DecidableEq K] in
theorem nativeStepWidth_hasProgram {k : ℕ} (M : Λ → Stmt Γ Λ σ)
    {cap : (Fin k → ℕ) → ℕ} (hCap : HasProgram cap) :
    HasProgram (fun a => nativeStepWidth M (cap a)) := by
  let n := fun a => fieldCount Γ Λ σ (cap a)
  have hn : HasProgram n := fieldCount_hasProgram hCap
  exact add hn (add (add (add hn (mul hn (constant (lookupArity M)))) (constant (lookupArity M))) (constant 5))

private abbrev cvqcPrivate2_TimeSlot := Σ cap : ℕ, Σ t : ℕ, Fin t

private def cvqcPrivate2_stageArgs (d : cvqcPrivate2_TimeSlot) : Fin 3 → ℕ := ![d.1, d.2.1, d.2.2.val]

private theorem cvqcPrivate2_snoc_pair (a b c : ℕ) : Fin.snoc (![a, b] : Fin 2 → ℕ) c = ![a, b, c] := by
  funext i
  fin_cases i <;> rfl

omit [DecidableEq K] in
private theorem cvqcPrivate2_advanceCopy_polytime (M : Λ → Stmt Γ Λ σ) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ cap t (i : Fin t),
      f (input ![cap, t, i.val]) =
        encCirc (singletonLayers (NativeWireGather.circuit (advanceGather M cap t i))) := by
  let L (d : cvqcPrivate2_TimeSlot) := advanceGather M d.1 d.2.1 d.2.2
  let wires (d : cvqcPrivate2_TimeSlot) (j : Fin (cvqcPrivate2_count (Γ := Γ) (Λ := Λ) (σ := σ) d.1)) :=
    NativeWireGather.pairEmbedding ((L d).input j) ((L d).output j) ((L d).disjoint j j)
  let n (a : Fin 4 → ℕ) := cvqcPrivate2_count (Γ := Γ) (Λ := Λ) (σ := σ) (a 0)
  let w (a : Fin 4 → ℕ) := nativeStepWidth M (a 0)
  let value (b : Fin 2) (a : Fin 4 → ℕ) :=
    if b = 0 then n a + a 3 + w a * a 2 else a 3 + w a * (a 2 + 1)
  have hn : HasProgram n := fieldCount_hasProgram (argument 0)
  have hw : HasProgram w := nativeStepWidth_hasProgram M (argument 0)
  have hValue (b : Fin 2) : HasProgram (value b) := by
    by_cases hb : b = 0
    · simp only [value, if_pos hb]
      exact add (add hn (argument 3)) (mul hw (argument 2))
    · simp only [value, if_neg hb]
      exact add (argument 3) (mul hw (add (argument 2) (constant 1)))
  have he (d : cvqcPrivate2_TimeSlot) (j : Fin (cvqcPrivate2_count (Γ := Γ) (Λ := Λ) (σ := σ) d.1)) (b : Fin 2) :
      value b (Fin.snoc (cvqcPrivate2_stageArgs d) j.val) = (wires d j b).val := by
    have h0 : Fin.snoc (α := fun _ : Fin 4 => ℕ) (cvqcPrivate2_stageArgs d) j.val 0 = d.1 := rfl
    have h2 : Fin.snoc (α := fun _ : Fin 4 => ℕ) (cvqcPrivate2_stageArgs d) j.val 2 = d.2.2.val := rfl
    have h3 : Fin.snoc (α := fun _ : Fin 4 => ℕ) (cvqcPrivate2_stageArgs d) j.val 3 = j.val := rfl
    by_cases hb : b = 0
    · subst b
      simp only [value, if_pos rfl, n, w, h0, h2, h3]
      rfl
    · simp only [value, if_neg hb, w, h0, h2, h3]
      change _ = (if b = 0 then (L d).input j else (L d).output j).val
      rw [if_neg hb]
      rfl
  let nRows (a : Fin 3 → ℕ) := cvqcPrivate2_count (Γ := Γ) (Λ := Λ) (σ := σ) (a 0)
  have hRows : HasProgram nRows := fieldCount_hasProgram (argument 0)
  obtain ⟨f, hf, hs⟩ := NativeCopySerialization.circuit_polytime cvqcPrivate2_stageArgs hRows wires value hValue he
  refine ⟨f, hf, fun cap t i => ?_⟩
  have ho := hs ⟨cap, t, i⟩
  change f (input ![cap, t, i.val]) = _ at ho
  rw [ho]
  have h := NativeCopySerialization.circuit_eq_gather (L ⟨cap, t, i⟩) (fun _ => rfl)
  change NativeCopySerialization.circuit (wires ⟨cap, t, i⟩) =
    NativeWireGather.circuit (advanceGather M cap t i) at h
  exact congrArg (fun v => encCirc (singletonLayers v)) h

private theorem cvqcPrivate2_flatten_singletonLayers {n : ℕ} (c : Layered n) :
    (singletonLayers c).flatten = c.flatten := by
  simpa only [singletonLayers, List.flatMap] using List.flatMap_singleton' c.flatten

private theorem cvqcPrivate2_flatten_embedCircuit {n m : ℕ} (e : Fin n ↪ Fin m) (c : Layered n) :
    (Steane.embedCircuit e c).flatten = c.flatten.map (Steane.embedInstr e) := by
  rw [Steane.embedCircuit, List.map_flatten]

private theorem cvqcPrivate2_serialize_step_shift (M : Λ → Stmt Γ Λ σ) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ cap t (i : Fin t),
      f (input ![cap, t, i.val]) =
        encCirc (singletonLayers (Steane.embedCircuit (historyBox M cap t i.castSucc) (nativeStep M cap))) := by
  obtain ⟨step, hStep, hs⟩ := nativeStep_polytime M
  obtain ⟨offset, hOffset, ho⟩ := offsetCircuit_polytime
  obtain ⟨extract, hExtract, hx⟩ := argument (k := 3) 0
  have hShift := mul (nativeStepWidth_hasProgram M (argument (k := 3) 0)) (argument (k := 3) 2)
  obtain ⟨shift, hShift, hBase⟩ := hShift
  refine ⟨offset ∘ (fun w => tup [shift w, step (extract w)]),
    hOffset.comp (hShift.tup2 (hStep.comp hExtract)), fun cap t i => ?_⟩
  change offset (tup [shift (input ![cap, t, i.val]), step (extract (input ![cap, t, i.val]))]) = _
  rw [hBase, hx, hs]
  let base := nativeStepWidth M cap * i.val
  have hb : base + nativeStepWidth M cap ≤ historyWidth M cap t := by
    dsimp [base]
    rw [← Nat.mul_succ, Nat.mul_comm (nativeStepWidth M cap) (i.val + 1)]
    exact Nat.mul_le_mul_right _ (by omega)
  have he : wireOffset base hb = historyBox M cap t i.castSucc := by
    apply Function.Embedding.ext
    intro j
    apply Fin.ext
    change base + j.val = j.val + base
    omega
  change offset (tup [unary base, encCirc (singletonLayers (nativeStep M cap))]) = _
  rw [ho _ _ base hb, he]
  apply congrArg encCirc
  change ((Steane.embedCircuit (historyBox M cap t i.castSucc) (singletonLayers (nativeStep M cap))).flatten.map
    (fun g => [g])) =
    (Steane.embedCircuit (historyBox M cap t i.castSucc) (nativeStep M cap)).flatten.map (fun g => [g])
  rw [cvqcPrivate2_flatten_embedCircuit, cvqcPrivate2_flatten_singletonLayers, ← cvqcPrivate2_flatten_embedCircuit]

private def cvqcPrivate2_stageParts (M : Λ → Stmt Γ Λ σ) (cap t : ℕ) (i : Fin t) : List (Layered (historyWidth M cap t)) :=
  [singletonLayers (Steane.embedCircuit (historyBox M cap t i.castSucc) (nativeStep M cap)),
   singletonLayers (NativeWireGather.circuit (advanceGather M cap t i))]

/-- Generate the bounded native history by serializing every transition in
its own workspace and copying its output into the next slot. -/
theorem historyCircuit_polytime (M : Λ → Stmt Γ Λ σ) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ cap t,
      f (input ![cap, t]) = encCirc (singletonLayers (historyCircuit M cap t)) := by
  obtain ⟨step, hStep, hs⟩ := cvqcPrivate2_serialize_step_shift M
  obtain ⟨copy, hCopy, hc⟩ := cvqcPrivate2_advanceCopy_polytime M
  obtain ⟨stages, hStages, hAll⟩ := NativeTemplateStream.indexedTupleRows_polytime
    (hStep.tup2 hCopy) (argument (k := 2) 1)
  obtain ⟨join, hJoin, hj⟩ := joinCircuitCodes_polytime
  refine ⟨join ∘ stages, hJoin.comp hStages, fun cap t => ?_⟩
  have hCode : stages (input ![cap, t]) =
      tup (((List.finRange t).flatMap (cvqcPrivate2_stageParts M cap t)).map encCirc) := by
    rw [hAll]
    change (List.range t).flatMap _ = _
    rw [← TicketRows.finRange_values, List.flatMap_map, List.map_flatMap, tup, List.flatMap_assoc]
    apply List.flatMap_congr
    intro i hi
    rw [cvqcPrivate2_snoc_pair, hs cap t i, hc cap t i]
    rfl
  change join (stages (input ![cap, t])) = _
  rw [hCode, hj, historyCircuit_eq_stages]
  have hFlat (slots : List (Fin t)) : (slots.flatMap (cvqcPrivate2_stageParts M cap t)).flatten.flatten =
      (slots.flatMap (historyStage M cap t)).flatten := by
    induction slots with
    | nil => rfl
    | cons i is ih =>
      simp only [List.flatMap_cons, List.flatten_append, cvqcPrivate2_stageParts, List.flatten_cons, List.flatten_nil,
        List.append_nil, cvqcPrivate2_flatten_singletonLayers, historyStage, ih]
  simp only [singletonLayers, hFlat]

end

end QSampVerif.BoundedStackExecution

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_UniformRealCompiler


set_option autoImplicit false

namespace QSampVerif.RealCompilerLayout

open QAlgorithms.Complexity

private theorem cvqcPrivate3_encode_records {n : ℕ} (bits : ℕ) (tWord : List (RealInstr (width bits)))
    (word : List (Instr n)) (f : Str → Str)
    (hGate : ∀ g : Instr n,
      f (SourceGateCompiler.request bits (PhysicalEmitter.encodeWord tWord) g) =
        PhysicalEmitter.encodeWord (compileRealInstr bits tWord g)) :
    (word.map (SourceGateCompiler.request bits (PhysicalEmitter.encodeWord tWord))).flatMap f =
      PhysicalEmitter.encodeWord (compileRealCircuit bits tWord word) := by
  induction word with
  | nil => rfl
  | cons g gs ih =>
    rw [List.map_cons, List.flatMap_cons, hGate g, ih]
    simp only [compileRealCircuit, PhysicalEmitter.encodeWord, List.flatMap_cons, List.flatMap_append]

/-- The exact H/CCZ compiler serializes an arbitrary target word in polynomial time.
The register width, precision, target instructions, and local T word all come from
one published verifier input. -/
theorem compiledTargetWord_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ (lam : ℕ) (C : TargetCircuit),
      f (commonInput lam C) = PhysicalEmitter.encodeWord (compiledTargetWord lam C) := by
  obtain ⟨header, hHeader, hh⟩ := SourceGateCompiler.header_polytime
  obtain ⟨records, hRecords, hr⟩ := SourceGateRecords.normalizedCommonInput_polytime
  obtain ⟨join, hJoin, hj⟩ := TupleSharedHeader.prependHeader_polytime
  obtain ⟨gate, hGate, hg⟩ := SourceGateCompiler.compileGate_polytime
  obtain ⟨map, hMap, hm⟩ := StackMachineComposition.TupleMap.map_polytime hGate
  let input (w : Str) := selfDelim (header w) ++ records w
  have hInput : PolyTimeComputable input := (StringTransducers.selfDelim_polytime.comp hHeader).append hRecords
  refine ⟨map ∘ (join ∘ input), hMap.comp (hJoin.comp hInput), fun lam C => ?_⟩
  let b := targetTicketBits lam C
  let t := amplifiedTWord b
  change map (join (selfDelim (header (commonInput lam C)) ++ records (commonInput lam C))) = _
  rw [hh, hr, hj, hm, List.map_map]
  change (C.circ.flatten.map (SourceGateCompiler.request b (PhysicalEmitter.encodeWord t))).flatMap gate = _
  exact cvqcPrivate3_encode_records b t C.circ.flatten gate (hg C.n b t)

/-- The verified realification is a uniform polynomial-time transformation between
published target descriptions, including the native gate field and original readout. -/
theorem compiledTargetCircuit_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ (lam : ℕ) (C : TargetCircuit),
      f (commonInput lam C) = (compiledTargetCircuit lam C).encode :=
  TicketPrecisionEmitter.compiledTargetCode_polytime_ofRealCode compiledTargetWord_polytime

end QSampVerif.RealCompilerLayout

end


