-- Prove2me | Definitions.hex_f6.hex_74.Def_CVQC_QuantumCircuits_f53b2eb1b3
-- name    : CVQC_QuantumCircuits_f53b2eb1b3
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-16T21:28:14.045658+00:00
-- url     : https://prove2.me/theorems/f6743678-72f0-5a6e-bc6a-4b53657681fb
-- title:
--   Routed native serialization, interference, and difference packets
-- statement:
--   - **Routed Serialization.** A fixed-arity native routed lookup parameterized by a unary capacity.
--   - **Circuit Interference.** A native circuit tests one quarter of the squared difference between two native circuit actions, with the same length of workspace for both choices.
--   - **Difference Packet.** Evaluate the squared difference of two native continuations after the same physical first response, with its report copied into an unobserved reference.
--   - **Compiled Native Switching.** The two question comparisons and the recorded matching error control the concrete parity insertion on the target question.
--
--   The corresponding formal source files are [Lem_QSampVerif_NativeRoutedSerialization](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeRoutedSerialization.lean), [Lem_QSampVerif_NativeCircuitInterference](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeCircuitInterference.lean), [Lem_QSampVerif_NativeDifferencePacket](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeDifferencePacket.lean), [Lem_QSampVerif_CompiledNativeSwitching](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CompiledNativeSwitching.lean), [Lem_QSampVerif_NativeFiniteChoice](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeFiniteChoice.lean), [Lem_QSampVerif_NativeFiniteInput](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeFiniteInput.lean), [Lem_QSampVerif_NativeGroupDilation](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeGroupDilation.lean), [Lem_QSampVerif_NativeLinearCombination](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeLinearCombination.lean), [Lem_QSampVerif_NativeBlankRegister](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeBlankRegister.lean), [Lem_QSampVerif_NativeLinearCombinationFlag](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeLinearCombinationFlag.lean), [Lem_QSampVerif_NativeLinearCombinationPacket](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeLinearCombinationPacket.lean), [Lem_QSampVerif_DistillationOuterCSSNode](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_DistillationOuterCSSNode.lean), [Lem_QSampVerif_DistillationOuterRoot](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_DistillationOuterRoot.lean), [Lem_QSampVerif_DistillationOuterPaddedRoot](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_DistillationOuterPaddedRoot.lean), [Lem_QSampVerif_DistillationOperatorReplay](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_DistillationOperatorReplay.lean), [Lem_QSampVerif_FiniteProgramChoice](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_FiniteProgramChoice.lean), [Lem_QSampVerif_DistillationReplayBudget](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_DistillationReplayBudget.lean), [Lem_QSampVerif_UnaryTupleLookup](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_UnaryTupleLookup.lean), [Lem_QSampVerif_BrickworkEdgeStream](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_BrickworkEdgeStream.lean), [Lem_QSampVerif_PriorityCompare](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_PriorityCompare.lean), [Lem_QSampVerif_PriorityShuffleProgram](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_PriorityShuffleProgram.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeRoutedSerialization.lean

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

import Definitions.hex_35.hex_12.Def_CVQC_Compiler_ee39de7cc3
import Definitions.hex_7f.hex_42.Def_CVQC_QuantumCircuits_6fec1fad9e
import Definitions.hex_f7.hex_a6.Def_CVQC_Cryptography_3b64088586
import Definitions.hex_36.hex_98.Def_CVQC_ExistingTheory_62d82235d2
import Definitions.hex_2d.hex_51.Def_CVQC_QuantumCircuits_58b8138759
import Definitions.hex_11.hex_da.Def_CVQC_Compiler_9a003403a2
import Definitions.hex_60.hex_31.Def_CVQC_QuantumCircuits_0d10a08110
import Definitions.hex_8e.hex_06.Def_CVQC_QuantumCircuits_f14e465ba9
import Definitions.hex_01.hex_fc.Def_CVQC_QuantumCircuits_803603fc35
import Definitions.hex_26.hex_4d.Def_CVQC_StatePreparation_20e234b2c0
import Definitions.hex_0d.hex_28.Def_CVQC_QuantumCircuits_9e0cbfc7d6
import Mathlib.LinearAlgebra.Matrix.Permutation
import Definitions.hex_62.hex_17.Def_CVQC_QuantumCircuits_6d59aec5c0
import Definitions.hex_f4.hex_80.Def_CVQC_QuantumCircuits_406c54402f
import Definitions.hex_fb.hex_b0.Def_CVQC_QuantumCircuits_83948099e6


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeRoutedSerialization


set_option autoImplicit false
set_option maxHeartbeats 600000

namespace QSampVerif.NativeRoutedSerialization

open QAlgorithms.Complexity NativeRoundSerializer UnaryTupleArithmetic
open BoundedStackExecution (familyRows_polytime parallelJobs_eq_circuit)

noncomputable section

/-- A fixed-arity native routed lookup parameterized by a unary capacity. -/
structure Family (inputs outputs : ℕ → ℕ) (bits : ℕ) where
  route : ∀ cap, Fin (outputs cap) → Fin bits → Option (Fin (inputs cap))
  table : ∀ cap, Fin (outputs cap) → (Fin bits → Bool) → Bool

variable {inputs outputs : ℕ → ℕ} {bits : ℕ}

abbrev Family.width (_ : Family inputs outputs bits) (cap : ℕ) :=
  inputs cap + NativeProgramInterpreter.width (outputs cap) (outputs cap) bits

abbrev Family.layout (F : Family inputs outputs bits) (cap : ℕ) := NativeRoutedLookup.onBanks (F.route cap)

def Family.circuit (F : Family inputs outputs bits) (cap : ℕ) : Layered (F.width cap) :=
  NativeRoutedLookup.circuit (F.layout cap) (F.table cap)

private def cvqcPrivate1_lookupJobs (F : Family inputs outputs bits) (cap : ℕ) (o : Fin (outputs cap)) :
    List (CircuitTemplate (F.width cap)) :=
  NativeTemplateStream.jobs
    ((NativeProgramInterpreter.lookupRowEmbedding (outputs cap) bits o).trans (F.layout cap).lookup)
    ((NativeParallelLookup.lookupCodes (F.table cap o)).map NativeProgramInterpreter.lookupRowTemplate)

private theorem cvqcPrivate1_lookupRows_polytime (F : Family inputs outputs bits)
    (hIn : HasProgram (fun a : Fin 2 → ℕ => inputs (a 0)))
    (hOut : HasProgram (fun a : Fin 2 → ℕ => outputs (a 0)))
    {classes : ℕ} (table : Fin classes → (Fin bits → Bool) → Bool)
    (code : ℕ → ℕ → ℕ) (hCode : HasProgram (fun a : Fin 2 → ℕ => code (a 0) (a 1)))
    (hBound : ∀ cap (o : Fin (outputs cap)), code cap o.val < classes)
    (hTable : ∀ cap (o : Fin (outputs cap)), F.table cap o = table ⟨code cap o.val, hBound cap o⟩) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ cap o, f (tup [unary cap, unary o.val]) =
      tup ((cvqcPrivate1_lookupJobs F cap o).map CircuitTemplate.input) := by
  let D := Σ cap : ℕ, Fin (outputs cap)
  let arg (d : D) : Fin 2 → ℕ := ![d.1, d.2.val]
  let wires (d : D) :=
    (NativeProgramInterpreter.lookupRowEmbedding (outputs d.1) bits d.2).trans (F.layout d.1).lookup
  let value (j : Fin (NativeProgramInterpreter.width 1 1 bits)) (a : Fin 2 → ℕ) :=
    inputs (a 0) + NativeProgramInterpreter.lookupRowWire (outputs (a 0)) bits (a 1) j.val
  have ho : HasProgram (fun a : Fin 2 → ℕ => a 1) := argument 1
  have hValue (j : Fin (NativeProgramInterpreter.width 1 1 bits)) : HasProgram (value j) := by
    by_cases h0 : j.val = 0
    · simp only [value, NativeProgramInterpreter.lookupRowWire, if_pos h0]
      exact add hIn ho
    · simp only [value, NativeProgramInterpreter.lookupRowWire, if_neg h0]
      by_cases hj : j.val < 1 + bits
      · simp only [if_pos hj]
        exact add hIn (add (add hOut (mul ho (constant _))) (constant _))
      · simp only [if_neg hj]
        exact add hIn (add (add hOut (mul hOut (constant _))) (constant _))
  let templates (i : Fin classes) :=
    (NativeParallelLookup.lookupCodes (table i)).map NativeProgramInterpreter.lookupRowTemplate
  obtain ⟨f, hf, hs⟩ := NativeTemplateStream.jobs_polytime arg wires value hValue (fun _ _ => rfl)
    templates hCode (fun d => hBound d.1 d.2)
  refine ⟨f, hf, fun cap o => ?_⟩
  have he := hs ⟨cap, o⟩
  change f (tup [unary cap, unary o.val]) = _ at he
  unfold cvqcPrivate1_lookupJobs
  rw [hTable]
  exact he

private theorem cvqcPrivate1_gatherDestination (F : Family inputs outputs bits) (cap : ℕ)
    (j : Fin (outputs cap * bits)) :
    ((F.layout cap).gather.output j).val = inputs cap + outputs cap + j.val := by
  let pair : Fin (outputs cap) × Fin bits := finProdFinEquiv.symm j
  have hPair := congrArg Fin.val (finProdFinEquiv.apply_symm_apply j)
  change pair.2.val + bits * pair.1.val = j.val at hPair
  change inputs cap + (outputs cap + pair.1.val * bits + pair.2.val) = inputs cap + outputs cap + j.val
  rw [Nat.mul_comm pair.1.val]
  omega

private def cvqcPrivate1_gatherWirePlacement (F : Family inputs outputs bits) (cap : ℕ)
    (j : Fin (outputs cap * bits)) : Fin 2 ↪ Fin (F.width cap) :=
  let L := (F.layout cap).gather
  let zeroWire : Fin (F.width cap) := ⟨0, by
    change 0 < inputs cap + (outputs cap + outputs cap * bits + bits + 5)
    omega⟩
  let source := (L.route j).map L.input |>.getD zeroWire
  NativeWireGather.pairEmbedding source (L.output j) (by
    change ((L.route j).map L.input).getD zeroWire ≠ L.output j
    cases h : L.route j with
    | none =>
      have hout : outputs cap ≠ 0 := by
        intro hz
        have hlt := j.isLt
        have hw : outputs cap * bits = 0 := by simp [hz]
        omega
      simp only [h, Option.map_none, Option.getD_none]
      intro he
      have hVal := congrArg Fin.val he
      change 0 = ((F.layout cap).gather.output j).val at hVal
      rw [cvqcPrivate1_gatherDestination] at hVal
      omega
    | some i => simpa only [h, Option.map_some, Option.getD_some] using L.disjoint i j)

private def cvqcPrivate1_gatherJobs (F : Family inputs outputs bits) (cap : ℕ) (j : Fin (outputs cap * bits)) :
    List (CircuitTemplate (F.width cap)) :=
  NativeTemplateStream.jobs (cvqcPrivate1_gatherWirePlacement F cap j)
    (if ((F.layout cap).gather.route j).isSome then [NativeWireGather.copyTemplate] else [])

private theorem cvqcPrivate1_gatherRows_polytime (F : Family inputs outputs bits)
    (hIn : HasProgram (fun a : Fin 2 → ℕ => inputs (a 0)))
    (hOut : HasProgram (fun a : Fin 2 → ℕ => outputs (a 0)))
    (source enabled : ℕ → ℕ → ℕ)
    (hSource : HasProgram (fun a : Fin 2 → ℕ => source (a 0) (a 1)))
    (hEnabled : HasProgram (fun a : Fin 2 → ℕ => enabled (a 0) (a 1)))
    (hs : ∀ cap (j : Fin (outputs cap * bits)),
      source cap j.val = (((F.layout cap).gather.route j).map Fin.val).getD 0)
    (he : ∀ cap (j : Fin (outputs cap * bits)),
      enabled cap j.val = if ((F.layout cap).gather.route j).isSome then 1 else 0) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ cap j, f (tup [unary cap, unary j.val]) =
      tup ((cvqcPrivate1_gatherJobs F cap j).map CircuitTemplate.input) := by
  let D := Σ cap : ℕ, Fin (outputs cap * bits)
  let arg (d : D) : Fin 2 → ℕ := ![d.1, d.2.val]
  let wire (i : Fin 2) (a : Fin 2 → ℕ) :=
    if i = 0 then source (a 0) (a 1) else inputs (a 0) + outputs (a 0) + a 1
  have hWire (i : Fin 2) : HasProgram (wire i) := by
    by_cases h : i = 0
    · simpa only [wire, if_pos h] using hSource
    · simpa only [wire, if_neg h] using add (add hIn hOut) (argument 1)
  have hPlacement (d : D) (i : Fin 2) : wire i (arg d) = (cvqcPrivate1_gatherWirePlacement F d.1 d.2 i).val := by
    by_cases h : i = 0
    · subst i
      have hh := hs d.1 d.2
      change source d.1 d.2.val = _
      rw [hh]
      let r := (F.layout d.1).gather.route d.2
      change (r.map Fin.val).getD 0 =
        ((r.map (F.layout d.1).gather.input).getD ⟨0, by
          change 0 < inputs d.1 + (outputs d.1 + outputs d.1 * bits + bits + 5)
          omega⟩).val
      cases r <;> rfl
    · simp only [wire, if_neg h]
      change inputs d.1 + outputs d.1 + d.2.val = (if i = 0 then _ else (F.layout d.1).gather.output d.2).val
      rw [if_neg h, cvqcPrivate1_gatherDestination]
  let templates (i : Fin 2) : List (Layered 2) := if i.val = 0 then [] else [NativeWireGather.copyTemplate]
  have hBound (d : D) : enabled (arg d 0) (arg d 1) < 2 := by
    change enabled d.1 d.2.val < 2
    rw [he]
    split <;> omega
  obtain ⟨f, hf, h⟩ := NativeTemplateStream.jobs_polytime arg (fun d => cvqcPrivate1_gatherWirePlacement F d.1 d.2)
    wire hWire hPlacement templates hEnabled hBound
  refine ⟨f, hf, fun cap j => ?_⟩
  have hr := h ⟨cap, j⟩
  change f (tup [unary cap, unary j.val]) = _ at hr
  rw [hr, cvqcPrivate1_gatherJobs]
  congr 3
  change (if enabled cap j.val = 0 then [] else [NativeWireGather.copyTemplate]) = _
  rw [he]
  split <;> simp_all

private theorem cvqcPrivate1_lookupJobs_circuit (F : Family inputs outputs bits) (cap : ℕ) :
    ((List.finRange (outputs cap)).flatMap (cvqcPrivate1_lookupJobs F cap)).flatMap CircuitTemplate.instantiated =
      Steane.embedCircuit (F.layout cap).lookup (NativeParallelLookup.circuit (F.table cap)) :=
  parallelJobs_eq_circuit (F.layout cap).lookup (F.table cap)

private theorem cvqcPrivate1_gatherJobs_circuit (F : Family inputs outputs bits) (cap : ℕ) :
    ((List.finRange (outputs cap * bits)).flatMap (cvqcPrivate1_gatherJobs F cap)).flatMap CircuitTemplate.instantiated =
      NativeWireGather.circuit (F.layout cap).gather := by
  rw [NativeWireGather.circuit_eq_templates, List.flatMap_assoc]
  apply List.flatMap_congr
  intro j _
  unfold cvqcPrivate1_gatherJobs NativeTemplateStream.jobs
  cases he : (F.layout cap).gather.route j <;>
    simp [he, CircuitTemplate.instantiated, cvqcPrivate1_gatherWirePlacement, NativeWireGather.copyTemplate_embed]

/-- Serialize the actual routed lookup given polynomial-time arithmetic for
the wire dimensions, finite truth-table index, and optional gather addresses. -/
theorem Family.circuit_polytime (F : Family inputs outputs bits)
    (hIn : HasProgram (fun a : Fin 2 → ℕ => inputs (a 0)))
    (hOut : HasProgram (fun a : Fin 2 → ℕ => outputs (a 0)))
    (hCount : HasProgram (fun a : Fin 1 → ℕ => outputs (a 0)))
    {classes : ℕ} (table : Fin classes → (Fin bits → Bool) → Bool)
    (code : ℕ → ℕ → ℕ) (hCode : HasProgram (fun a : Fin 2 → ℕ => code (a 0) (a 1)))
    (hBound : ∀ cap (o : Fin (outputs cap)), code cap o.val < classes)
    (hTable : ∀ cap (o : Fin (outputs cap)), F.table cap o = table ⟨code cap o.val, hBound cap o⟩)
    (source enabled : ℕ → ℕ → ℕ)
    (hSource : HasProgram (fun a : Fin 2 → ℕ => source (a 0) (a 1)))
    (hEnabled : HasProgram (fun a : Fin 2 → ℕ => enabled (a 0) (a 1)))
    (hs : ∀ cap (j : Fin (outputs cap * bits)),
      source cap j.val = (((F.layout cap).gather.route j).map Fin.val).getD 0)
    (he : ∀ cap (j : Fin (outputs cap * bits)),
      enabled cap j.val = if ((F.layout cap).gather.route j).isSome then 1 else 0) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ cap, f (unary cap) = encCirc (singletonLayers (F.circuit cap)) := by
  obtain ⟨g, hg, hG⟩ := familyRows_polytime (width := F.width) (count := fun cap => outputs cap * bits)
    (mul hCount (constant bits)) (cvqcPrivate1_gatherJobs F) (cvqcPrivate1_gatherRows_polytime F hIn hOut source enabled hSource hEnabled hs he)
  obtain ⟨l, hl, hL⟩ := familyRows_polytime (width := F.width) (count := outputs)
    hCount (cvqcPrivate1_lookupJobs F) (cvqcPrivate1_lookupRows_polytime F hIn hOut table code hCode hBound hTable)
  obtain ⟨build, hBuild, hSpec⟩ := instantiateCircuitTemplates_polytime
  refine ⟨build ∘ (fun w => g w ++ l w ++ g w), hBuild.comp ((hg.append hl).append hg), fun cap => ?_⟩
  let a := (List.finRange (outputs cap * bits)).flatMap (cvqcPrivate1_gatherJobs F cap)
  let b := (List.finRange (outputs cap)).flatMap (cvqcPrivate1_lookupJobs F cap)
  dsimp only [Function.comp_apply]
  rw [hG, hL]
  have ht : tup (a.map CircuitTemplate.input) ++ tup (b.map CircuitTemplate.input) ++
      tup (a.map CircuitTemplate.input) = tup ((a ++ b ++ a).map CircuitTemplate.input) := by
    simp only [List.map_append, tup, List.flatMap_append]
  change build (tup (a.map CircuitTemplate.input) ++ tup (b.map CircuitTemplate.input) ++
    tup (a.map CircuitTemplate.input)) = _
  rw [ht, hSpec]
  change encCirc (singletonLayers ((a ++ b ++ a).flatMap CircuitTemplate.instantiated)) = _
  rw [List.flatMap_append, List.flatMap_append, cvqcPrivate1_gatherJobs_circuit, cvqcPrivate1_lookupJobs_circuit]
  rfl

end

end QSampVerif.NativeRoutedSerialization

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeCircuitInterference


set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativePacket

private def cvqcPrivate2_choiceHadamard {n : ℕ} : Layered (n + 1 + 1) :=
  Steane.embedCircuit (coreWire (n + 1) 1) [[.h 0]]

/-- A native circuit tests one quarter of the squared difference between two
native circuit actions, with the same length of workspace for both choices. -/
def nativeDifferenceTest {n : ℕ} (a b : Layered n) : Layered (n + 1 + 1) :=
  cvqcPrivate2_choiceHadamard ++ nativeCircuitChoice a b ++ cvqcPrivate2_choiceHadamard

theorem nativeDifferenceTest_numInstr_le {n : ℕ} (a b : Layered n) :
    numInstr (nativeDifferenceTest a b) ≤ 75 * (numInstr a + numInstr b) + 4 := by
  have hApp (u v : Layered (n + 1 + 1)) : numInstr (u ++ v) = numInstr u + numInstr v := by simp [numInstr]
  have hG := nativeCircuitChoice_numInstr_le a b
  have hH : numInstr (cvqcPrivate2_choiceHadamard (n := n)) = 1 :=
    (NativeRoutedLookup.embedCircuit_numInstr _ _).trans (by rfl)
  simp only [nativeDifferenceTest, hApp, hH]
  omega

private theorem cvqcPrivate2_choiceHadamard_run {n : ℕ} (φ : QState (n + 1)) :
    runLayered cvqcPrivate2_choiceHadamard (choiceFresh φ) = choiceFresh (runLayered [[.h 0]] φ) :=
  withPacket_embed _ _ _

private theorem cvqcPrivate2_controlOne_event {n : ℕ} (φ : QState (n + 1)) :
    (∑ y : Qubits (n + 1), if y 0 then ‖φ y‖ ^ 2 else 0) = bornWeight (fun x => φ (controlCons true x)) := by
  have h := Fintype.sum_equiv (controlSplit n)
    (fun y => if y 0 then ‖φ y‖ ^ 2 else 0)
    (fun p => if p.1 then ‖φ (controlCons p.1 p.2)‖ ^ 2 else 0)
    (by intro y; simp [controlSplit, controlCons, Fin.cons_self_tail])
  rw [h, Fintype.sum_prod_type]
  simp [bornWeight]

private noncomputable def cvqcPrivate2_rootScale : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)

private theorem cvqcPrivate2_rootScale_square : cvqcPrivate2_rootScale ^ 2 = (1 / 2 : ℂ) := by
  unfold cvqcPrivate2_rootScale
  rw [← Complex.ofReal_pow, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

private theorem cvqcPrivate2_firstInterferencePulse {n : ℕ} (ψ : QState n) (b : Bool) :
    (fun x => runLayered [[.h 0]] (zeroControlInput ψ) (controlCons b x)) = cvqcPrivate2_rootScale • ψ := by
  funext x
  rw [controlHadamard_run]
  cases b <;> simp [hadamard, zeroControlInput, controlCons, cvqcPrivate2_rootScale, Pi.smul_apply, smul_eq_mul]

/-- The squared-difference test applies to arbitrary input amplitudes and any
two native gate sequences, including sequences of measured-response reflections. -/
theorem nativeDifferenceTest_value {n : ℕ} (a b : Layered n) (ψ : QState n) :
    (∑ x : Qubits (n + 1 + 1), if x (coreWire (n + 1) 1 0) then
      ‖runLayered (nativeDifferenceTest a b) (choiceFresh (zeroControlInput ψ)) x‖ ^ 2 else 0) =
      (1 / 4 : ℝ) * bornWeight (runLayered a ψ - runLayered b ψ) := by
  have hApp (u v : Layered (n + 1 + 1)) (φ : QState (n + 1 + 1)) :
      runLayered (u ++ v) φ = runLayered v (runLayered u φ) := List.foldl_append
  let θ := runLayered [[Instr.h (0 : Fin (n + 1))]] (zeroControlInput ψ)
  let φ : QState (n + 1) := fun z => runLayered (if z 0 then b else a)
    (fun x => θ (controlCons (z 0) x)) (Fin.tail z)
  have hBefore (c : Bool) : (fun x => φ (controlCons c x)) =
      cvqcPrivate2_rootScale • runLayered (if c then b else a) ψ := by
    funext x
    have hx : φ (controlCons c x) = runLayered (if c then b else a) (fun y => θ (controlCons c y)) x := rfl
    rw [hx, show (fun y => θ (controlCons c y)) = cvqcPrivate2_rootScale • ψ from cvqcPrivate2_firstInterferencePulse ψ c,
      Steane.runLayered_smul]
  have hAfter : (fun x => runLayered [[.h 0]] φ (controlCons true x)) =
      (1 / 2 : ℂ) • (runLayered a ψ - runLayered b ψ) := by
    funext x
    rw [controlHadamard_run, Fintype.sum_bool]
    rw [show φ (controlCons false x) = (cvqcPrivate2_rootScale • runLayered a ψ) x from congrFun (hBefore false) x,
      show φ (controlCons true x) = (cvqcPrivate2_rootScale • runLayered b ψ) x from congrFun (hBefore true) x]
    have h1 : hadamard true false = cvqcPrivate2_rootScale := by simp [hadamard, cvqcPrivate2_rootScale]
    have h2 : hadamard true true = -cvqcPrivate2_rootScale := by simp [hadamard, cvqcPrivate2_rootScale]
    rw [h1, h2]
    simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
    linear_combination (runLayered a ψ x - runLayered b ψ x) * cvqcPrivate2_rootScale_square
  simp only [nativeDifferenceTest, hApp, cvqcPrivate2_choiceHadamard_run, nativeCircuitChoice_run]
  change (∑ x : Qubits (n + 1 + 1), if (x ∘ coreWire (n + 1) 1) 0 then
      ‖withPacket (runLayered [[.h 0]] φ) (fun _ => false) x‖ ^ 2 else 0) = _
  rw [withPacket_event (runLayered [[.h 0]] φ) (fun _ => false) (fun x => x 0), cvqcPrivate2_controlOne_event, hAfter]
  have hNorm : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num
  simp only [bornWeight, Pi.smul_apply, smul_eq_mul, norm_mul, hNorm, mul_pow, Finset.mul_sum]
  norm_num

/-- Coherent forgetting of an earlier report before the difference test. The
copied outcomes form a reference register unused by either native continuation. -/
def nativeForgottenDifferenceTest {n : ℕ} (out : List (Fin n)) (a b : Layered n) :
    Layered (n + out.length + 1 + 1) :=
  nativeDifferenceTest (NativeForgottenReport.runWithForgottenReport out a)
    (NativeForgottenReport.runWithForgottenReport out b)

theorem nativeForgottenDifferenceTest_numInstr_le {n : ℕ} (out : List (Fin n)) (a b : Layered n) :
    numInstr (nativeForgottenDifferenceTest out a b) ≤ 75 * (2 * out.length + (numInstr a + numInstr b)) + 4 := by
  have hApp {m : ℕ} (u v : Layered m) : numInstr (u ++ v) = numInstr u + numInstr v := by simp [numInstr]
  have hCopy := NativeForgottenReport.copyReport_gate_count out
  have h := nativeDifferenceTest_numInstr_le (NativeForgottenReport.runWithForgottenReport out a)
    (NativeForgottenReport.runWithForgottenReport out b)
  simp only [nativeForgottenDifferenceTest, NativeForgottenReport.runWithForgottenReport, hApp,
    NativeRoutedLookup.embedCircuit_numInstr] at h ⊢
  omega

theorem nativeForgottenDifferenceTest_value {n : ℕ} (out : List (Fin n)) (a b : Layered n) (ψ : QState n) :
    (∑ x : Qubits (n + out.length + 1 + 1), if x (coreWire (n + out.length + 1) 1 0) then
      ‖runLayered (nativeForgottenDifferenceTest out a b)
        (choiceFresh (zeroControlInput (NativeForgottenReport.freshReport out ψ))) x‖ ^ 2 else 0) =
      (1 / 4 : ℝ) * ∑ r : Qubits out.length, bornWeight
        (runLayered a (project out r ψ) - runLayered b (project out r ψ)) := by
  rw [nativeForgottenDifferenceTest, nativeDifferenceTest_value]
  congr 1
  let split : Qubits (n + out.length) ≃ Qubits n × Qubits out.length :=
    (Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl Bool)).trans (Equiv.sumArrowEquivProdArrow _ _ Bool)
  let f (p : Qubits n × Qubits out.length) : ℝ :=
    ‖runLayered a (project out p.2 ψ) p.1 - runLayered b (project out p.2 ψ) p.1‖ ^ 2
  simp only [bornWeight, Pi.sub_apply, NativeForgottenReport.runWithForgottenReport_fiber]
  rw [Fintype.sum_equiv split _ f (by intro x; rfl), Fintype.sum_prod_type, Finset.sum_comm]

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeDifferencePacket


set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativePacket

private def cvqcPrivate3_appendRound {n : ℕ} (s : RoundStep n) (p : ℕ) : RoundStep (n + p) where
  inW := s.inW.map (coreWire n p)
  circ := Steane.embedCircuit (coreWire n p) s.circ
  outW := s.outW.map (coreWire n p)

private def cvqcPrivate3_controlRound {n : ℕ} (s : RoundStep n) : RoundStep (n + 1) where
  inW := s.inW.map (afterControl n)
  circ := Steane.embedCircuit (afterControl n) s.circ
  outW := s.outW.map (afterControl n)

private theorem cvqcPrivate3_loadX_afterControl {n : ℕ} (w : List (Fin n)) (m : Str) (ψ : QState n) :
    loadX (w.map (afterControl n)) m (zeroControlInput ψ) = zeroControlInput (loadX w m ψ) := by
  funext z
  let u := fun i => xor (z i) (xmask (w.map (afterControl n)) m i)
  have h0 : u 0 = z 0 := by
    have hz : ¬∃ i : Fin n, afterControl n i = 0 := fun ⟨i, hi⟩ => Fin.succ_ne_zero i hi
    change xor (z 0) (xmask (w.map (afterControl n)) m 0) = _
    rw [NativeRoundSerializer.xmask_outside _ _ _ _ hz, Bool.xor_false]
  have hTail : Fin.tail u = fun i => xor (Fin.tail z i) (xmask w m i) := by
    funext i
    change xor (z ((afterControl n) i)) (xmask (w.map (afterControl n)) m ((afterControl n) i)) = _
    rw [NativeRoundSerializer.xmask_embedded]
    rfl
  change zeroControlInput ψ u = _
  simp only [zeroControlInput, h0, hTail]
  rfl

private theorem cvqcPrivate3_embed_zeroControlInput {n : ℕ} (c : Layered n) (φ : QState n) :
    runLayered (Steane.embedCircuit (afterControl n) c) (zeroControlInput φ) =
      zeroControlInput (runLayered c φ) := by
  funext z
  have hz : controlCons (z 0) (Fin.tail z) = z := Fin.cons_self_tail _
  have h (b : Bool) (x : Qubits n) :
      runLayered (Steane.embedCircuit (afterControl n) c) (zeroControlInput φ) (controlCons b x) =
        zeroControlInput (runLayered c φ) (controlCons b x) := by
    have h' := congrFun (embedAfterControl_fiber c (zeroControlInput φ) b) x
    rw [h']
    cases b
    · rfl
    · exact congrFun (Steane.runLayered_zero c) _
  exact (congrArg (runLayered (Steane.embedCircuit (afterControl n) c) (zeroControlInput φ)) hz).symm.trans
    ((h (z 0) (Fin.tail z)).trans (congrArg (zeroControlInput (runLayered c φ)) hz))

private theorem cvqcPrivate3_zeroControl_zeroState (n : ℕ) : zeroControlInput (zeroState n) = zeroState (n + 1) := by
  funext z
  have h : z = (fun _ => false) ↔ z 0 = false ∧ Fin.tail z = (fun _ => false) := by
    constructor
    · rintro rfl
      exact ⟨rfl, rfl⟩
    · rintro ⟨h0, ht⟩
      funext i
      exact Fin.cases (motive := fun j => z j = false) h0 (congrFun ht) i
  simp only [zeroControlInput, zeroState, h]
  cases z 0 <;> simp

private theorem cvqcPrivate3_freshReport_packet {n : ℕ} (out : List (Fin n)) (ψ : QState n) :
    NativeForgottenReport.freshReport out ψ = withPacket ψ (fun _ => false) := by
  funext z
  have h : (∀ i : Fin out.length, z (NativeForgottenReport.reportWire n out.length i) = false) ↔
      z ∘ packetWire n out.length = (fun _ => false) := ⟨funext, congrFun⟩
  simp only [NativeForgottenReport.freshReport, withPacket, h]
  rfl

private noncomputable def cvqcPrivate3_differenceInput {n : ℕ} (out : List (Fin n)) (ψ : QState n) :
    QState (n + out.length + 1 + 1) :=
  choiceFresh (zeroControlInput (NativeForgottenReport.freshReport out ψ))

private def cvqcPrivate3_differenceLift {n : ℕ} (out : List (Fin n)) (s : RoundStep n) : RoundStep (n + out.length + 1 + 1) :=
  cvqcPrivate3_appendRound (cvqcPrivate3_controlRound (cvqcPrivate3_appendRound s out.length)) 1

private theorem cvqcPrivate3_differenceInput_zero {n : ℕ} (out : List (Fin n)) :
    cvqcPrivate3_differenceInput out (zeroState n) = zeroState (n + out.length + 1 + 1) := by
  simp only [cvqcPrivate3_differenceInput, cvqcPrivate3_freshReport_packet, withPacket_zero, cvqcPrivate3_zeroControl_zeroState, choiceFresh]

private theorem cvqcPrivate3_differenceLift_response {n : ℕ} (out : List (Fin n)) (s : RoundStep n) (m : Str) (ψ : QState n) :
    let t := cvqcPrivate3_differenceLift out s
    runLayered t.circ (loadX t.inW m (cvqcPrivate3_differenceInput out ψ)) =
      cvqcPrivate3_differenceInput out (runLayered s.circ (loadX s.inW m ψ)) := by
  dsimp only [cvqcPrivate3_differenceLift, cvqcPrivate3_appendRound, cvqcPrivate3_controlRound, cvqcPrivate3_differenceInput, choiceFresh]
  rw [withPacket_load_core, withPacket_embed, cvqcPrivate3_loadX_afterControl, cvqcPrivate3_embed_zeroControlInput,
    cvqcPrivate3_freshReport_packet, withPacket_load_core, withPacket_embed, cvqcPrivate3_freshReport_packet]

/-- Evaluate the squared difference of two native continuations after the same
physical first response, with its report copied into an unobserved reference. -/
def forgottenDifferencePacketTest {n : ℕ} (first : RoundStep n)
    (prep a b : Layered n) : FixedPacketTest (n + first.outW.length + 1 + 1) where
  prepare := (cvqcPrivate3_differenceLift first.outW ⟨[], prep, []⟩).circ
  first := cvqcPrivate3_differenceLift first.outW first
  effect := nativeForgottenDifferenceTest first.outW a b
  answer := coreWire (n + first.outW.length + 1) 1 0

def forgottenDifferencePacketSizeBound {n : ℕ} (first : RoundStep n) (K C replyLen prepSize wordSize : ℕ) : ℕ :=
  2 * (n + first.outW.length + 2 + width K C first.inW.length + replyLen) +
    2 * (K + C) + replyLen + prepSize + 75 * (2 * first.outW.length + wordSize) + 4 +
    ((K + 1) * (C + 1) * (first.inW.length * 1902058) + responseLoadCost first.inW + numInstr first.circ) + 1

/-- The native interference reduction increases the width and gate count
polynomially in the compiled prover and in the public packet length bounds. -/
theorem forgottenDifferencePacketTest_size_le {n : ℕ} (first : RoundStep n)
    (prep a b : Layered n) (K C : ℕ) (reply : Str) :
    ((forgottenDifferencePacketTest first prep a b).cpaProver K C reply).size ≤
      forgottenDifferencePacketSizeBound first K C reply.length (numInstr prep) (numInstr a + numInstr b) := by
  let T := forgottenDifferencePacketTest first prep a b
  have h := T.cpaProver_size_le K C reply
  have hEffect := nativeForgottenDifferenceTest_numInstr_le first.outW a b
  have hWidth : T.proverSize K C reply = n + first.outW.length + 2 + width K C first.inW.length + reply.length := by
    simp only [T, forgottenDifferencePacketTest, cvqcPrivate3_differenceLift, cvqcPrivate3_appendRound, cvqcPrivate3_controlRound, List.length_map,
      FixedPacketTest.proverSize, FixedPacketTest.dataSize, FixedPacketTest.packetSize]
  have hPrep : numInstr T.prepare = numInstr prep := by
    simp only [T, forgottenDifferencePacketTest, cvqcPrivate3_differenceLift, cvqcPrivate3_appendRound, cvqcPrivate3_controlRound,
      NativeRoutedLookup.embedCircuit_numInstr]
  have hInLen : T.first.inW.length = first.inW.length := by
    simp only [T, forgottenDifferencePacketTest, cvqcPrivate3_differenceLift, cvqcPrivate3_appendRound, cvqcPrivate3_controlRound, List.length_map]
  have hCirc : numInstr T.first.circ = numInstr first.circ := by
    simp only [T, forgottenDifferencePacketTest, cvqcPrivate3_differenceLift, cvqcPrivate3_appendRound, cvqcPrivate3_controlRound,
      NativeRoutedLookup.embedCircuit_numInstr]
  change numInstr T.effect ≤ _ at hEffect
  rw [hWidth, hPrep] at h
  have hCost : responseLoadCost T.first.inW = responseLoadCost first.inW := by
    simp only [T, forgottenDifferencePacketTest, cvqcPrivate3_differenceLift, cvqcPrivate3_appendRound, cvqcPrivate3_controlRound, responseLoadCost_map]
  have hResp : numInstr (responseAny T.first K C) ≤
      (K + 1) * (C + 1) * (first.inW.length * 1902058) + responseLoadCost first.inW + numInstr first.circ :=
    (responseAny_numInstr_le T.first K C).trans_eq (by rw [hInLen, hCirc, hCost])
  change (T.cpaProver K C reply).size ≤ _
  unfold forgottenDifferencePacketSizeBound
  omega

theorem forgottenDifferencePacketTest_size_le_of_le {n : ℕ} (first : RoundStep n)
    (prep a b : Layered n) (K C : ℕ) (reply : Str) (replyLen wordSize : ℕ)
    (hReply : reply.length ≤ replyLen) (hWord : numInstr a + numInstr b ≤ wordSize) :
    ((forgottenDifferencePacketTest first prep a b).cpaProver K C reply).size ≤
      forgottenDifferencePacketSizeBound first K C replyLen (numInstr prep) wordSize := by
  apply (forgottenDifferencePacketTest_size_le first prep a b K C reply).trans
  unfold forgottenDifferencePacketSizeBound
  omega

theorem forgottenDifferencePacketTest_value {n : ℕ} (first : RoundStep n)
    (prep a b : Layered n) (ek ct : Str) :
    let T := forgottenDifferencePacketTest first prep a b
    let φ := runLayered first.circ (loadX first.inW (padEnc (tup [ek, ct])) (runLayered prep (zeroState n)))
    T.packetValue ek ct = (1 / 4 : ℝ) * ∑ r : Qubits first.outW.length,
      bornWeight (runLayered a (project first.outW r φ) - runLayered b (project first.outW r φ)) := by
  let s : RoundStep n := ⟨[], prep, []⟩
  have hPrep := cvqcPrivate3_differenceLift_response first.outW s [] (zeroState n)
  have hNil {m : ℕ} (v : QState m) : loadX [] [] v = v := by
    unfold loadX
    have h (i : Fin m) : xmask [] [] i = false := rfl
    simp only [h, Bool.xor_false]
  change runLayered (cvqcPrivate3_differenceLift first.outW s).circ (loadX [] [] (cvqcPrivate3_differenceInput first.outW (zeroState n))) =
    cvqcPrivate3_differenceInput first.outW (runLayered prep (loadX [] [] (zeroState n))) at hPrep
  rw [hNil, hNil, cvqcPrivate3_differenceInput_zero] at hPrep
  simp only [forgottenDifferencePacketTest, FixedPacketTest.packetValue, hPrep, s]
  rw [cvqcPrivate3_differenceLift_response]
  exact nativeForgottenDifferenceTest_value first.outW a b _

noncomputable def encryptedDifferenceMass {n : ℕ} (S : QFHEScheme) (κ L ℓ : ℕ) (first : RoundStep n)
    (prep a b : Layered n) (q : Str) : ℝ :=
  ((2 : ℝ) ^ S.genCoins κ L)⁻¹ * ∑ g : Qubits (S.genCoins κ L),
    let keys := S.gen κ L (List.ofFn g)
    ((2 : ℝ) ^ S.encCoins κ ℓ)⁻¹ * ∑ e : Qubits (S.encCoins κ ℓ),
      let ct := S.enc κ keys.1 q (List.ofFn e)
      let φ := runLayered first.circ (loadX first.inW (padEnc (tup [keys.2, ct])) (runLayered prep (zeroState n)))
      ∑ r : Qubits first.outW.length, bornWeight
        (runLayered a (project first.outW r φ) - runLayered b (project first.outW r φ))

theorem encryptedDifferenceMass_eq {n : ℕ} (S : QFHEScheme) (κ L ℓ : ℕ) (first : RoundStep n)
    (prep a b : Layered n) (q : Str) :
    (forgottenDifferencePacketTest first prep a b).encryptedPacketValue S κ L ℓ q =
      (1 / 4 : ℝ) * encryptedDifferenceMass S κ L ℓ first prep a b q := by
  simp only [FixedPacketTest.encryptedPacketValue, encryptedDifferenceMass, forgottenDifferencePacketTest_value,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro g _
  apply Finset.sum_congr rfl
  intro e _
  apply Finset.sum_congr rfl
  intro r _
  ring

/-- A bounded native adversary switches the same squared difference of
circuits between two encrypted questions, including the unobserved first answer. -/
theorem encryptedDifferenceMass_hiding {n : ℕ} (S : QFHEScheme) (κ L ℓ K C : ℕ) (first : RoundStep n)
    (prep a b : Layered n) (q : Bool → Str) (hLen : ∀ x, (q x).length = ℓ)
    (hCap : ∀ (x : Bool) (g : Qubits (S.genCoins κ L)) (e : Qubits (S.encCoins κ ℓ)),
      let keys := S.gen κ L (List.ofFn g)
      keys.2.length ≤ K ∧ (S.enc κ keys.1 (q x) (List.ofFn e)).length ≤ C)
    (σ η : ℝ) (hSize : (↑((forgottenDifferencePacketTest first prep a b).cpaProver K C
      (true :: q false ++ q true)).size : ℝ) ≤ σ)
    (hSecure : ∀ P : Prover, P.Valid → (P.size : ℝ) ≤ σ → indcpaAdvantage S κ L P ≤ η) :
    |encryptedDifferenceMass S κ L ℓ first prep a b (q false) -
      encryptedDifferenceMass S κ L ℓ first prep a b (q true)| ≤ 4 * η := by
  have h := (forgottenDifferencePacketTest first prep a b).encryptedPacketValue_hiding S κ L ℓ K C
    q hLen hCap σ η hSize hSecure
  rw [encryptedDifferenceMass_eq, encryptedDifferenceMass_eq, ← mul_sub, abs_mul,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)] at h
  linarith

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CompiledNativeSwitching


set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativePacket
open scoped Matrix

theorem framedDifferenceMass_eq {n : ℕ} (S : QFHEScheme) (κ L ℓ : ℕ) (first : RoundStep n)
    (prep a b : Layered n) (q : Str) :
    let ψ := runLayered prep (zeroState n)
    encryptedDifferenceMass S κ L ℓ first prep a b q =
      ∑ r : CompiledCHSHRecord S κ L ℓ first.outW.length,
        let φ := compiledCHSHFirstState S κ L ℓ first q ψ r
        bornWeight (runLayered a φ - runLayered b φ) := by
  dsimp only
  let c : ℝ := ((2 : ℝ) ^ S.genCoins κ L)⁻¹ * ((2 : ℝ) ^ S.encCoins κ ℓ)⁻¹
  have hc : 0 ≤ c := by positivity
  simp only [encryptedDifferenceMass, Fintype.sum_prod_type, compiledCHSHFirstState, Finset.mul_sum, ← mul_assoc]
  refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun r _ => ?_
  let keys := S.gen κ L (List.ofFn g)
  let ct := S.enc κ keys.1 q (List.ofFn e)
  let φ := project first.outW r (runLayered first.circ
    (loadX first.inW (padEnc (tup [keys.2, ct])) (runLayered prep (zeroState n))))
  change c * bornWeight (runLayered a φ - runLayered b φ) =
    bornWeight (runLayered a (Complex.ofReal (Real.sqrt c) • φ) - runLayered b (Complex.ofReal (Real.sqrt c) • φ))
  rw [Steane.runLayered_smul, Steane.runLayered_smul, ← smul_sub, bornWeight_scaleSqrt c hc]

private theorem cvqcPrivate4_summed_switching_reflection {n : ℕ} {R : Type*} [Fintype R]
    (B : RoundStep n) (msg : Str) (mask : List (Fin B.outW.length)) (a b : Layered n)
    (φ : R → QState n) (expected : R → Bool) (ε : ℝ)
    (hLabel : (∑ r, bornWeight ((1 - B.responseEffect msg
      (fun w => decide (parityReport (mask.map Fin.val) w = expected r))) *ᵥ φ r)) ≤ ε) :
    let lift := B.nativeParityReflection msg mask
    (∑ r, bornWeight (runLayered (lift ++ a) (φ r) - runLayered (lift ++ b) (φ r))) ≤
      2 * (∑ r, bornWeight (runLayered a (φ r) - runLayered b (φ r))) + 32 * ε := by
  let T : QState n →ₗ[ℂ] QState n := nativeCircuitLinear a - nativeCircuitLinear b
  let read := parityReport (mask.map Fin.val)
  let U (v : QState n) := B.responseSign msg read *ᵥ v
  let lift := B.nativeParityReflection msg mask
  have hT (v : QState n) : T v = runLayered a v - runLayered b v := by
    simp [T, LinearMap.sub_apply, nativeCircuitLinear_apply]
  have hNorm (v : QState n) : bornWeight (T v) ≤ 4 * bornWeight v := by
    rw [hT]
    calc
      _ ≤ 2 * bornWeight (runLayered a v) + 2 * bornWeight (runLayered b v) := bornWeight_sub_le _ _
      _ = _ := by
        have ha : bornWeight (runLayered a v) = bornWeight v := runLayered_preserves_born_weight _ _
        have hb : bornWeight (runLayered b v) = bornWeight v := runLayered_preserves_born_weight _ _
        rw [ha, hb]
        ring
  have hLift (c : Layered n) (v : QState n) : runLayered (lift ++ c) v = runLayered c (U v) := by
    have h : runLayered (lift ++ c) v = runLayered c (runLayered lift v) := List.foldl_append
    rw [h, show runLayered lift v = U v from B.nativeParityReflection_run _ _ _]
  have hs (r : R) := (switching_branch T U (φ r) (expected r) 4 hNorm).1
  have hd (r : R) := B.responseSign_bit_branch_defect msg (expected r) read (φ r)
  have hLocal (r : R) :
      bornWeight (runLayered (lift ++ a) (φ r) - runLayered (lift ++ b) (φ r)) ≤
        2 * bornWeight (runLayered a (φ r) - runLayered b (φ r)) +
          32 * bornWeight ((1 - B.responseEffect msg (fun w => decide (read w = expected r))) *ᵥ φ r) := by
    have hu := hs r
    have hd' := hd r
    rw [hT, hT] at hu
    rw [hLift, hLift]
    change bornWeight (U (φ r) - answerSign (expected r) • φ r) = _ at hd'
    linarith [hu, hd']
  calc
    _ ≤ ∑ r, (2 * bornWeight (runLayered a (φ r) - runLayered b (φ r)) +
          32 * bornWeight ((1 - B.responseEffect msg (fun w => decide (read w = expected r))) *ᵥ φ r)) :=
      Finset.sum_le_sum fun r _ => hLocal r
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hLabel (by norm_num))

/-- The two question comparisons and the recorded matching error control
the concrete parity insertion on the target question. -/
theorem encryptedDifferenceMass_switching_of_hiding {n : ℕ} (S : QFHEScheme) (κ L ℓ : ℕ)
    (first B : RoundStep n) (prep a b : Layered n) (target matched msg : Str)
    (mask : List (Fin B.outW.length)) (expected : CompiledCHSHRecord S κ L ℓ first.outW.length → Bool)
    (ε η : ℝ)
    (hLabel : (∑ r, bornWeight ((1 - B.responseEffect msg
      (fun w => decide (parityReport (mask.map Fin.val) w = expected r))) *ᵥ
      compiledCHSHFirstState S κ L ℓ first matched (runLayered prep (zeroState n)) r)) ≤ ε) :
    let w := B.nativeParityReflection msg mask
    let mass₀ := encryptedDifferenceMass S κ L ℓ first prep a b
    let mass₁ := encryptedDifferenceMass S κ L ℓ first prep (w ++ a) (w ++ b)
    |mass₀ target - mass₀ matched| ≤ 4 * η →
    |mass₁ target - mass₁ matched| ≤ 4 * η →
    mass₁ target ≤ 2 * mass₀ target + 32 * ε + 12 * η := by
  dsimp only
  intro h₀ h₁
  let w := B.nativeParityReflection msg mask
  let mass₀ := encryptedDifferenceMass S κ L ℓ first prep a b
  let mass₁ := encryptedDifferenceMass S κ L ℓ first prep (w ++ a) (w ++ b)
  have hMid : mass₁ matched ≤ 2 * mass₀ matched + 32 * ε := by
    unfold mass₀ mass₁
    rw [framedDifferenceMass_eq, framedDifferenceMass_eq]
    exact cvqcPrivate4_summed_switching_reflection B msg mask a b _ expected ε hLabel
  change mass₁ target ≤ 2 * mass₀ target + 32 * ε + 12 * η
  linarith [(abs_le.mp h₀).1, (abs_le.mp h₁).2]

/-- Right insertion of a compiled parity reflection between different
encrypted questions. Both changes of question use concrete native CPA tests. -/
theorem native_compiled_switching_bit {n : ℕ} (S : QFHEScheme) (κ L ℓ K C : ℕ) (first B : RoundStep n)
    (prep a b : Layered n) (q : Bool → Str) (hLen : ∀ t, (q t).length = ℓ)
    (msg : Str) (mask : List (Fin B.outW.length)) (expected : CompiledCHSHRecord S κ L ℓ first.outW.length → Bool)
    (ε σ η : ℝ)
    (hLabel : (∑ r, bornWeight ((1 - B.responseEffect msg
      (fun w => decide (parityReport (mask.map Fin.val) w = expected r))) *ᵥ
      compiledCHSHFirstState S κ L ℓ first (q true) (runLayered prep (zeroState n)) r)) ≤ ε)
    (hCap : ∀ (x : Bool) (g : Qubits (S.genCoins κ L)) (e : Qubits (S.encCoins κ ℓ)),
      let keys := S.gen κ L (List.ofFn g)
      keys.2.length ≤ K ∧ (S.enc κ keys.1 (q x) (List.ofFn e)).length ≤ C)
    (hSecure : ∀ P : Prover, P.Valid → (P.size : ℝ) ≤ σ → indcpaAdvantage S κ L P ≤ η) :
    let w := B.nativeParityReflection msg mask
    let reply := true :: q false ++ q true
    (↑((forgottenDifferencePacketTest first prep a b).cpaProver K C reply).size : ℝ) ≤ σ →
    (↑((forgottenDifferencePacketTest first prep (w ++ a) (w ++ b)).cpaProver K C reply).size : ℝ) ≤ σ →
    encryptedDifferenceMass S κ L ℓ first prep (w ++ a) (w ++ b) (q false) ≤
      2 * encryptedDifferenceMass S κ L ℓ first prep a b (q false) + 32 * ε + 12 * η := by
  dsimp only
  intro hSize₀ hSize₁
  let w := B.nativeParityReflection msg mask
  let mass₀ := encryptedDifferenceMass S κ L ℓ first prep a b
  let mass₁ := encryptedDifferenceMass S κ L ℓ first prep (w ++ a) (w ++ b)
  have h₀ : |mass₀ (q false) - mass₀ (q true)| ≤ 4 * η :=
    encryptedDifferenceMass_hiding S κ L ℓ K C first prep a b q hLen hCap σ η hSize₀ hSecure
  have h₁ : |mass₁ (q false) - mass₁ (q true)| ≤ 4 * η :=
    encryptedDifferenceMass_hiding S κ L ℓ K C first prep (w ++ a) (w ++ b) q hLen hCap σ η hSize₁ hSecure
  exact encryptedDifferenceMass_switching_of_hiding S κ L ℓ first B prep a b (q false) (q true) msg mask
    expected ε η hLabel h₀ h₁

/-- The same native switching comparison when the verifier checks the complete
second report against the decrypted first report. -/
theorem native_compiled_switching {n : ℕ} (S : QFHEScheme) (κ L ℓ K C : ℕ) (first B : RoundStep n)
    (prep a b : Layered n) (q : Bool → Str) (hLen : ∀ t, (q t).length = ℓ)
    (msg : Str) (mask : List (Fin B.outW.length)) (label : CompiledCHSHRecord S κ L ℓ first.outW.length → Str)
    (ε σ η : ℝ)
    (hLabel : (∑ r, bornWeight ((1 - B.responseEffect msg (fun w => decide (w = label r))) *ᵥ
      compiledCHSHFirstState S κ L ℓ first (q true) (runLayered prep (zeroState n)) r)) ≤ ε)
    (hCap : ∀ (x : Bool) (g : Qubits (S.genCoins κ L)) (e : Qubits (S.encCoins κ ℓ)),
      let keys := S.gen κ L (List.ofFn g)
      keys.2.length ≤ K ∧ (S.enc κ keys.1 (q x) (List.ofFn e)).length ≤ C)
    (hSecure : ∀ P : Prover, P.Valid → (P.size : ℝ) ≤ σ → indcpaAdvantage S κ L P ≤ η) :
    let w := B.nativeParityReflection msg mask
    let reply := true :: q false ++ q true
    (↑((forgottenDifferencePacketTest first prep a b).cpaProver K C reply).size : ℝ) ≤ σ →
    (↑((forgottenDifferencePacketTest first prep (w ++ a) (w ++ b)).cpaProver K C reply).size : ℝ) ≤ σ →
    encryptedDifferenceMass S κ L ℓ first prep (w ++ a) (w ++ b) (q false) ≤
      2 * encryptedDifferenceMass S κ L ℓ first prep a b (q false) + 32 * ε + 12 * η := by
  apply native_compiled_switching_bit S κ L ℓ K C first B prep a b q hLen msg mask
    (fun r => parityReport (mask.map Fin.val) (label r)) ε σ η _ hCap hSecure
  exact (Finset.sum_le_sum fun r _ => B.responseSign_label_consistency_le msg (label r)
    (parityReport (mask.map Fin.val)) _).trans hLabel

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeFiniteChoice


set_option autoImplicit false

namespace QSampVerif.NativeFiniteChoice

open QAlgorithms QAlgorithms.Complexity NativePacket

/-- Each selector qubit has one reusable control scratch qubit. -/
def width (n : ℕ) : ℕ → ℕ
  | 0 => n
  | k + 1 => width n k + 1 + 1

/-- The joint amplitudes of the selector and data, with every scratch qubit fresh. -/
noncomputable def state {n : ℕ} : (k : ℕ) → (Qubits k → QState n) → QState (width n k)
  | 0, v => v (fun i => i.elim0)
  | k + 1, v => choiceFresh (fun x => state k (fun y => v (controlCons (x 0) y)) (Fin.tail x))

/-- Select a native circuit for every basis label in a finite control register.
The construction acts on coherent superpositions of labels and data. -/
def circuit {n : ℕ} : (k : ℕ) → (Qubits k → Layered n) → Layered (width n k)
  | 0, c => c (fun i => i.elim0)
  | k + 1, c => nativeCircuitChoice (circuit k (fun x => c (controlCons false x)))
    (circuit k (fun x => c (controlCons true x)))

theorem circuit_run {n : ℕ} (k : ℕ) (c : Qubits k → Layered n) (v : Qubits k → QState n) :
    runLayered (circuit k c) (state k v) = state k (fun x => runLayered (c x) (v x)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change runLayered (nativeCircuitChoice (circuit k (fun x => c (controlCons false x)))
      (circuit k (fun x => c (controlCons true x))))
      (choiceFresh (fun z => state k (fun y => v (controlCons (z 0) y)) (Fin.tail z))) =
      choiceFresh (fun z => state k (fun y => runLayered (c (controlCons (z 0) y)) (v (controlCons (z 0) y)))
        (Fin.tail z))
    rw [nativeCircuitChoice_run]
    apply congrArg choiceFresh
    funext z
    have h (b : Bool) : runLayered (circuit k (fun x => c (controlCons b x)))
        (state k (fun y => v (controlCons b y))) (Fin.tail z) =
      state k (fun y => runLayered (c (controlCons b y)) (v (controlCons b y))) (Fin.tail z) :=
      congrFun (ih _ _) _
    have hHead (b : Bool) (x : Qubits (width n k)) : controlCons b x 0 = b := rfl
    have hTail (b : Bool) (x : Qubits (width n k)) : Fin.tail (controlCons b x) = x := rfl
    simp only [hHead, hTail]
    cases hb : z 0 <;> simpa only [hb, Bool.false_eq_true, if_false, if_true] using h _

/-- The finite selection overhead depends only on the number of selector
qubits. It is uniform in the sizes of the chosen native circuits. -/
theorem circuit_numInstr_le {n : ℕ} (k : ℕ) (c : Qubits k → Layered n) (m : ℕ)
    (h : ∀ x, numInstr (c x) ≤ m) : numInstr (circuit k c) ≤ 152 ^ k * (m + 1) := by
  induction k with
  | zero =>
    simp only [circuit, pow_zero, one_mul]
    exact (h _).trans (Nat.le_succ m)
  | succ k ih =>
    let L := circuit k (fun x => c (controlCons false x))
    let R := circuit k (fun x => c (controlCons true x))
    have hL : numInstr L ≤ 152 ^ k * (m + 1) := ih _ (fun x => h (controlCons false x))
    have hR : numInstr R ≤ 152 ^ k * (m + 1) := ih _ (fun x => h (controlCons true x))
    let C := 152 ^ k * (m + 1)
    have hPos : 1 ≤ C := Nat.succ_le_of_lt (show 0 < C by dsimp only [C]; positivity)
    have hBound := nativeCircuitChoice_numInstr_le L R
    change numInstr (nativeCircuitChoice L R) ≤ _
    rw [pow_succ', mul_assoc]
    change numInstr (nativeCircuitChoice L R) ≤ 152 * C
    omega

theorem state_zero {n : ℕ} (k : ℕ) : state k (fun _ => (0 : QState n)) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change choiceFresh (fun z => state k (fun _ => 0) (Fin.tail z)) = _
    rw [ih]
    funext x
    unfold choiceFresh withPacket
    split <;> rfl

theorem state_smul {n : ℕ} (k : ℕ) (a : ℂ) (v : Qubits k → QState n) :
    state k (fun x => a • v x) = a • state k v := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change choiceFresh (fun z => state k (fun y => a • v (controlCons (z 0) y)) (Fin.tail z)) =
      a • choiceFresh (fun z => state k (fun y => v (controlCons (z 0) y)) (Fin.tail z))
    simp only [ih]
    funext x
    simp only [choiceFresh, withPacket, Pi.smul_apply, smul_eq_mul]
    split <;> simp

/-- Hadamards on the selector wires, leaving the data and clean scratch alone. -/
def prepareUniform (n : ℕ) : (k : ℕ) → Layered (width n k)
  | 0 => []
  | k + 1 =>
    Steane.embedCircuit (coreWire (width n k + 1) 1)
      (Steane.embedCircuit (afterControl (width n k)) (prepareUniform n k) ++ [[.h 0]])

theorem prepareUniform_numInstr (n k : ℕ) : numInstr (prepareUniform n k) = k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hAppend {m : ℕ} (u v : Layered m) : numInstr (u ++ v) = numInstr u + numInstr v := by simp [numInstr]
    change numInstr (Steane.embedCircuit (coreWire (width n k + 1) 1)
      (Steane.embedCircuit (afterControl (width n k)) (prepareUniform n k) ++ [[.h 0]])) = k + 1
    rw [NativeRoutedLookup.embedCircuit_numInstr, hAppend, NativeRoutedLookup.embedCircuit_numInstr, ih]
    rfl

noncomputable def selectorScale : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)

noncomputable def blankLabels {n : ℕ} (k : ℕ) (ψ : QState n) (label : Qubits k) : QState n :=
  if label = (fun _ => false) then ψ else 0

private theorem cvqcPrivate5_blankLabels_cons {n k : ℕ} (ψ : QState n) (b : Bool) (x : Qubits k) :
    blankLabels (k + 1) ψ (controlCons b x) = if b then 0 else blankLabels k ψ x := by
  have h : controlCons b x = (fun _ => false) ↔ b = false ∧ x = (fun _ => false) := by
    constructor
    · intro he
      exact ⟨congrFun he 0, congrArg Fin.tail he⟩
    · rintro ⟨rfl, rfl⟩
      funext i
      exact Fin.cases rfl (fun _ => rfl) i
  cases b <;> simp [blankLabels, h]

/-- The native selector preparation gives one amplitude `2^(-k/2)` per
label, for any surrounding data state. -/
theorem prepareUniform_run {n : ℕ} (k : ℕ) (ψ : QState n) :
    runLayered (prepareUniform n k) (state k (blankLabels k ψ)) =
      state k (fun _ => selectorScale ^ k • ψ) := by
  induction k with
  | zero =>
    change ψ = (selectorScale ^ 0) • ψ
    simp
  | succ k ih =>
    let s := width n k
    let v : QState (s + 1) := fun z => state k (fun y => blankLabels (k + 1) ψ (controlCons (z 0) y)) (Fin.tail z)
    let D : Layered (s + 1) := Steane.embedCircuit (afterControl s) (prepareUniform n k)
    let H : Layered (s + 1) := [[.h 0]]
    let m : QState s := state k (fun _ => selectorScale ^ k • ψ)
    change runLayered (Steane.embedCircuit (coreWire (s + 1) 1) (D ++ H)) (choiceFresh v) =
      choiceFresh (fun z => state k (fun _ => selectorScale ^ (k + 1) • ψ) (Fin.tail z))
    have hEmbed : runLayered (Steane.embedCircuit (coreWire (s + 1) 1) (D ++ H)) (choiceFresh v) =
        choiceFresh (runLayered (D ++ H) v) := withPacket_embed _ _ _
    rw [hEmbed]
    apply congrArg choiceFresh
    have hApp : runLayered (D ++ H) v = runLayered H (runLayered D v) := List.foldl_append
    rw [hApp]
    have hV (b : Bool) (x : Qubits s) : v (controlCons b x) =
        if b then 0 else state k (blankLabels k ψ) x := by
      cases b
      · change state k (fun y => blankLabels (k + 1) ψ (controlCons false y)) x = _
        simp only [cvqcPrivate5_blankLabels_cons, Bool.false_eq_true, if_false]
      · change state k (fun y => blankLabels (k + 1) ψ (controlCons true y)) x = _
        simp only [cvqcPrivate5_blankLabels_cons, if_true, state_zero, Pi.zero_apply]
    have hD (b : Bool) (x : Qubits s) : runLayered D v (controlCons b x) = if b then 0 else m x := by
      have hFiber := congrFun (embedAfterControl_fiber (prepareUniform n k) v b) x
      change runLayered D v (controlCons b x) = _ at hFiber
      rw [hFiber]
      cases b
      · simp only [hV, Bool.false_eq_true, if_false, ih, m]
      · simp only [hV, if_true]
        exact congrFun (Steane.runLayered_zero (prepareUniform n k)) x
    have hH (b : Bool) (x : Qubits s) : runLayered H (runLayered D v) (controlCons b x) = selectorScale * m x := by
      have h := controlHadamard_run (runLayered D v) b x
      change runLayered H (runLayered D v) (controlCons b x) = _ at h
      rw [h, Fintype.sum_bool]
      cases b <;> simp [hD, hadamard, selectorScale]
    funext z
    have hz : controlCons (z 0) (Fin.tail z) = z := Fin.cons_self_tail z
    rw [← hz, hH]
    have hScale : state k (fun _ => selectorScale ^ (k + 1) • ψ) = selectorScale • m := by
      rw [pow_succ', mul_smul]
      exact state_smul k _ _
    rw [hScale]
    rfl

/-- The regular-basis dilation is a literal prepare-and-select native circuit. -/
def uniformDilation {n : ℕ} (k : ℕ) (c : Qubits k → Layered n) : Layered (width n k) :=
  prepareUniform n k ++ circuit k c

/-- Place the data in a wider finite selection, preserving every selector and scratch. -/
def placement {n m : ℕ} (e : Fin n ↪ Fin m) : (k : ℕ) → Fin (width n k) ↪ Fin (width m k)
  | 0 => e
  | k + 1 => nativeChoicePlacement (placement e k)

theorem circuit_place {n m : ℕ} (e : Fin n ↪ Fin m) (k : ℕ) (c : Qubits k → Layered n) :
    circuit k (fun x => Steane.embedCircuit e (c x)) = Steane.embedCircuit (placement e k) (circuit k c) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change nativeCircuitChoice (circuit k (fun x => Steane.embedCircuit e (c (controlCons false x))))
      (circuit k (fun x => Steane.embedCircuit e (c (controlCons true x)))) = _
    rw [ih (fun x => c (controlCons false x)),ih (fun x => c (controlCons true x)),nativeCircuitChoice_place]
    rfl

theorem prepareUniform_place {n m : ℕ} (e : Fin n ↪ Fin m) (k : ℕ) :
    prepareUniform m k = Steane.embedCircuit (placement e k) (prepareUniform n k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    let a := width n k
    let b := width m k
    let f := placement e k
    have hData : ((afterControl a).trans (coreWire (a + 1) 1)).trans (nativeChoicePlacement f) =
        (f.trans (afterControl b)).trans (coreWire (b + 1) 1) :=
      Function.Embedding.ext fun i => nativeChoicePlacement_core f i
    have hH : Steane.embedCircuit (nativeChoicePlacement f) (Steane.embedCircuit (coreWire (a + 1) 1) [[.h 0]]) =
        Steane.embedCircuit (coreWire (b + 1) 1) [[.h 0]] := by
      change [[Instr.h (nativeChoicePlacement f (coreWire (a + 1) 1 0))]] = [[Instr.h (coreWire (b + 1) 1 0)]]
      rw [nativeChoicePlacement_control]
    change Steane.embedCircuit (coreWire (b + 1) 1)
      (Steane.embedCircuit (afterControl b) (prepareUniform m k) ++ [[.h 0]]) =
      Steane.embedCircuit (nativeChoicePlacement f) (Steane.embedCircuit (coreWire (a + 1) 1)
        (Steane.embedCircuit (afterControl a) (prepareUniform n k) ++ [[.h 0]]))
    simp only [ih,native_embedCircuit_append,hH,native_embedCircuit_trans,hData]
    rfl

theorem uniformDilation_place {n m : ℕ} (e : Fin n ↪ Fin m) (k : ℕ) (c : Qubits k → Layered n) :
    uniformDilation k (fun x => Steane.embedCircuit e (c x)) =
      Steane.embedCircuit (placement e k) (uniformDilation k c) := by
  simp only [uniformDilation,native_embedCircuit_append,prepareUniform_place e,circuit_place]

theorem uniformDilation_numInstr_le {n : ℕ} (k : ℕ) (c : Qubits k → Layered n) (size : ℕ)
    (hSize : ∀ y, numInstr (c y) ≤ size) : numInstr (uniformDilation k c) ≤ k + 152 ^ k * (size + 1) := by
  have h : numInstr (uniformDilation k c) = numInstr (prepareUniform n k) + numInstr (circuit k c) := by
    simp [uniformDilation, numInstr]
  rw [h, prepareUniform_numInstr]
  exact Nat.add_le_add_left (circuit_numInstr_le k c size hSize) k

theorem uniformDilation_run {n : ℕ} (k : ℕ) (c : Qubits k → Layered n) (ψ : QState n) :
    runLayered (uniformDilation k c) (state k (blankLabels k ψ)) =
      state k (fun x => selectorScale ^ k • runLayered (c x) ψ) := by
  have h : runLayered (uniformDilation k c) (state k (blankLabels k ψ)) =
      runLayered (circuit k c) (runLayered (prepareUniform n k) (state k (blankLabels k ψ))) := List.foldl_append
  rw [h, prepareUniform_run k ψ, circuit_run]
  congr 1
  funext x
  rw [Steane.runLayered_smul]

end QSampVerif.NativeFiniteChoice

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeFiniteInput


set_option autoImplicit false

namespace QSampVerif.NativeFiniteChoice

open QAlgorithms QAlgorithms.Complexity NativePacket BoundedStackExecution
open NativeRoundSerializer
open scoped Classical

theorem width_count (n k : ℕ) : width n k = k + n + k := by
  induction k with
  | zero => simp [width]
  | succ k ih => simp only [width, ih]; omega

/-- Ordered input, computational, and reusable zero registers of the finite
choice circuit. The nested binary selection lays them out contiguously. -/
def selectorWire (n k : ℕ) : Fin k ↪ Fin (width n k) :=
  Fin.castLEEmb (by rw [width_count]; omega)

def bodyWire (n k : ℕ) : Fin n ↪ Fin (width n k) :=
  wireOffset k (by rw [width_count]; omega)

def cleanWire (n k : ℕ) : Fin k ↪ Fin (width n k) :=
  wireOffset (k + n) (by rw [width_count])

private theorem cvqcPrivate6_prefix_off_body (n k : ℕ) (i : Fin k) (j : Fin n) :
    selectorWire n k i ≠ bodyWire n k j := by
  intro h
  have hv := congrArg Fin.val h
  change i.val = k + j.val at hv
  have hi := i.isLt
  omega

private theorem cvqcPrivate6_prefix_off_clean (n k : ℕ) (i j : Fin k) :
    selectorWire n k i ≠ cleanWire n k j := by
  intro h
  have hv := congrArg Fin.val h
  change i.val = k + n + j.val at hv
  have hi := i.isLt
  omega

theorem selector_body_clean_cover (n k : ℕ) (i : Fin (width n k)) :
    (∃ j, selectorWire n k j = i) ∨ (∃ j, bodyWire n k j = i) ∨ (∃ j, cleanWire n k j = i) := by
  by_cases hSel : i.val < k
  · exact Or.inl ⟨⟨i.val, hSel⟩, Fin.ext rfl⟩
  · by_cases hBody : i.val < k + n
    · let j : Fin n := ⟨i.val - k, by omega⟩
      refine Or.inr (Or.inl ⟨j, ?_⟩)
      apply Fin.ext
      change k + (i.val - k) = i.val
      omega
    · have hp : i.val < k + n + k := i.isLt.trans_le (width_count n k).le
      let j : Fin k := ⟨i.val - (k + n), by omega⟩
      refine Or.inr (Or.inr ⟨j, ?_⟩)
      apply Fin.ext
      change k + n + (i.val - (k + n)) = i.val
      omega

theorem placement_selectorWire {n m : ℕ} (e : Fin n ↪ Fin m) (k : ℕ) (j : Fin k) :
    placement e k (selectorWire n k j) = selectorWire m k j := by
  induction k with
  | zero => exact j.elim0
  | succ k ih =>
    refine Fin.cases ?_ (fun i => ?_) j
    · change nativeChoicePlacement (placement e k) (coreWire (width n k + 1) 1 0) =
        coreWire (width m k + 1) 1 0
      exact nativeChoicePlacement_control _
    · change nativeChoicePlacement (placement e k)
        (coreWire (width n k + 1) 1 (selectorWire n k i).succ) =
        coreWire (width m k + 1) 1 (selectorWire m k i).succ
      rw [nativeChoicePlacement_core,ih]

theorem placement_bodyWire {n m : ℕ} (e : Fin n ↪ Fin m) (k : ℕ) (j : Fin n) :
    placement e k (bodyWire n k j) = bodyWire m k (e j) := by
  induction k with
  | zero =>
    have hBody (d : ℕ) (i : Fin d) : bodyWire d 0 i = i := Fin.ext (Nat.zero_add i.val)
    change e (bodyWire n 0 j) = bodyWire m 0 (e j)
    rw [hBody,hBody]
  | succ k ih =>
    have hBody (d : ℕ) (i : Fin d) : bodyWire d (k + 1) i =
        coreWire (width d k + 1) 1 (bodyWire d k i).succ := by
      apply Fin.ext
      change k + 1 + i.val = k + i.val + 1
      omega
    rw [hBody,hBody]
    change nativeChoicePlacement (placement e k) (coreWire (width n k + 1) 1 (bodyWire n k j).succ) = _
    rw [nativeChoicePlacement_core,ih]

theorem placement_cleanWire {n m : ℕ} (e : Fin n ↪ Fin m) (k : ℕ) (j : Fin k) :
    placement e k (cleanWire n k j) = cleanWire m k j := by
  induction k with
  | zero => exact j.elim0
  | succ k ih =>
    refine Fin.lastCases ?_ (fun i => ?_) j
    · have hLast (d : ℕ) : cleanWire d (k + 1) (Fin.last k) = packetWire (width d k + 1) 1 0 := by
        apply Fin.ext
        change k + 1 + d + k = width d k + 1 + 0
        rw [width_count]
        omega
      rw [hLast,hLast]
      exact nativeChoicePlacement_scratch (placement e k)
    · have hClean (d : ℕ) : cleanWire d (k + 1) i.castSucc =
          coreWire (width d k + 1) 1 (cleanWire d k i).succ := by
        apply Fin.ext
        change k + 1 + d + i.val = k + d + i.val + 1
        omega
      rw [hClean,hClean]
      change nativeChoicePlacement (placement e k) (coreWire (width n k + 1) 1 (cleanWire n k i).succ) = _
      rw [nativeChoicePlacement_core,ih]

/-- The existing coherent selector state, expressed in the ordered physical
coordinates used to receive the verifier's literal message. -/
theorem state_apply {n : ℕ} (k : ℕ) (v : Qubits k → QState n) (x : Qubits (width n k)) :
    state k v x =
      if ∀ i, x (cleanWire n k i) = false then v (x ∘ selectorWire n k) (x ∘ bodyWire n k) else 0 := by
  induction k with
  | zero =>
    have hFun : (fun i : Fin 0 => i.elim0) = x ∘ selectorWire n 0 := Subsingleton.elim _ _
    have hBody : x ∘ bodyWire n 0 = x := by
      funext i
      apply congrArg x
      apply Fin.ext
      exact Nat.zero_add i.val
    have hBlank (i : Fin 0) : x (cleanWire n 0 i) = false := i.elim0
    simp only [state, hFun, hBody, if_pos hBlank]
  | succ k ih =>
    let w := width n k
    let core : Qubits (w + 1) := x ∘ NativePacket.coreWire (w + 1) 1
    let inner : Qubits w := Fin.tail core
    have hLabel : controlCons (core 0) (inner ∘ selectorWire n k) = x ∘ selectorWire n (k + 1) := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · rfl
      · rfl
    have hBody : inner ∘ bodyWire n k = x ∘ bodyWire n (k + 1) := by
      funext i
      apply congrArg x
      apply Fin.ext
      change k + i.val + 1 = k + 1 + i.val
      omega
    have hOuter : (x ∘ packetWire (w + 1) 1 = fun _ => false) ↔ x (cleanWire n (k + 1) (Fin.last k)) = false := by
      have he : packetWire (w + 1) 1 0 = cleanWire n (k + 1) (Fin.last k) := by
        apply Fin.ext
        change w + 1 + 0 = k + 1 + n + k
        rw [show w = k + n + k from width_count n k]
        omega
      constructor
      · intro h
        have hh := congrFun h 0
        change x (packetWire (w + 1) 1 0) = false at hh
        rwa [he] at hh
      · intro h
        funext i
        have hi : i = 0 := Subsingleton.elim ..
        change x (packetWire (w + 1) 1 i) = false
        rwa [hi, he]
    have hInner (i : Fin k) : inner (cleanWire n k i) = x (cleanWire n (k + 1) i.castSucc) := by
      apply congrArg x
      apply Fin.ext
      change k + n + i.val + 1 = k + 1 + n + i.val
      omega
    have hBoth :
        ((x ∘ packetWire (w + 1) 1 = fun _ => false) ∧ ∀ i, inner (cleanWire n k i) = false) ↔
        ∀ i, x (cleanWire n (k + 1) i) = false := by
      constructor
      · rintro ⟨h₁, h₂⟩ i
        refine Fin.lastCases (hOuter.mp h₁) (fun j => (hInner j).symm ▸ h₂ j) i
      · intro h
        exact ⟨hOuter.mpr (h _), fun i => (hInner i).trans (h _)⟩
    change choiceFresh (fun z => state k (fun y => v (controlCons (z 0) y)) (Fin.tail z)) x = _
    unfold choiceFresh withPacket
    change (if x ∘ packetWire (w + 1) 1 = (fun _ => false) then
        state k (fun y => v (controlCons (core 0) y)) inner else 0) = _
    rw [ih, hLabel, hBody]
    by_cases h : x ∘ packetWire (w + 1) 1 = (fun _ => false)
    · rw [if_pos h]
      exact if_congr (by simpa only [h, true_and] using hBoth) rfl rfl
    · rw [if_neg h, if_neg (fun hh => h (hBoth.mpr hh).1)]

/-- The published X loader puts the message in the selector coordinates and
preserves the data and unused zero registers. -/
theorem load_state {n : ℕ} (k : ℕ) (msg : Str) (ψ : QState n) :
    loadX (List.ofFn (selectorWire n k)) msg (state k (blankLabels k ψ)) =
      state k (fun w => if w = (fun i => msg.getD i.val false) then ψ else 0) := by
  funext x
  let s := selectorWire n k
  let msgBits (i : Fin k) := msg.getD i.val false
  let mask := Steane.replaceBits s (fun _ => false) msgBits
  let y : Qubits (width n k) := fun i => xor (x i) (mask i)
  rw [loadX, Padded.xmask_ofFn]
  change state k (blankLabels k ψ) y = _
  rw [state_apply, state_apply]
  have hData : y ∘ bodyWire n k = x ∘ bodyWire n k := by
    funext j
    have hz : mask (bodyWire n k j) = false :=
      Steane.replaceBits_outside _ _ _ _ (fun ⟨i, h⟩ => cvqcPrivate6_prefix_off_body n k i j h)
    exact show xor (x (bodyWire n k j)) (mask (bodyWire n k j)) = x (bodyWire n k j) by
      rw [hz, Bool.xor_false]
  have hClean (j : Fin k) : y (cleanWire n k j) = x (cleanWire n k j) := by
    have hz : mask (cleanWire n k j) = false :=
      Steane.replaceBits_outside _ _ _ _ (fun ⟨i, h⟩ => cvqcPrivate6_prefix_off_clean n k i j h)
    exact show xor (x (cleanWire n k j)) (mask (cleanWire n k j)) = x (cleanWire n k j) by
      rw [hz, Bool.xor_false]
  have hSelector : (y ∘ s = fun _ => false) ↔ x ∘ s = msgBits := by
    simp only [funext_iff, Function.comp_apply]
    constructor
    · intro h i
      have hi := h i
      change xor (x (s i)) (mask (s i)) = false at hi
      rw [show mask (s i) = msgBits i from Steane.replaceBits_inside _ _ _ _] at hi
      cases h₁ : x (s i) <;> cases h₂ : msgBits i <;> simp_all
    · intro h i
      change xor (x (s i)) (mask (s i)) = false
      rw [h i, show mask (s i) = msgBits i from Steane.replaceBits_inside _ _ _ _]
      cases msgBits i <;> rfl
  simp only [hData, hClean, blankLabels, ite_apply]
  exact if_congr Iff.rfl (if_congr hSelector rfl rfl) rfl

/-- A single fixed native circuit executes the branch named by the loaded
message, leaving every selector and scratch register in its prescribed state. -/
theorem circuit_load_run {n : ℕ} (k : ℕ) (c : Qubits k → Layered n) (msg : Str) (ψ : QState n) :
    let v : Qubits k := fun i => msg.getD i.val false
    runLayered (circuit k c)
      (loadX (List.ofFn (selectorWire n k)) msg (state k (blankLabels k ψ))) =
      state k (fun w => if w = v then runLayered (c v) ψ else 0) := by
  dsimp only
  rw [load_state, circuit_run]
  congr 1
  funext w
  by_cases h : w = (fun i : Fin k => msg.getD i.val false)
  · subst w
    simp
  · simp only [h, if_false]
    exact Steane.runLayered_zero _

/-- An arbitrary state supported on zero selector and scratch wires has the
exact blank-selector form required by the native dispatch theorem. -/
theorem exists_blank_state {n : ℕ} (k : ℕ) (φ : QState (width n k))
    (hSelector : ∀ x i, x (selectorWire n k i) = true → φ x = 0)
    (hClean : ∀ x i, x (cleanWire n k i) = true → φ x = 0) :
    ∃ ψ : QState n, φ = state k (blankLabels k ψ) := by
  let ψ (y : Qubits n) := φ (Steane.replaceBits (bodyWire n k) (fun _ => false) y)
  refine ⟨ψ, ?_⟩
  funext x
  rw [state_apply]
  by_cases hCleanBits : ∀ i, x (cleanWire n k i) = false
  · rw [if_pos hCleanBits]
    unfold blankLabels
    by_cases hLabel : x ∘ selectorWire n k = (fun _ => false)
    · rw [if_pos hLabel]
      change φ x = φ (Steane.replaceBits (bodyWire n k) (fun _ => false) (x ∘ bodyWire n k))
      apply congrArg φ
      funext i
      by_cases hi : ∃ j, bodyWire n k j = i
      · obtain ⟨j, rfl⟩ := hi
        rw [Steane.replaceBits_inside]
        rfl
      · rw [Steane.replaceBits_outside _ _ _ _ hi]
        by_cases hl : i.val < k
        · let j : Fin k := ⟨i.val, hl⟩
          have he : selectorWire n k j = i := Fin.ext rfl
          exact he ▸ congrFun hLabel j
        · have hr : k + n ≤ i.val := by
            by_contra h
            let j : Fin n := ⟨i.val - k, by omega⟩
            have he : bodyWire n k j = i := by
              apply Fin.ext
              change k + (i.val - k) = i.val
              omega
            exact hi ⟨j, he⟩
          have hp : i.val < k + n + k := i.isLt.trans_le (width_count n k).le
          let j : Fin k := ⟨i.val - (k + n), by omega⟩
          have he : cleanWire n k j = i := by
            apply Fin.ext
            change k + n + (i.val - (k + n)) = i.val
            omega
          exact he ▸ hCleanBits j
    · rw [if_neg hLabel]
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hLabel
      exact hSelector x i (Bool.eq_true_of_not_eq_false hi)
  · rw [if_neg hCleanBits]
    obtain ⟨i, hi⟩ := not_forall.mp hCleanBits
    exact hClean x i (Bool.eq_true_of_not_eq_false hi)

end QSampVerif.NativeFiniteChoice

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeGroupDilation


set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFiniteChoice
open scoped Matrix

theorem selectorScale_pow_twice (k : ℕ) : selectorScale ^ (2 * k) = (((2 : ℝ) ^ k)⁻¹ : ℂ) := by
  rw [pow_mul]
  have h : selectorScale ^ 2 = (2 : ℂ)⁻¹ := by
    unfold selectorScale
    rw [← Complex.ofReal_pow, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  simp [h, inv_pow]

def nativeGroupDilation {G : Type*} [Group G] {n k : ℕ}
    (labels : Qubits (2 * k) ≃ G × G) (word : G → Layered n) : Layered (NativeFiniteChoice.width n (2 * k)) :=
  uniformDilation (2 * k) (fun y => word ((labels y).2 * (labels y).1⁻¹))

/-- The literal native prepare-and-select circuit realizes the full regular
basis Gowers–Hatami isometry with both finite group registers. -/
theorem nativeGroupDilation_run {G : Type*} [Group G] [Fintype G] {n k : ℕ}
    (labels : Qubits (2 * k) ≃ G × G) (hCard : Fintype.card G = 2 ^ k)
    (word : G → Layered n) (f : G → Matrix (Qubits n) (Qubits n) ℂ)
    (hf : ∀ g v, runLayered (word g) v = f g *ᵥ v) (ψ : QState n) :
    runLayered (nativeGroupDilation labels word) (state (2 * k) (blankLabels (2 * k) ψ)) =
      state (2 * k) (fun y a => (groupDilation f *ᵥ ψ) (labels y, a)) := by
  rw [nativeGroupDilation, uniformDilation_run]
  congr 1
  funext y a
  rw [hf, Pi.smul_apply, groupDilation_mulVec_entry, hCard, Nat.cast_pow, Nat.cast_ofNat, selectorScale_pow_twice]
  simp [Complex.real_smul, smul_eq_mul, Complex.ofReal_inv]

theorem nativeGroupDilation_numInstr_le {G : Type*} [Group G] {n k : ℕ}
    (labels : Qubits (2 * k) ≃ G × G) (word : G → Layered n) (size : ℕ)
    (hSize : ∀ g, numInstr (word g) ≤ size) :
    numInstr (nativeGroupDilation labels word) ≤ 2 * k + 152 ^ (2 * k) * (size + 1) :=
  uniformDilation_numInstr_le _ _ size (fun _ => hSize _)

theorem extendedPauli_tag_card (n : ℕ) : Fintype.card (ExtendedPauli n) = 2 ^ (2 + 3 * n) := by
  rw [ExtendedPauli.card, pow_add, pow_mul]
  rfl

noncomputable def extendedPauliDilationLabels (n : ℕ) : Qubits (2 * (2 + 3 * n)) ≃ ExtendedPauli n × ExtendedPauli n :=
  Fintype.equivOfCardEq (by rw [Fintype.card_prod, extendedPauli_tag_card, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_bool, Nat.mul_comm 2, pow_mul, pow_two])

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeLinearCombination


set_option autoImplicit false

namespace QSampVerif.NativeFiniteChoice

open QAlgorithms QAlgorithms.Complexity NativePacket

theorem state_add {n : ℕ} (k : ℕ) (u v : Qubits k → QState n) :
    state k (fun x => u x + v x) = state k u + state k v := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change choiceFresh (fun z => state k (fun t => u (controlCons (z 0) t) + v (controlCons (z 0) t)) (Fin.tail z)) =
      choiceFresh (fun z => state k (fun t => u (controlCons (z 0) t)) (Fin.tail z)) +
        choiceFresh (fun z => state k (fun t => v (controlCons (z 0) t)) (Fin.tail z))
    simp only [ih, Pi.add_apply]
    funext x
    simp only [choiceFresh, withPacket, Pi.add_apply]
    split <;> simp

/-- The Hadamard transform on the coherent selector labels. Each label
still carries the entire data vector, with arbitrary quantum spectators. -/
noncomputable def mixLabels {n : ℕ} : (k : ℕ) → (Qubits k → QState n) → Qubits k → QState n
  | 0, v, x => v x
  | k + 1, v, x => ∑ b : Bool, hadamard (x 0) b • mixLabels k (fun t => v (controlCons b t)) (Fin.tail x)

theorem prepareUniform_mix_run {n : ℕ} (k : ℕ) (v : Qubits k → QState n) :
    runLayered (prepareUniform n k) (state k v) = state k (mixLabels k v) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    let s := width n k
    let f (x : Qubits (s + 1)) := state k (fun y => v (controlCons (x 0) y)) (Fin.tail x)
    let d := Steane.embedCircuit (afterControl s) (prepareUniform n k)
    let H : Layered (s + 1) := [[.h 0]]
    change runLayered (Steane.embedCircuit (coreWire (s + 1) 1) (d ++ H)) (choiceFresh f) =
      choiceFresh (fun x => state k (fun y => mixLabels (k + 1) v (controlCons (x 0) y)) (Fin.tail x))
    rw [show runLayered (Steane.embedCircuit (coreWire (s + 1) 1) (d ++ H)) (choiceFresh f) =
      choiceFresh (runLayered (d ++ H) f) from withPacket_embed _ _ _]
    apply congrArg choiceFresh
    rw [show runLayered (d ++ H) f = runLayered H (runLayered d f) from List.foldl_append]
    have hd (b : Bool) (x : Qubits s) : runLayered d f (controlCons b x) =
        state k (mixLabels k (fun y => v (controlCons b y))) x := by
      have hf (y : Qubits s) : f (controlCons b y) = state k (fun z => v (controlCons b z)) y := rfl
      have h := congrFun (embedAfterControl_fiber (prepareUniform n k) f b) x
      change runLayered d f (controlCons b x) = _ at h
      rw [h, funext hf, ih]
    have hh (b : Bool) (x : Qubits s) :
        runLayered H (runLayered d f) (controlCons b x) =
          state k (fun y => mixLabels (k + 1) v (controlCons b y)) x := by
      rw [show runLayered H (runLayered d f) (controlCons b x) =
        ∑ t : Bool, hadamard b t * runLayered d f (controlCons t x) from controlHadamard_run _ _ _]
      simp only [hd, Fintype.sum_bool]
      have h (y : Qubits k) : mixLabels (k + 1) v (controlCons b y) =
          hadamard b false • mixLabels k (fun t => v (controlCons false t)) y +
            hadamard b true • mixLabels k (fun t => v (controlCons true t)) y := by
        change (∑ c : Bool, hadamard b c • mixLabels k (fun t => v (controlCons c t)) y) = _
        rw [Fintype.sum_bool]
        exact add_comm _ _
      simp only [h, state_add, state_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact add_comm _ _
    funext x
    nth_rw 1 [← Fin.cons_self_tail x]
    exact hh (x 0) (Fin.tail x)

theorem mixLabels_zero {n : ℕ} (k : ℕ) (v : Qubits k → QState n) :
    mixLabels k v (fun _ => false) = selectorScale ^ k • (∑ x, v x) := by
  induction k with
  | zero =>
    have h (x : Qubits 0) : x = fun i => i.elim0 := Subsingleton.elim _ _
    simp only [mixLabels, pow_zero, one_smul, h, Finset.sum_const, Finset.card_univ,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, pow_zero]
  | succ k ih =>
    change (∑ b : Bool, hadamard false b • mixLabels k (fun t => v (controlCons b t)) (fun _ => false)) = _
    have hRow (b : Bool) : hadamard false b = selectorScale := by cases b <;> simp [hadamard, selectorScale]
    simp only [hRow, ih, smul_smul, ← pow_succ', ← Finset.smul_sum]
    congr 1
    calc
      _ = ∑ p : Bool × Qubits k, v (controlCons p.1 p.2) :=
        (Fintype.sum_prod_type (fun p : Bool × Qubits k => v (controlCons p.1 p.2))).symm
      _ = _ := ((controlSplit k).sum_comp (fun p => v (controlCons p.1 p.2))).symm.trans
        (Finset.sum_congr rfl fun x _ => congrArg v (Fin.cons_self_tail x))

def linearCombination {n : ℕ} (k : ℕ) (c : Qubits k → Layered n) : Layered (width n k) :=
  uniformDilation k c ++ prepareUniform n k

theorem linearCombination_run {n : ℕ} (k : ℕ) (c : Qubits k → Layered n) (ψ : QState n) :
    runLayered (linearCombination k c) (state k (blankLabels k ψ)) =
      state k (mixLabels k (fun x => selectorScale ^ k • runLayered (c x) ψ)) := by
  rw [linearCombination, show runLayered (uniformDilation k c ++ prepareUniform n k) (state k (blankLabels k ψ)) =
    runLayered (prepareUniform n k) (runLayered (uniformDilation k c) (state k (blankLabels k ψ))) from List.foldl_append,
    uniformDilation_run, prepareUniform_mix_run]

theorem linearCombination_zero_label {n : ℕ} (k : ℕ) (c : Qubits k → Layered n) (ψ : QState n) :
    mixLabels k (fun x => selectorScale ^ k • runLayered (c x) ψ) (fun _ => false) =
      (((2 : ℝ) ^ k)⁻¹ : ℂ) • (∑ x, runLayered (c x) ψ) := by
  rw [mixLabels_zero, ← Finset.smul_sum, smul_smul, ← pow_add, ← two_mul, selectorScale_pow_twice]

theorem linearCombination_numInstr_le {n : ℕ} (k : ℕ) (c : Qubits k → Layered n)
    (m : ℕ) (h : ∀ x, numInstr (c x) ≤ m) :
    numInstr (linearCombination k c) ≤ 2 * k + 152 ^ k * (m + 1) := by
  have hSel := uniformDilation_numInstr_le k c m h
  have hApp (u v : Layered (width n k)) : numInstr (u ++ v) = numInstr u + numInstr v := by simp [numInstr]
  rw [linearCombination, hApp, prepareUniform_numInstr]
  omega

end QSampVerif.NativeFiniteChoice

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeBlankRegister


set_option autoImplicit false

namespace QSampVerif.Steane

open QAlgorithms QAlgorithms.Complexity NativePacket NativeRoundSerializer
open scoped Classical

theorem onRegister_zero {n m : ℕ} (e : Fin n ↪ Fin m) : onRegister e (zeroState n) = zeroState m := by
  funext x
  have h : outsideZero e x ∧ x ∘ e = (fun _ => false) ↔ x = (fun _ => false) := by
    constructor
    · rintro ⟨hOutside, hInside⟩
      funext i
      by_cases he : ∃ j, e j = i
      · obtain ⟨j, rfl⟩ := he
        exact congrFun hInside j
      · exact hOutside i he
    · rintro rfl
      exact ⟨fun _ _ => rfl, rfl⟩
  unfold onRegister zeroState
  by_cases hx : outsideZero e x
  · rw [if_pos hx]
    exact if_congr (by simpa only [hx, true_and] using h) rfl rfl
  · rw [if_neg hx, if_neg (fun he => hx (h.mpr he).1)]

/-- A state supported on its initialized register is exactly its live
input amplitude extended by the other blank coordinates. -/
theorem onRegister_eq_of_blank {n m : ℕ} (e : Fin n ↪ Fin m) (ψ : QState m)
    (hBlank : ∀ x, ψ x ≠ 0 → outsideZero e x) :
    onRegister e (fun y => ψ (replaceBits e (fun _ => false) y)) = ψ := by
  funext x
  by_cases hx : outsideZero e x
  · have hReplace : replaceBits e (fun _ => false) (x ∘ e) = x := by
      funext j
      by_cases h : j ∈ Set.range e
      · obtain ⟨i,rfl⟩ := h
        exact replaceBits_inside e _ _ i
      · exact (replaceBits_outside e _ _ j h).trans (hx j h).symm
    simp only [onRegister,if_pos hx,hReplace]
  · have hZero : ψ x = 0 := by by_contra h; exact hx (hBlank x h)
    simp only [onRegister,if_neg hx,hZero]

theorem replaceBits_nested {k n m : ℕ} (e : Fin k ↪ Fin n) (f : Fin n ↪ Fin m)
    (x : Qubits m) (y : Qubits n) (z : Qubits k) :
    replaceBits f x (replaceBits e y z) = replaceBits (e.trans f) (replaceBits f x y) z := by
  funext j
  by_cases hj : j ∈ Set.range f
  · obtain ⟨i,rfl⟩ := hj
    rw [replaceBits_inside]
    by_cases hi : i ∈ Set.range e
    · obtain ⟨q,rfl⟩ := hi
      exact (replaceBits_inside e y z q).trans (replaceBits_inside (e.trans f) (replaceBits f x y) z q).symm
    · have hOff : f i ∉ Set.range (e.trans f) := fun ⟨q,hq⟩ => hi ⟨q,f.injective hq⟩
      rw [replaceBits_outside _ _ _ _ hi,replaceBits_outside _ _ _ _ hOff,replaceBits_inside]
  · have hOff : j ∉ Set.range (e.trans f) := fun ⟨q,hq⟩ => hj ⟨e q,hq⟩
    rw [replaceBits_outside _ _ _ _ hj,replaceBits_outside _ _ _ _ hOff,replaceBits_outside _ _ _ _ hj]

theorem onRegister_comp {n m p : ℕ} (e : Fin n ↪ Fin m) (f : Fin m ↪ Fin p) (ψ : QState n) :
    onRegister f (onRegister e ψ) = onRegister (e.trans f) ψ := by
  funext x
  have h : outsideZero f x ∧ outsideZero e (x ∘ f) ↔ outsideZero (e.trans f) x := by
    constructor
    · rintro ⟨hOuter, hInner⟩ i hi
      by_cases he : ∃ j, f j = i
      · obtain ⟨j, rfl⟩ := he
        exact hInner j (fun ⟨k, hk⟩ => hi ⟨k, congrArg f hk⟩)
      · exact hOuter i he
    · intro he
      constructor
      · exact fun i hi => he i (fun ⟨j, h⟩ => hi ⟨e j, h⟩)
      · exact fun i hi => he (f i) (fun ⟨j, h⟩ => hi ⟨j, f.injective h⟩)
  unfold onRegister
  by_cases hx : outsideZero f x
  · rw [if_pos hx]
    exact if_congr (by simpa only [hx, true_and] using h) rfl rfl
  · rw [if_neg hx, if_neg (fun he => hx (h.mpr he).1)]

theorem onRegister_loadX {n m : ℕ} (e : Fin n ↪ Fin m) (w : List (Fin n)) (msg : Str) (ψ : QState n) :
    loadX (w.map e) msg (onRegister e ψ) = onRegister e (loadX w msg ψ) := by
  funext x
  let y (i : Fin m) := xor (x i) (xmask (w.map e) msg i)
  change onRegister e ψ y = onRegister e (loadX w msg ψ) x
  have hOutside : outsideZero e y ↔ outsideZero e x := by
    have h (j : Fin m) (hj : ¬∃ i, e i = j) : y j = x j := by
      unfold y
      rw [xmask_outside _ _ _ _ hj, Bool.xor_false]
    exact ⟨fun l j hj => h j hj ▸ l j hj, fun l j hj => (h j hj).symm ▸ l j hj⟩
  have hData : y ∘ e = fun i => xor ((x ∘ e) i) (xmask w msg i) := by
    funext i
    change xor (x (e i)) (xmask (w.map e) msg (e i)) = _
    rw [xmask_embedded]
    rfl
  simp only [onRegister, hOutside, hData, loadX]

theorem withPacket_zero_onRegister {n p : ℕ} (ψ : QState n) :
    withPacket ψ (fun _ : Fin p => false) = onRegister (coreWire n p) ψ := by
  funext x
  have h : x ∘ packetWire n p = (fun _ => false) ↔ outsideZero (coreWire n p) x := by
    constructor
    · intro hx i hi
      have hn : n ≤ i.val := by
        by_contra hh
        exact hi ⟨⟨i.val, Nat.lt_of_not_ge hh⟩, Fin.ext rfl⟩
      let j : Fin p := ⟨i.val - n, by have := i.isLt; omega⟩
      have he : packetWire n p j = i := by
        apply Fin.ext
        change n + (i.val - n) = i.val
        omega
      exact he ▸ congrFun hx j
    · intro hx
      funext i
      apply hx
      rintro ⟨j, hj⟩
      have hVals := congrArg Fin.val hj
      change j.val = n + i.val at hVals
      have := j.isLt
      omega
  simp only [withPacket, onRegister, h]

end QSampVerif.Steane

namespace QSampVerif.NativeFiniteChoice

open QAlgorithms QAlgorithms.Complexity
open scoped Classical

theorem blankLabels_onRegister {n : ℕ} (k : ℕ) (ψ : QState n) :
    state k (blankLabels k ψ) = Steane.onRegister (bodyWire n k) ψ := by
  funext x
  rw [state_apply]
  have h : (∀ i, x (cleanWire n k i) = false) ∧ x ∘ selectorWire n k = (fun _ => false) ↔
      Steane.outsideZero (bodyWire n k) x := by
    constructor
    · rintro ⟨hClean, hSel⟩ i hi
      by_cases hl : i.val < k
      · let j : Fin k := ⟨i.val, hl⟩
        have he : selectorWire n k j = i := Fin.ext rfl
        exact he ▸ congrFun hSel j
      · have hr : k + n ≤ i.val := by
          by_contra hn
          let j : Fin n := ⟨i.val - k, by omega⟩
          have he : bodyWire n k j = i := by
            apply Fin.ext
            change k + (i.val - k) = i.val
            omega
          exact hi ⟨j, he⟩
        have hp : i.val < k + n + k := i.isLt.trans_le (width_count n k).le
        let j : Fin k := ⟨i.val - (k + n), by omega⟩
        have he : cleanWire n k j = i := by
          apply Fin.ext
          change k + n + (i.val - (k + n)) = i.val
          omega
        exact he ▸ hClean j
    · intro ho
      constructor
      · intro i
        apply ho
        rintro ⟨j, hj⟩
        have hv := congrArg Fin.val hj
        change k + j.val = k + n + i.val at hv
        have := j.isLt
        omega
      · funext i
        apply ho
        rintro ⟨j, hj⟩
        have hv := congrArg Fin.val hj
        change k + j.val = i.val at hv
        have := i.isLt
        omega
  unfold blankLabels Steane.onRegister
  by_cases hx : ∀ i, x (cleanWire n k i) = false
  · rw [if_pos hx]
    by_cases hSel : x ∘ selectorWire n k = (fun _ => false)
    · rw [if_pos hSel, if_pos (h.mp ⟨hx, hSel⟩)]
    · rw [if_neg hSel, if_neg (fun hp => hSel (h.mpr hp).2)]
      rfl
  · rw [if_neg hx, if_neg (fun hp => hx (h.mpr hp).1)]

end QSampVerif.NativeFiniteChoice

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeLinearCombinationFlag


set_option autoImplicit false

namespace QSampVerif.NativeFiniteChoice

open QAlgorithms QAlgorithms.Complexity NativePacket

private theorem cvqcPrivate10_sum_controlCons {A : Type*} [AddCommMonoid A] (k : ℕ) (f : Qubits (k + 1) → A) :
    (∑ x, f x) = ∑ b : Bool, ∑ y : Qubits k, f (controlCons b y) := by
  calc
    _ = ∑ x, f (controlCons ((controlSplit k) x).1 ((controlSplit k) x).2) :=
      Finset.sum_congr rfl fun x _ => congrArg f (Fin.cons_self_tail x).symm
    _ = ∑ p : Bool × Qubits k, f (controlCons p.1 p.2) :=
      (controlSplit k).sum_comp (fun p => f (controlCons p.1 p.2))
    _ = _ := Fintype.sum_prod_type (fun p : Bool × Qubits k => f (controlCons p.1 p.2))

theorem state_dataEvent {n : ℕ} (k : ℕ) (v : Qubits k → QState n) (event : Qubits n → Bool) :
    (∑ x : Qubits (width n k), if event (x ∘ bodyWire n k) then ‖state k v x‖ ^ 2 else 0) =
      ∑ t : Qubits k, ∑ x : Qubits n, if event x then ‖v t x‖ ^ 2 else 0 := by
  induction k with
  | zero =>
    let z : Qubits 0 := fun i => i.elim0
    have h (x : Qubits 0) : x = z := Subsingleton.elim _ _
    have hb (x : Qubits n) : x ∘ bodyWire n 0 = x := by
      funext i
      apply congrArg x
      apply Fin.ext
      exact Nat.zero_add i.val
    change (∑ x : Qubits n, if event (x ∘ bodyWire n 0) then ‖v z x‖ ^ 2 else 0) = _
    simp only [hb, h, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      pow_zero, one_nsmul]
  | succ k ih =>
    let s := width n k
    let φ : QState (s + 1) := fun z => state k (fun t => v (controlCons (z 0) t)) (Fin.tail z)
    let ok (z : Qubits (s + 1)) := event (Fin.tail z ∘ bodyWire n k)
    have hb (x : Qubits (s + 1 + 1)) :
        event (x ∘ bodyWire n (k + 1)) = ok (x ∘ coreWire (s + 1) 1) := by
      apply congrArg event
      funext i
      apply congrArg x
      apply Fin.ext
      change k + 1 + i.val = k + i.val + 1
      omega
    change (∑ x : Qubits (s + 1 + 1), if event (x ∘ bodyWire n (k + 1)) then
        ‖withPacket φ (fun _ : Fin 1 => false) x‖ ^ 2 else 0) = _
    simp only [hb]
    rw [withPacket_event, cvqcPrivate10_sum_controlCons s]
    rw [cvqcPrivate10_sum_controlCons k]
    refine Finset.sum_congr rfl fun b _ => ?_
    exact ih (fun t => v (controlCons b t))

private theorem cvqcPrivate10_withPacket_add {n packet : ℕ} (u v : QState n) (x : Qubits packet) :
    withPacket (u + v) x = withPacket u x + withPacket v x := by
  funext y
  simp only [withPacket, Pi.add_apply]
  split <;> simp

private theorem cvqcPrivate10_withPacket_smul {n packet : ℕ} (c : ℂ) (u : QState n) (x : Qubits packet) :
    withPacket (c • u) x = c • withPacket u x := by
  funext y
  simp only [withPacket, Pi.smul_apply]
  split <;> simp

private theorem cvqcPrivate10_mixLabels_withPacket {n packet : ℕ} (k : ℕ) (v : Qubits k → QState n)
    (x : Qubits packet) (b : Qubits k) :
    mixLabels k (fun j => withPacket (v j) x) b = withPacket (mixLabels k v b) x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [mixLabels, Fintype.sum_bool, ih, cvqcPrivate10_withPacket_add, cvqcPrivate10_withPacket_smul]

private def cvqcPrivate10_marker (n : ℕ) : Fin (n + 1) := packetWire n 1 0

private theorem cvqcPrivate10_marker_run {n : ℕ} (ψ : QState n) :
    runLayered [[.x (cvqcPrivate10_marker n)]] (withPacket ψ (fun _ : Fin 1 => false)) =
      withPacket ψ (fun _ : Fin 1 => true) := by
  funext x
  change (Instr.x (cvqcPrivate10_marker n)).apply (withPacket ψ (fun _ : Fin 1 => false)) x = _
  rw [x_apply_update]
  have hCore : Function.update x (cvqcPrivate10_marker n) (!x (cvqcPrivate10_marker n)) ∘ coreWire n 1 = x ∘ coreWire n 1 := by
    funext i
    have hne : coreWire n 1 i ≠ cvqcPrivate10_marker n := by
      intro he
      have h := congrArg Fin.val he
      change i.val = n + 0 at h
      have hi := i.isLt
      omega
    exact Function.update_of_ne hne _ _
  have hVal : Function.update x (cvqcPrivate10_marker n) (!x (cvqcPrivate10_marker n)) (packetWire n 1 0) = !x (cvqcPrivate10_marker n) :=
    Function.update_self _ _ _
  have hOne (h : Bool) : (Function.update x (cvqcPrivate10_marker n) (!x (cvqcPrivate10_marker n)) ∘ packetWire n 1 = fun _ => h) ↔
      (!x (cvqcPrivate10_marker n)) = h := by
    constructor
    · intro he
      have h0 := congrFun he 0
      change Function.update x (cvqcPrivate10_marker n) (!x (cvqcPrivate10_marker n)) (packetWire n 1 0) = h at h0
      rwa [hVal] at h0
    · intro he
      funext i
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      change Function.update x (cvqcPrivate10_marker n) (!x (cvqcPrivate10_marker n)) (packetWire n 1 0) = h
      rwa [hVal]
  have hTrue : (x ∘ packetWire n 1 = fun _ => true) ↔ x (cvqcPrivate10_marker n) = true := by
    constructor
    · exact fun he => congrFun he 0
    · intro he
      funext i
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      exact he
  simp only [withPacket, hCore, hOne false, hTrue]
  cases x (cvqcPrivate10_marker n) <;> rfl

private theorem cvqcPrivate10_marker_event {n : ℕ} (ψ : QState n) (b : Bool) :
    (∑ x : Qubits (n + 1), if x (cvqcPrivate10_marker n) then ‖withPacket ψ (fun _ : Fin 1 => b) x‖ ^ 2 else 0) =
      if b then bornWeight ψ else 0 := by
  have hLocal (x : Qubits (n + 1)) :
      (if x (cvqcPrivate10_marker n) then ‖withPacket ψ (fun _ : Fin 1 => b) x‖ ^ 2 else 0) =
        if b then ‖withPacket ψ (fun _ : Fin 1 => b) x‖ ^ 2 else 0 := by
    by_cases h : x ∘ packetWire n 1 = fun _ => b
    · simp [show x (cvqcPrivate10_marker n) = b from congrFun h 0]
    · simp [withPacket, h]
  simp only [hLocal]
  cases b
  · simp
  · simp only [if_true]
    simpa only [if_true, bornWeight] using withPacket_event ψ (fun _ : Fin 1 => true) (fun _ => true)

private def cvqcPrivate10_markerWords (n k : ℕ) (b : Qubits k) : Layered (n + 1) :=
  if b = (fun _ => false) then [[.x (cvqcPrivate10_marker n)]] else []

/-- A one-bit native effect measures the all-zero selector outcome after
coherently combining the chosen words. -/
def linearCombinationFlag {n : ℕ} (k : ℕ) (c : Qubits k → Layered n) : Layered (width (n + 1) k) :=
  linearCombination k (fun b => Steane.embedCircuit (coreWire n 1) (c b)) ++ circuit k (cvqcPrivate10_markerWords n k)

theorem linearCombinationFlag_numInstr_le {n : ℕ} (k : ℕ) (c : Qubits k → Layered n) (m : ℕ)
    (hSize : ∀ j, numInstr (c j) ≤ m) :
    numInstr (linearCombinationFlag k c) ≤ 2 * k + 152 ^ k * (m + 3) := by
  have hSel := linearCombination_numInstr_le k (fun j => Steane.embedCircuit (coreWire n 1) (c j)) m
    (fun j => by rw [NativeRoutedLookup.embedCircuit_numInstr]; exact hSize j)
  have hMark (j : Qubits k) : numInstr (cvqcPrivate10_markerWords n k j) ≤ 1 := by
    unfold cvqcPrivate10_markerWords
    split <;> simp [numInstr]
  have hEnd := circuit_numInstr_le k (cvqcPrivate10_markerWords n k) 1 hMark
  have hApp (u v : Layered (width (n + 1) k)) : numInstr (u ++ v) = numInstr u + numInstr v := by
    simp [numInstr]
  rw [linearCombinationFlag, hApp, show m + 3 = (m + 1) + 2 by omega, Nat.mul_add]
  simpa only [Nat.add_assoc] using Nat.add_le_add hSel hEnd

def linearCombinationFlag_answer {n : ℕ} (k : ℕ) : Fin (width (n + 1) k) :=
  bodyWire (n + 1) k (cvqcPrivate10_marker n)

theorem linearCombinationFlag_value {n : ℕ} (k : ℕ) (c : Qubits k → Layered n) (ψ : QState n) :
    (∑ x : Qubits (width (n + 1) k), if x (linearCombinationFlag_answer k) then
      ‖runLayered (linearCombinationFlag k c)
        (state k (blankLabels k (withPacket ψ (fun _ : Fin 1 => false)))) x‖ ^ 2 else 0) =
      (((2 : ℝ) ^ k)⁻¹) ^ 2 * bornWeight (∑ x, runLayered (c x) ψ) := by
  let φ (b : Qubits k) := selectorScale ^ k • runLayered (c b) ψ
  let v := mixLabels k φ
  have hAppend (a b : Layered (width (n + 1) k)) (η : QState (width (n + 1) k)) :
      runLayered (a ++ b) η = runLayered b (runLayered a η) := List.foldl_append
  have hInitial (b : Qubits k) : selectorScale ^ k • runLayered (Steane.embedCircuit (coreWire n 1) (c b))
        (withPacket ψ (fun _ : Fin 1 => false)) = withPacket (φ b) (fun _ : Fin 1 => false) := by
    rw [withPacket_embed, cvqcPrivate10_withPacket_smul]
  rw [linearCombinationFlag, hAppend, linearCombination_run]
  simp only [hInitial, cvqcPrivate10_mixLabels_withPacket, circuit_run]
  have hMarker (b : Qubits k) :
      runLayered (cvqcPrivate10_markerWords n k b) (withPacket (v b) (fun _ : Fin 1 => false)) =
        withPacket (v b) (fun _ : Fin 1 => decide (b = (fun _ => false))) := by
    unfold cvqcPrivate10_markerWords
    by_cases h : b = (fun _ => false)
    · simp only [h, if_true, decide_true]
      exact cvqcPrivate10_marker_run _
    · simp only [if_neg h, h, decide_false]
      rfl
  change (∑ x, if x (bodyWire (n + 1) k (cvqcPrivate10_marker n)) then
    ‖state k (fun b => runLayered (cvqcPrivate10_markerWords n k b) (withPacket (v b) (fun _ : Fin 1 => false))) x‖ ^ 2 else 0) = _
  simp only [hMarker]
  have h := state_dataEvent k (fun b => withPacket (v b) (fun _ : Fin 1 => decide (b = (fun _ => false))))
    (fun x => x (cvqcPrivate10_marker n))
  change (∑ x, if x (bodyWire (n + 1) k (cvqcPrivate10_marker n)) then
    ‖state k (fun b => withPacket (v b) (fun _ : Fin 1 => decide (b = (fun _ => false)))) x‖ ^ 2 else 0) = _ at h
  rw [h]
  simp only [cvqcPrivate10_marker_event, decide_eq_true_eq, Fintype.sum_ite_eq']
  change bornWeight (mixLabels k φ (fun _ => false)) = _
  rw [linearCombination_zero_label]
  have hNonneg : 0 ≤ ((2 : ℝ) ^ k)⁻¹ := inv_nonneg.mpr (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) k)
  have hNorm : ‖(((2 : ℝ) ^ k)⁻¹ : ℂ)‖ = ((2 : ℝ) ^ k)⁻¹ := by
    simpa only [Complex.ofReal_inv, Complex.ofReal_pow] using
      (Complex.norm_real (((2 : ℝ) ^ k)⁻¹)).trans (Real.norm_of_nonneg hNonneg)
  simp only [bornWeight, Pi.smul_apply, smul_eq_mul, norm_mul, hNorm, mul_pow, Finset.mul_sum]

end QSampVerif.NativeFiniteChoice

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeLinearCombinationPacket


set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativePacket NativeFiniteChoice

private theorem cvqcPrivate11_freshReport_withPacket {n : ℕ} (out : List (Fin n)) (ψ : QState n) :
    NativeForgottenReport.freshReport out ψ = withPacket ψ (fun _ => false) := by
  funext z
  have h : (∀ i : Fin out.length, z (NativeForgottenReport.reportWire n out.length i) = false) ↔
      z ∘ packetWire n out.length = (fun _ => false) := ⟨funext, congrFun⟩
  simp only [NativeForgottenReport.freshReport, withPacket, h]
  rfl

private def cvqcPrivate11_combinationWire (n saved k : ℕ) : Fin n ↪ Fin (width (n + saved + 1) k) :=
  ((coreWire n saved).trans (coreWire (n + saved) 1)).trans (bodyWire (n + saved + 1) k)

private noncomputable def cvqcPrivate11_combinationInput {n : ℕ} (out : List (Fin n)) (k : ℕ) (ψ : QState n) :
    QState (width (n + out.length + 1) k) :=
  state k (blankLabels k (withPacket (NativeForgottenReport.freshReport out ψ) (fun _ : Fin 1 => false)))

private theorem cvqcPrivate11_combinationInput_eq {n : ℕ} (out : List (Fin n)) (k : ℕ) (ψ : QState n) :
    cvqcPrivate11_combinationInput out k ψ = Steane.onRegister (cvqcPrivate11_combinationWire n out.length k) ψ := by
  unfold cvqcPrivate11_combinationInput cvqcPrivate11_combinationWire
  rw [blankLabels_onRegister, Steane.withPacket_zero_onRegister, cvqcPrivate11_freshReport_withPacket,
    Steane.withPacket_zero_onRegister, Steane.onRegister_comp, Steane.onRegister_comp]
  rfl

private def cvqcPrivate11_combinationRound {n : ℕ} (s : RoundStep n) (saved k : ℕ) : RoundStep (width (n + saved + 1) k) where
  inW := s.inW.map (cvqcPrivate11_combinationWire n saved k)
  outW := s.outW.map (cvqcPrivate11_combinationWire n saved k)
  circ := Steane.embedCircuit (cvqcPrivate11_combinationWire n saved k) s.circ

private theorem cvqcPrivate11_combinationRound_run {n : ℕ} (out : List (Fin n)) (k : ℕ) (s : RoundStep n) (msg : Str) (ψ : QState n) :
    let step := cvqcPrivate11_combinationRound s out.length k
    runLayered step.circ (loadX step.inW msg (cvqcPrivate11_combinationInput out k ψ)) =
      cvqcPrivate11_combinationInput out k (runLayered s.circ (loadX s.inW msg ψ)) := by
  simp only [cvqcPrivate11_combinationRound, cvqcPrivate11_combinationInput_eq, Steane.onRegister_loadX, Steane.run_onRegister]

/-- The native test forms a coherent uniform sum of the supplied
continuations and ignores the original first report. -/
def forgottenCombinationPacketTest {n k : ℕ} (first : RoundStep n)
    (prep : Layered n) (words : Qubits k → Layered n) : FixedPacketTest (width (n + first.outW.length + 1) k) where
  prepare := Steane.embedCircuit (cvqcPrivate11_combinationWire n first.outW.length k) prep
  first := cvqcPrivate11_combinationRound first first.outW.length k
  effect := linearCombinationFlag k (fun j => NativeForgottenReport.runWithForgottenReport first.outW (words j))
  answer := linearCombinationFlag_answer k

def forgottenCombinationPacketSizeBound {n : ℕ} (first : RoundStep n) (k K C replyLen prepSize gateCap : ℕ) : ℕ :=
  2 * (NativeFiniteChoice.width (n + first.outW.length + 1) k + NativePacket.width K C first.inW.length + replyLen) +
    2 * (K + C) + replyLen + prepSize + (2 * k + 152 ^ k * (first.outW.length + gateCap + 3)) +
    ((K + 1) * (C + 1) * (first.inW.length * 1902058) + responseLoadCost first.inW + numInstr first.circ) + 1

theorem forgottenCombinationPacketTest_size_le {n k : ℕ} (first : RoundStep n)
    (prep : Layered n) (words : Qubits k → Layered n) (K C : ℕ) (reply : Str) (replyLen gateCap : ℕ)
    (hReply : reply.length ≤ replyLen) (hSize : ∀ j, numInstr (words j) ≤ gateCap) :
    ((forgottenCombinationPacketTest first prep words).cpaProver K C reply).size ≤
      forgottenCombinationPacketSizeBound first k K C replyLen (numInstr prep) gateCap := by
  let T := forgottenCombinationPacketTest first prep words
  have hWidth : T.proverSize K C reply = NativeFiniteChoice.width (n + first.outW.length + 1) k +
      NativePacket.width K C first.inW.length + reply.length := by
    simp only [T, forgottenCombinationPacketTest, cvqcPrivate11_combinationRound, List.length_map, FixedPacketTest.proverSize,
      FixedPacketTest.dataSize, FixedPacketTest.packetSize]
  have hPrep : numInstr T.prepare = numInstr prep := NativeRoutedLookup.embedCircuit_numInstr _ _
  have hInLen : T.first.inW.length = first.inW.length := List.length_map _
  have hCirc : numInstr T.first.circ = numInstr first.circ := NativeRoutedLookup.embedCircuit_numInstr _ _
  have h := T.cpaProver_size_le K C reply
  rw [hWidth, hPrep] at h
  have hApp (p q : Layered (n + first.outW.length)) : numInstr (p ++ q) = numInstr p + numInstr q := by simp [numInstr]
  have hWord (j : Qubits k) : numInstr (NativeForgottenReport.runWithForgottenReport first.outW (words j)) ≤
      first.outW.length + gateCap := by
    rw [NativeForgottenReport.runWithForgottenReport, hApp, NativeRoutedLookup.embedCircuit_numInstr]
    exact Nat.add_le_add (NativeForgottenReport.copyReport_gate_count _) (hSize j)
  have hEffect : numInstr T.effect ≤ 2 * k + 152 ^ k * (first.outW.length + gateCap + 3) :=
    linearCombinationFlag_numInstr_le k _ _ hWord
  have hCost : responseLoadCost T.first.inW = responseLoadCost first.inW :=
    responseLoadCost_map first.inW _
  have hResp : numInstr (responseAny T.first K C) ≤
      (K + 1) * (C + 1) * (first.inW.length * 1902058) + responseLoadCost first.inW + numInstr first.circ :=
    (responseAny_numInstr_le T.first K C).trans_eq (by rw [hInLen, hCirc, hCost])
  change (T.cpaProver K C reply).size ≤ _
  unfold forgottenCombinationPacketSizeBound
  omega

private theorem cvqcPrivate11_forgottenCombination_bornWeight {n k : ℕ} (out : List (Fin n))
    (words : Qubits k → Layered n) (ψ : QState n) :
    bornWeight (∑ i, runLayered (NativeForgottenReport.runWithForgottenReport out (words i))
      (NativeForgottenReport.freshReport out ψ)) =
      ∑ r : Qubits out.length, bornWeight (∑ i, runLayered (words i) (project out r ψ)) := by
  let e : Qubits (n + out.length) ≃ Qubits n × Qubits out.length :=
    (Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl Bool)).trans (Equiv.sumArrowEquivProdArrow _ _ Bool)
  let f (p : Qubits n × Qubits out.length) : ℝ := ‖∑ i, runLayered (words i) (project out p.2 ψ) p.1‖ ^ 2
  simp only [bornWeight, Finset.sum_apply, NativeForgottenReport.runWithForgottenReport_fiber]
  rw [Fintype.sum_equiv e _ f (by intro x; rfl), Fintype.sum_prod_type]
  exact Finset.sum_comm

theorem forgottenCombinationPacketTest_value {n k : ℕ} (first : RoundStep n)
    (prep : Layered n) (words : Qubits k → Layered n) (ek ct : Str) :
    let T := forgottenCombinationPacketTest first prep words
    let ψ := runLayered first.circ (loadX first.inW (padEnc (tup [ek, ct])) (runLayered prep (zeroState n)))
    T.packetValue ek ct = (((2 : ℝ) ^ k)⁻¹)^2 *
      ∑ r : Qubits first.outW.length, bornWeight (∑ i, runLayered (words i) (project first.outW r ψ)) := by
  let w := cvqcPrivate11_combinationWire n first.outW.length k
  let φ := runLayered prep (zeroState n)
  have hPrep : runLayered (Steane.embedCircuit w prep) (zeroState (width (n + first.outW.length + 1) k)) =
      cvqcPrivate11_combinationInput first.outW k φ := by
    rw [← Steane.onRegister_zero w, Steane.run_onRegister, cvqcPrivate11_combinationInput_eq]
  dsimp only [forgottenCombinationPacketTest, FixedPacketTest.packetValue]
  rw [hPrep, cvqcPrivate11_combinationRound_run]
  have h := linearCombinationFlag_value k (fun i => NativeForgottenReport.runWithForgottenReport first.outW (words i))
    (NativeForgottenReport.freshReport first.outW (runLayered first.circ (loadX first.inW (padEnc (tup [ek, ct])) φ)))
  rw [cvqcPrivate11_forgottenCombination_bornWeight] at h
  exact h

noncomputable def encryptedCombinationMass {n k : ℕ} (S : QFHEScheme) (κ L ℓ : ℕ)
    (first : RoundStep n) (prep : Layered n) (words : Qubits k → Layered n) (q : Str) : ℝ :=
  ((2 : ℝ) ^ S.genCoins κ L)⁻¹ * ∑ g : Qubits (S.genCoins κ L),
    let keys := S.gen κ L (List.ofFn g)
    ((2 : ℝ) ^ S.encCoins κ ℓ)⁻¹ * ∑ e : Qubits (S.encCoins κ ℓ),
      let ct := S.enc κ keys.1 q (List.ofFn e)
      let ψ := runLayered first.circ (loadX first.inW (padEnc (tup [keys.2, ct])) (runLayered prep (zeroState n)))
      ∑ r : Qubits first.outW.length, bornWeight (∑ i, runLayered (words i) (project first.outW r ψ))

theorem framedCombinationMass_eq {n k : ℕ} (S : QFHEScheme) (κ L ℓ : ℕ) (first : RoundStep n)
    (prep : Layered n) (words : Qubits k → Layered n) (q : Str) :
    let ψ := runLayered prep (zeroState n)
    encryptedCombinationMass S κ L ℓ first prep words q =
      ∑ r : CompiledCHSHRecord S κ L ℓ first.outW.length,
        bornWeight (∑ i, runLayered (words i) (compiledCHSHFirstState S κ L ℓ first q ψ r)) := by
  dsimp only
  let c : ℝ := ((2 : ℝ) ^ S.genCoins κ L)⁻¹ * ((2 : ℝ) ^ S.encCoins κ ℓ)⁻¹
  have hc : 0 ≤ c := by positivity
  simp only [encryptedCombinationMass, Fintype.sum_prod_type, compiledCHSHFirstState, Finset.mul_sum, ← mul_assoc]
  refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun r _ => ?_
  let keys := S.gen κ L (List.ofFn g)
  let ct := S.enc κ keys.1 q (List.ofFn e)
  let φ := project first.outW r (runLayered first.circ
    (loadX first.inW (padEnc (tup [keys.2, ct])) (runLayered prep (zeroState n))))
  change c * bornWeight (∑ i, runLayered (words i) φ) =
    bornWeight (∑ i, runLayered (words i) (Complex.ofReal (Real.sqrt c) • φ))
  simp only [Steane.runLayered_smul, ← Finset.smul_sum, bornWeight_scaleSqrt c hc]

theorem encryptedCombinationMass_eq {n k : ℕ} (S : QFHEScheme) (κ L ℓ : ℕ) (first : RoundStep n)
    (prep : Layered n) (words : Qubits k → Layered n) (q : Str) :
    (forgottenCombinationPacketTest first prep words).encryptedPacketValue S κ L ℓ q =
      (((2 : ℝ) ^ k)⁻¹)^2 * encryptedCombinationMass S κ L ℓ first prep words q := by
  simp only [FixedPacketTest.encryptedPacketValue, encryptedCombinationMass, forgottenCombinationPacketTest_value,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro g _
  apply Finset.sum_congr rfl
  intro e _
  apply Finset.sum_congr rfl
  intro r _
  ring

/-- An exact native one-bit IND-CPA experiment switches the mass of a
coherent sum across two equal-width encrypted source questions. -/
theorem encryptedCombinationMass_hiding {n k : ℕ} (S : QFHEScheme) (κ L ℓ K C : ℕ) (first : RoundStep n)
    (prep : Layered n) (words : Qubits k → Layered n)
    (q : Bool → Str) (hLen : ∀ b, (q b).length = ℓ)
    (hCap : ∀ (b : Bool) (g : Qubits (S.genCoins κ L)) (e : Qubits (S.encCoins κ ℓ)),
      let keys := S.gen κ L (List.ofFn g)
      keys.2.length ≤ K ∧ (S.enc κ keys.1 (q b) (List.ofFn e)).length ≤ C)
    (σ η : ℝ) (hSize : (((forgottenCombinationPacketTest first prep words).cpaProver K C
      (true :: q false ++ q true)).size : ℝ) ≤ σ)
    (hSecure : ∀ P : Prover, P.Valid → (P.size : ℝ) ≤ σ → indcpaAdvantage S κ L P ≤ η) :
    |encryptedCombinationMass S κ L ℓ first prep words (q false) -
      encryptedCombinationMass S κ L ℓ first prep words (q true)| ≤ ((2 : ℝ) ^ k)^2 * η := by
  have h := (forgottenCombinationPacketTest first prep words).encryptedPacketValue_hiding S κ L ℓ K C q hLen
    hCap σ η hSize hSecure
  rw [encryptedCombinationMass_eq, encryptedCombinationMass_eq, ← mul_sub, abs_mul,
    abs_of_nonneg (sq_nonneg _)] at h
  rw [inv_pow, inv_mul_eq_div] at h
  exact (div_le_iff₀ (by positivity)).mp h |>.trans_eq (mul_comm _ _)

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_DistillationOuterCSSNode


set_option autoImplicit false

namespace QSampVerif.Distillation

open scoped Matrix

private abbrev cvqcPrivate12_Word (n : ℕ) := Fin n → ZMod 2
private abbrev cvqcPrivate12_Reports (n : ℕ) := Fin 3 → cvqcPrivate12_Word n
private abbrev cvqcPrivate12_Copies (n : ℕ) := Fin 4 → cvqcPrivate12_Word n
private abbrev cvqcPrivate12_Key (n : ℕ) := cvqcPrivate12_Word n × cvqcPrivate12_Word n

/-- The raw common-frame measured amplitude before the decoder's postselection. -/
noncomputable def rawCSSBasis {n : ℕ} (ψ : cvqcPrivate12_Copies n → ℂ) (u : cvqcPrivate12_Word n) (r : cvqcPrivate12_Reports n) : ℂ :=
  binaryWalsh (fun y => ψ (Fin.cons u (Function.update r 1 y))) (r 1)

/-- Recover the premeasurement Pauli labels from the flattened postmeasurement-basis
label. The middle measured copy is in X, and the survivor is untouched. -/
def measuredPaulisOfReport {n : ℕ} (q : cvqcPrivate12_Key (3 * n)) : MeasuredPaulis n where
  x := ![0, trapBlock q.1 0, trapBlock q.2 1, trapBlock q.1 2]
  z := ![0, trapBlock q.2 0, trapBlock q.1 1, trapBlock q.2 2]
  x_survivor := rfl
  z_survivor := rfl

private theorem cvqcPrivate12_walsh_mul_left {n : ℕ} (f : cvqcPrivate12_Word n → ℂ) (c : ℂ) (v : cvqcPrivate12_Word n) :
    binaryWalsh (fun y => c * f y) v = c * binaryWalsh f v := by
  unfold binaryWalsh
  have he (y : cvqcPrivate12_Word n) : PauliBinary.sign (v ⬝ᵥ y) * (c * f y) =
      c * (PauliBinary.sign (v ⬝ᵥ y) * f y) := by ring
  simp only [he, ← Finset.mul_sum]
  ring

/-- The sign from exchanging the two Pauli components of the middle measured copy.
It is fixed by the twirled label. -/
def measuredPauliFrameSign {n : ℕ} (q : cvqcPrivate12_Key (3 * n)) : ℂ :=
  PauliBinary.sign (trapBlock q.2 1 ⬝ᵥ trapBlock q.1 1)

private theorem cvqcPrivate12_measuredPauliFrameSign_sq {n : ℕ} (q : cvqcPrivate12_Key (3 * n)) :
    measuredPauliFrameSign q * measuredPauliFrameSign q = 1 := by
  unfold measuredPauliFrameSign
  generalize h : trapBlock q.2 1 ⬝ᵥ trapBlock q.1 1 = b
  exact (by decide : ∀ b : ZMod 2, b + b = 0) b |> (fun hb => by
    rw [← PauliBinary.sign_add, hb, PauliBinary.sign_zero])

/-- A measured-basis Pauli projection is the raw physical CSS measurement after
the corresponding premeasurement Pauli, with a fixed global sign. -/
theorem rawCSSBasis_measuredPauli {n : ℕ} (q : cvqcPrivate12_Key (3 * n)) (ψ : cvqcPrivate12_Copies n → ℂ)
    (u : cvqcPrivate12_Word n) (r : cvqcPrivate12_Reports n) :
    let P := measuredPaulisOfReport q
    rawCSSBasis (pauliCopies P.x P.z ψ) u r =
      measuredPauliFrameSign q *
        (PauliBinary.sign (q.2 ⬝ᵥ (trapJoin r + q.1)) *
          rawCSSBasis ψ u (trapBlock (trapJoin r + q.1))) := by
  dsimp only
  let a : cvqcPrivate12_Reports n := trapBlock q.1
  let z : cvqcPrivate12_Reports n := trapBlock q.2
  let P := measuredPaulisOfReport q
  let c := PauliBinary.sign (z 0 ⬝ᵥ (r 0 + a 0)) * PauliBinary.sign (z 2 ⬝ᵥ (r 2 + a 2))
  let f := fun y => ψ (Fin.cons u (Function.update (r + a) 1 y))
  have hInput (y : cvqcPrivate12_Word n) :
      pauliCopies P.x P.z ψ (Fin.cons u (Function.update r 1 y)) =
        c * (PauliBinary.sign (a 1 ⬝ᵥ (y + z 1)) * f (y + z 1)) := by
    have he : Fin.cons u (Function.update r 1 y) + P.x =
        Fin.cons u (Function.update (r + a) 1 (y + z 1)) := by
      funext j
      fin_cases j <;> simp [P, measuredPaulisOfReport, a, z, Function.update, Fin.isValue]
      all_goals rfl
    have hu : Fin.cons u (Function.update (r + a) 1 (y + z 1)) = ![u, r 0 + a 0, y + z 1, r 2 + a 2] := by
      funext j
      fin_cases j <;> simp [Function.update, Fin.isValue]
      all_goals rfl
    have hV (i : Fin 4) :
        (Fin.cons u (Function.update r 1 y) : cvqcPrivate12_Copies n) i + P.x i =
          (![u, r 0 + a 0, y + z 1, r 2 + a 2] : cvqcPrivate12_Copies n) i :=
      by simpa only [Pi.add_apply] using congrFun (he.trans hu) i
    simp only [pauliCopies, hV, he, hu, Fin.prod_univ_four, f, c]
    change PauliBinary.sign ((0 : cvqcPrivate12_Word n) ⬝ᵥ u) *
      PauliBinary.sign (z 0 ⬝ᵥ (r 0 + a 0)) *
      PauliBinary.sign (a 1 ⬝ᵥ (y + z 1)) * PauliBinary.sign (z 2 ⬝ᵥ (r 2 + a 2)) *
      ψ ![u, r 0 + a 0, y + z 1, r 2 + a 2] = _
    simp only [zero_dotProduct, PauliBinary.sign_zero, one_mul]
    ring
  have hReport : trapBlock (trapJoin r + q.1) = r + a := by
    funext j
    change trapBlock (trapJoin r) j + trapBlock q.1 j = r j + a j
    rw [trapBlock_trapJoin]
  have hDot : q.2 ⬝ᵥ (trapJoin r + q.1) =
      z 0 ⬝ᵥ (r 0 + a 0) + z 1 ⬝ᵥ (r 1 + a 1) + z 2 ⬝ᵥ (r 2 + a 2) := by
    simp only [trap_dotProduct, show ∀ j, trapBlock (trapJoin r + q.1) j = (r + a) j from congrFun hReport]
    rfl
  unfold rawCSSBasis
  change binaryWalsh (fun y => pauliCopies P.x P.z ψ (Fin.cons u (Function.update r 1 y))) (r 1) = _
  simp only [hInput, cvqcPrivate12_walsh_mul_left, binaryWalsh_xz, hReport]
  rw [hDot]
  change c * (PauliBinary.sign (r 1 ⬝ᵥ z 1) * binaryWalsh f (r 1 + a 1)) =
    PauliBinary.sign (z 1 ⬝ᵥ a 1) *
      (PauliBinary.sign (z 0 ⬝ᵥ (r 0 + a 0) + z 1 ⬝ᵥ (r 1 + a 1) + z 2 ⬝ᵥ (r 2 + a 2)) *
        binaryWalsh f (r 1 + a 1))
  have hMid : PauliBinary.sign (r 1 ⬝ᵥ z 1) =
      PauliBinary.sign (z 1 ⬝ᵥ a 1) * PauliBinary.sign (z 1 ⬝ᵥ (r 1 + a 1)) := by
    rw [← PauliBinary.sign_add, dotProduct_add, dotProduct_comm (r 1) (z 1)]
    congr 1
    let t := z 1 ⬝ᵥ a 1
    let y := z 1 ⬝ᵥ r 1
    have ht : t + t = 0 := (by decide : ∀ b : ZMod 2, b + b = 0) t
    change y = t + (y + t)
    rw [show t + (y + t) = y + (t + t) by abel, ht, add_zero]
  rw [hMid]
  simp only [PauliBinary.sign_add, c]
  ring

private theorem cvqcPrivate12_measuredWordSlice_mulVec {m : ℕ} {A : Type*} [Fintype A] [DecidableEq A]
    (y : cvqcPrivate12_Word m) (ψ : cvqcPrivate12_Word m × A → ℂ) (a : A) :
    (measuredWordSlice y *ᵥ ψ) a = ψ (y, a) := by
  change (∑ x : cvqcPrivate12_Word m × A, (if x.1 = y ∧ x.2 = a then (1 : ℂ) else 0) * ψ x) = _
  rw [Finset.sum_eq_single (y, a)]
  · simp
  · intro x _ hx
    have he : ¬ (x.1 = y ∧ x.2 = a) := fun h => hx (Prod.ext h.1 h.2)
    simp [he]
  · simp

open Classical in
/-- The fixed Pauli/retained-report branch of an arbitrary joint round acts by a
single residual matrix on the concrete accepted CSS-node output and untouched
input. The residual is shared across all plaintext refinements. -/
theorem retainedCSSNode_fromJointPauli {n : ℕ} {R S B : Type*} [Fintype S]
    (V : AddSubgroup (cvqcPrivate12_Word n)) (children : Fin 4 → cvqcPrivate12_Word n → ℂ) (spectator : S → ℂ)
    (M : Matrix (cvqcPrivate12_Word (3 * n) × (R × B)) (cvqcPrivate12_Word (3 * n) × (cvqcPrivate12_Word n × S)) ℂ)
    (q : cvqcPrivate12_Key (3 * n)) (report : R) (r : cvqcPrivate12_Reports n)
    (hAccept : r 0 ∈ V ∧ r 1 ∈ cssPhaseStabilizers V ∧ r 2 ∈ V) :
    let P := measuredPaulisOfReport q
    let ψ := (fun x : cvqcPrivate12_Copies n => ∏ j : Fin 4, children j (x j)) ∘ transversalBackward
    let input := fun x : cvqcPrivate12_Word (3 * n) × (cvqcPrivate12_Word n × S) =>
      rawCSSBasis ψ x.2.1 (trapBlock x.1) * spectator x.2.2
    let K := (retainedDecodedPauliBranch (measuredPauliCoeff M) (trapJoin r) q).submatrix
      (fun b => (report, b)) id
    K *ᵥ input = measuredPauliFrameSign q •
      (retainedPauliResidual M q report *ᵥ (fun x : cvqcPrivate12_Word n × S =>
        acceptedNode V P children r x.1 * spectator x.2)) := by
  dsimp only
  let P := measuredPaulisOfReport q
  let ψ := (fun x : cvqcPrivate12_Copies n => ∏ j : Fin 4, children j (x j)) ∘ transversalBackward
  let input := fun x : cvqcPrivate12_Word (3 * n) × (cvqcPrivate12_Word n × S) =>
    rawCSSBasis ψ x.2.1 (trapBlock x.1) * spectator x.2.2
  let target := fun x : cvqcPrivate12_Word n × S => acceptedNode V P children r x.1 * spectator x.2
  let y := trapJoin r + q.1
  let phase := PauliBinary.sign (q.2 ⬝ᵥ y)
  let σ := measuredPauliFrameSign q
  have hNode (u : cvqcPrivate12_Word n) :
      acceptedNode V P children r u = σ * (phase * rawCSSBasis ψ u (trapBlock y)) := by
    unfold acceptedNode acceptedPhysicalCSS
    rw [if_pos hAccept]
    exact rawCSSBasis_measuredPauli q ψ u r
  have hInput : phase • (measuredWordSlice y *ᵥ input) = σ • target := by
    funext x
    simp only [Pi.smul_apply, smul_eq_mul, cvqcPrivate12_measuredWordSlice_mulVec, input, target, hNode]
    simp only [← mul_assoc, show σ * σ = 1 from cvqcPrivate12_measuredPauliFrameSign_sq q, one_mul]
  rw [retainedDecodedPauliBranch_factor]
  let A := retainedPauliResidual M q report
  let C := measuredWordSlice (A := cvqcPrivate12_Word n × S) y
  change (phase • (A * C : Matrix B (cvqcPrivate12_Word (3 * n) × (cvqcPrivate12_Word n × S)) ℂ)) *ᵥ input =
    σ • (A *ᵥ target)
  calc
    _ = phase • (A *ᵥ (C *ᵥ input)) := by
      rw [Matrix.smul_mulVec]
      congr 1
      exact (Matrix.mulVec_mulVec _ _ _).symm
    _ = A *ᵥ (phase • (C *ᵥ input)) := (Matrix.mulVec_smul _ _ _).symm
    _ = _ := by rw [show phase • (C *ᵥ input) = σ • target from hInput, Matrix.mulVec_smul]

open Classical in
/-- At a cleaned node of the actual outer-history expansion, every plaintext
refinement shares one corrected residual operator. The residual acts on
arbitrary untouched data and only the scalar depends on the decoded refinement. -/
theorem retainedCSSNode_clean_outer {n : ℕ} {R S B : Type*} [Fintype S]
    (V : AddSubgroup (cvqcPrivate12_Word n)) (s : ℂ) (hs : s ≠ 0)
    (bad : Fin 4 → Bool) (hBad : parentBad bad = false)
    (children : Fin 4 → cvqcPrivate12_Word n → ℂ)
    (hClean : ∀ j, bad j = false → ∃ c : ℂ, children j = fun x => cssAmplitudes V s x * c)
    (spectator : S → ℂ)
    (M : Matrix (cvqcPrivate12_Word (3 * n) × (R × B)) (cvqcPrivate12_Word (3 * n) × (cvqcPrivate12_Word n × S)) ℂ)
    (q : cvqcPrivate12_Key (3 * n)) (report : R) (r : cvqcPrivate12_Reports n)
    (hAccept : r 0 ∈ V ∧ r 1 ∈ cssPhaseStabilizers V ∧ r 2 ∈ V) :
    let P := measuredPaulisOfReport q
    let byproduct := replacementLabels (selectedBadChild bad) P.x P.z
    let ψ := (fun x : cvqcPrivate12_Copies n => ∏ j : Fin 4, children j (x j)) ∘ transversalBackward
    let input := fun x : cvqcPrivate12_Word (3 * n) × (cvqcPrivate12_Word n × S) =>
      rawCSSBasis ψ x.2.1 (trapBlock x.1) * spectator x.2.2
    let K := (retainedDecodedPauliBranch (measuredPauliCoeff M) (trapJoin r) q).submatrix
      (fun b => (report, b)) id
    let residual := retainedPauliResidual M q report
    K *ᵥ input = (measuredPauliFrameSign q * acceptedNodeScalar V s P bad children r) •
      (residual *ᵥ rootPad byproduct (fun x : cvqcPrivate12_Word n × S => cssAmplitudes V s x.1 * spectator x.2)) := by
  dsimp only
  rw [retainedCSSNode_fromJointPauli V children spectator M q report r hAccept]
  let P := measuredPaulisOfReport q
  let b := replacementLabels (selectedBadChild bad) P.x P.z
  let c := acceptedNodeScalar V s P bad children r
  have hOutput : (fun x : cvqcPrivate12_Word n × S => acceptedNode V P children r x.1 * spectator x.2) =
      c • rootPad b (fun x : cvqcPrivate12_Word n × S => cssAmplitudes V s x.1 * spectator x.2) := by
    funext x
    rw [acceptedNode_clean_factor V s hs P bad children hBad hClean r x.1]
    simp only [c, b, rootPad, cssWithPauli, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hOutput, Matrix.mulVec_smul, smul_smul]

end QSampVerif.Distillation

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_DistillationOuterRoot


set_option autoImplicit false

namespace QSampVerif.Distillation

open scoped Matrix MatrixOrder ComplexOrder

private abbrev cvqcPrivate13_Word (m : ℕ) := Fin m → ZMod 2
private abbrev cvqcPrivate13_Key (m : ℕ) := cvqcPrivate13_Word m × cvqcPrivate13_Word m
private abbrev cvqcPrivate13_Reports (n : ℕ) := Fin 3 → cvqcPrivate13_Word n
private abbrev cvqcPrivate13_Copies (n : ℕ) := Fin 4 → cvqcPrivate13_Word n

private theorem cvqcPrivate13_refMass_nonnegative {A B : Type*} [Fintype A] [Fintype B]
    (Ω : Matrix A A ℂ) (hΩ : Ω.PosSemidef) (K : Matrix B A ℂ) : 0 ≤ refMass Ω K :=
  (RCLike.nonneg_iff.mp (hΩ.mul_mul_conjTranspose_same K).trace_nonneg).1

private theorem cvqcPrivate13_dyad_mulVec {A B : Type*} [Fintype A] (L : Matrix B A ℂ) (x : A → ℂ) :
    Matrix.vecMulVec (L *ᵥ x) (star (L *ᵥ x)) = L * Matrix.vecMulVec x (star x) * Lᴴ := by
  rw [Matrix.vecMulVec_eq Unit, Matrix.vecMulVec_eq Unit, ← Matrix.conjTranspose_replicateCol,
    ← Matrix.conjTranspose_replicateCol, Matrix.replicateCol_mulVec, Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

private theorem cvqcPrivate13_dyad_trace_re {A : Type*} [Fintype A] (ψ : A → ℂ) :
    (Matrix.vecMulVec ψ (star ψ)).trace.re = ∑ a, ‖ψ a‖ ^ 2 := by
  rw [Matrix.trace_vecMulVec]
  simp only [dotProduct, Complex.re_sum, Pi.star_apply, Complex.star_def, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, Complex.ofReal_re]

/-- Each fixed Pauli/report residual of a complete contractive round is itself
norm nonincreasing, including its action on arbitrary untouched quantum data. -/
theorem retainedPauliResidual_contract {m : ℕ} {A R B : Type*}
    [Fintype A] [Fintype R] [Fintype B] [DecidableEq A]
    (M : Matrix (cvqcPrivate13_Word m × (R × B)) (cvqcPrivate13_Word m × A) ℂ) (hM : IsKrausContraction M)
    (q : cvqcPrivate13_Key m) (r : R) (ψ : A → ℂ) :
    (∑ b, ‖(retainedPauliResidual M q r *ᵥ ψ) b‖ ^ 2) ≤ ∑ a, ‖ψ a‖ ^ 2 := by
  let Ω := Matrix.vecMulVec ψ (star ψ)
  have hΩ : Ω.PosSemidef := Matrix.posSemidef_vecMulVec_self_star ψ
  have hBudget := outerResidual_joint_reference_step (1 : Matrix (cvqcPrivate13_Word m × A) (cvqcPrivate13_Word m × A) ℂ)
    M hM Ω hΩ
  simp only [Matrix.mul_one, refMass, Matrix.one_mul, Matrix.conjTranspose_one,
    extendMeasuredReference_trace] at hBudget
  have hq : (∑ s : R, refMass Ω (retainedPauliResidual M q s)) ≤
      ∑ p : cvqcPrivate13_Key m, ∑ s : R, refMass Ω (retainedPauliResidual M p s) :=
    Finset.single_le_sum (fun p _ => Finset.sum_nonneg fun s _ =>
      cvqcPrivate13_refMass_nonnegative Ω hΩ (retainedPauliResidual M p s)) (Finset.mem_univ q)
  have hr : refMass Ω (retainedPauliResidual M q r) ≤
      ∑ s : R, refMass Ω (retainedPauliResidual M q s) :=
    Finset.single_le_sum (fun s _ => cvqcPrivate13_refMass_nonnegative Ω hΩ (retainedPauliResidual M q s))
      (Finset.mem_univ r)
  have h := hr.trans (hq.trans hBudget)
  unfold refMass at h
  rw [← cvqcPrivate13_dyad_mulVec, cvqcPrivate13_dyad_trace_re, cvqcPrivate13_dyad_trace_re] at h
  exact h

/-- At a fixed final retained report, apply the actual projected map of its joint
Pauli branch to the four previously replayed subtree states. -/
noncomputable def acceptedOuterRootBranch {n h : ℕ} {R S B : Type*} [Fintype S]
    (V : AddSubgroup (cvqcPrivate13_Word n)) (s : ℂ) (children : Fin 4 → CSSOuterTree n h)
    (K : LeafOperators n (h + 1)) (aux : S → ℂ)
    (M : Matrix (cvqcPrivate13_Word (3 * n) × (R × B)) (cvqcPrivate13_Word (3 * n) × (cvqcPrivate13_Word n × S)) ℂ)
    (q : cvqcPrivate13_Key (3 * n)) (report : R) (r : TreeReports n (h + 1)) : B → ℂ :=
  open Classical in
  let r₀ : cvqcPrivate13_Reports n := r.2
  let ψ := (fun x : cvqcPrivate13_Copies n => ∏ j : Fin 4,
    framedTree V s ((children j).instantiate (cssAmplitudes V s) (K j)) (r.1 j) (x j)) ∘ transversalBackward
  let input := fun x : cvqcPrivate13_Word (3 * n) × (cvqcPrivate13_Word n × S) => rawCSSBasis ψ x.2.1 (trapBlock x.1) * aux x.2.2
  let branch := (retainedDecodedPauliBranch (measuredPauliCoeff M) (trapJoin r₀) q).submatrix
    (fun b => (report, b)) id
  if r₀ 0 ∈ V ∧ r₀ 1 ∈ cssPhaseStabilizers V ∧ r₀ 2 ∈ V then branch *ᵥ input else 0

/-- The concrete retained root branch coherently matches the raw CSS tree output.
All earlier raw reports remain part of the branch index. -/
theorem acceptedOuterRootBranch_eq_replay {n h : ℕ} {R S B : Type*} [Fintype S]
    (V : AddSubgroup (cvqcPrivate13_Word n)) (s : ℂ) (children : Fin 4 → CSSOuterTree n h)
    (K : LeafOperators n (h + 1)) (aux : S → ℂ)
    (M : Matrix (cvqcPrivate13_Word (3 * n) × (R × B)) (cvqcPrivate13_Word (3 * n) × (cvqcPrivate13_Word n × S)) ℂ)
    (q : cvqcPrivate13_Key (3 * n)) (report : R) (r : TreeReports n (h + 1)) :
    let H := CSSOuterTree.node (measuredPaulisOfReport q) children
    let T := H.instantiate (cssAmplitudes V s) K
    acceptedOuterRootBranch V s children K aux M q report r =
      measuredPauliFrameSign q • (retainedPauliResidual M q report *ᵥ
        (fun x : cvqcPrivate13_Word n × S => rawTreeRoot V s T r x.1 * aux x.2)) := by
  classical
  dsimp only
  unfold acceptedOuterRootBranch
  dsimp only
  split
  · rename_i hAccept
    exact retainedCSSNode_fromJointPauli V _ aux M q report r.2 hAccept
  · rename_i hAccept
    simp [rawTreeRoot, CSSOuterTree.instantiate, acceptedNode, acceptedPhysicalCSS, hAccept]
    change 0 = measuredPauliFrameSign q • (retainedPauliResidual M q report *ᵥ (0 : cvqcPrivate13_Word n × S → ℂ))
    simp

private theorem cvqcPrivate13_frameSign_dyad {n : ℕ} {B : Type*} (q : cvqcPrivate13_Key (3 * n)) (ψ : B → ℂ) :
    Matrix.vecMulVec (measuredPauliFrameSign q • ψ) (star (measuredPauliFrameSign q • ψ)) =
      Matrix.vecMulVec ψ (star ψ) := by
  let t := trapBlock q.2 1 ⬝ᵥ trapBlock q.1 1
  obtain ht | ht := (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) t
  all_goals
    ext i j
    simp [Matrix.vecMulVec_apply, measuredPauliFrameSign, show trapBlock q.2 1 ⬝ᵥ trapBlock q.1 1 = t from rfl, ht]

private theorem cvqcPrivate13_rootPad_zero {n : ℕ} {S : Type*} (ψ : cvqcPrivate13_Word n × S → ℂ) :
    rootPad (0, 0) ψ = ψ := by
  funext x
  simp [rootPad]

open Classical in
/-- At the concrete final twirled report, summing every inner Kraus and measurement
refinement below the exact whole-leaf threshold yields a single ciphertext residual
acting on the ideal root and auxiliary state. -/
theorem acceptedOuterRootBranch_density {n h : ℕ} {R S B J : Type*}
    [Fintype R] [Fintype S] [Fintype B] [Fintype J]
    (V : AddSubgroup (cvqcPrivate13_Word n)) (s : ℂ) (hs : s ≠ 0)
    (hNorm : vectorWeight (cssAmplitudes V s) = 1)
    (children : Fin 4 → CSSOuterTree n h) (K : J → LeafOperators n (h + 1))
    (aux : S → ℂ)
    (M : Matrix (cvqcPrivate13_Word (3 * n) × (R × B)) (cvqcPrivate13_Word (3 * n) × (cvqcPrivate13_Word n × S)) ℂ)
    (hM : IsKrausContraction M) (q : cvqcPrivate13_Key (3 * n)) (report : R)
    (hLeaves : (CSSOuterTree.node (measuredPaulisOfReport q) children).supportTree.badLeafCount < 2 ^ (h + 1))
    (hKraus : let H := CSSOuterTree.node (measuredPaulisOfReport q) children
      (∑ a, (H.jointOperator (K a))ᴴ * H.jointOperator (K a)) ≤ 1) :
    let H := CSSOuterTree.node (measuredPaulisOfReport q) children
    let T := fun a => H.instantiate (cssAmplitudes V s) (K a)
    let mass := ∑ a, treeMass V s (T a)
    let residual := residualWithRootPauli (retainedPauliResidual M q report) H.rootReplacement
    let target := residual *ᵥ (fun x : cvqcPrivate13_Word n × S => cssAmplitudes V s x.1 * aux x.2)
    let out := fun a r => acceptedOuterRootBranch V s children (K a) aux M q report r
    (∑ a, ∑ r : TreeReports n (h + 1), Matrix.vecMulVec (out a r) (star (out a r))) =
      (mass : ℂ) • Matrix.vecMulVec target (star target) ∧ 0 ≤ mass ∧ mass ≤ 1 := by
  dsimp only
  let H := CSSOuterTree.node (measuredPaulisOfReport q) children
  obtain ⟨_, h0, h1, hd⟩ := H.correlated_ciphertext_density_below_threshold V s hs hNorm hLeaves K
    hKraus (retainedPauliResidual M q report) (retainedPauliResidual_contract M hM q report) aux
  have hD := hd (0, 0)
  dsimp only at hD
  simp only [cvqcPrivate13_rootPad_zero] at hD
  refine ⟨?_, h0, h1⟩
  simp only [acceptedOuterRootBranch_eq_replay, cvqcPrivate13_frameSign_dyad]
  exact hD

end QSampVerif.Distillation

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_DistillationOuterPaddedRoot


set_option autoImplicit false

namespace QSampVerif.Distillation

open scoped Matrix MatrixOrder ComplexOrder

private abbrev cvqcPrivate14_Word (m : ℕ) := Fin m → ZMod 2
private abbrev cvqcPrivate14_Key (m : ℕ) := cvqcPrivate14_Word m × cvqcPrivate14_Word m
private abbrev cvqcPrivate14_Copies (n : ℕ) := Fin 4 → cvqcPrivate14_Word n
private abbrev cvqcPrivate14_Reports (n : ℕ) := Fin 3 → cvqcPrivate14_Word n

private theorem cvqcPrivate14_measuredWordSlice_eval {m : ℕ} {A : Type*} [Fintype A] [DecidableEq A]
    (y : cvqcPrivate14_Word m) (ψ : cvqcPrivate14_Word m × A → ℂ) :
    measuredWordSlice y *ᵥ ψ = fun a => ψ (y, a) := by
  funext a
  change (∑ x : cvqcPrivate14_Word m × A, (if x.1 = y ∧ x.2 = a then (1 : ℂ) else 0) * ψ x) = _
  rw [Finset.sum_eq_single (y, a)]
  · simp
  · intro x _ hx
    have he : ¬ (x.1 = y ∧ x.2 = a) := fun h => hx (Prod.ext h.1 h.2)
    simp [he]
  · simp

private theorem cvqcPrivate14_sign_frame_square {n : ℕ} (q : cvqcPrivate14_Key (3 * n)) :
    measuredPauliFrameSign q * measuredPauliFrameSign q = 1 := by
  unfold measuredPauliFrameSign
  rw [← PauliBinary.sign_add, (by decide : ∀ c : ZMod 2, c + c = 0), PauliBinary.sign_zero]

/-- Project the actual twirled joint node, keeping the survivor pad independent
of the consumed measured-basis pad. -/
noncomputable def acceptedPaddedCSSNodeBranch {n : ℕ} {R S B : Type*} [Fintype S]
    (V : AddSubgroup (cvqcPrivate14_Word n)) (children : Fin 4 → cvqcPrivate14_Word n → ℂ) (aux : S → ℂ) (p : cvqcPrivate14_Key n)
    (M : Matrix (cvqcPrivate14_Word (3 * n) × (R × B)) (cvqcPrivate14_Word (3 * n) × (cvqcPrivate14_Word n × S)) ℂ)
    (q : cvqcPrivate14_Key (3 * n)) (report : R) (r : cvqcPrivate14_Reports n) : B → ℂ :=
  open Classical in
  let ψ := (fun x : cvqcPrivate14_Copies n => ∏ j : Fin 4, children j (x j)) ∘ transversalBackward
  let input := fun x : cvqcPrivate14_Word (3 * n) × (cvqcPrivate14_Word n × S) =>
    rootPad p (fun a : cvqcPrivate14_Word n × S => rawCSSBasis ψ a.1 (trapBlock x.1) * aux a.2) x.2
  let branch := (retainedDecodedPauliBranch (measuredPauliCoeff M) (trapJoin r) q).submatrix
    (fun b => (report, b)) id
  if r 0 ∈ V ∧ r 1 ∈ cssPhaseStabilizers V ∧ r 2 ∈ V then branch *ᵥ input else 0

/-- The exact physical twirled report agrees with the accepted node and retained
live pad, with a fixed outer sign. -/
theorem acceptedPaddedCSSNodeBranch_eq {n : ℕ} {R S B : Type*} [Fintype S]
    (V : AddSubgroup (cvqcPrivate14_Word n)) (children : Fin 4 → cvqcPrivate14_Word n → ℂ) (aux : S → ℂ) (p : cvqcPrivate14_Key n)
    (M : Matrix (cvqcPrivate14_Word (3 * n) × (R × B)) (cvqcPrivate14_Word (3 * n) × (cvqcPrivate14_Word n × S)) ℂ)
    (q : cvqcPrivate14_Key (3 * n)) (report : R) (r : cvqcPrivate14_Reports n) :
    acceptedPaddedCSSNodeBranch V children aux p M q report r =
      measuredPauliFrameSign q • (retainedPauliResidual M q report *ᵥ rootPad p
        (fun x : cvqcPrivate14_Word n × S => acceptedNode V (measuredPaulisOfReport q) children r x.1 * aux x.2)) := by
  classical
  unfold acceptedPaddedCSSNodeBranch
  dsimp only
  split
  · rename_i hAccept
    let ψ := (fun x : cvqcPrivate14_Copies n => ∏ j : Fin 4, children j (x j)) ∘ transversalBackward
    let input := fun x : cvqcPrivate14_Word (3 * n) × (cvqcPrivate14_Word n × S) =>
      rootPad p (fun a : cvqcPrivate14_Word n × S => rawCSSBasis ψ a.1 (trapBlock x.1) * aux a.2) x.2
    let y := trapJoin r + q.1
    let σ := measuredPauliFrameSign q
    let η := PauliBinary.sign (q.2 ⬝ᵥ y)
    let A := retainedPauliResidual M q report
    let C := measuredWordSlice (A := cvqcPrivate14_Word n × S) y
    let target := rootPad p (fun x : cvqcPrivate14_Word n × S =>
      acceptedNode V (measuredPaulisOfReport q) children r x.1 * aux x.2)
    have hNode (u : cvqcPrivate14_Word n) :
        acceptedNode V (measuredPaulisOfReport q) children r u =
          σ * (η * rawCSSBasis ψ u (trapBlock y)) := by
      unfold acceptedNode acceptedPhysicalCSS
      rw [if_pos hAccept]
      exact rawCSSBasis_measuredPauli q ψ u r
    have hInput : η • (C *ᵥ input) = σ • target := by
      rw [show C *ᵥ input = (fun a => input (y, a)) from cvqcPrivate14_measuredWordSlice_eval y input]
      funext x
      simp only [Pi.smul_apply, smul_eq_mul, input, target, rootPad, hNode,
        ← mul_assoc]
      have he : σ * σ = 1 := cvqcPrivate14_sign_frame_square q
      rw [mul_comm σ (PauliBinary.sign (p.2 ⬝ᵥ (x.1 + p.1))),
        mul_assoc (PauliBinary.sign (p.2 ⬝ᵥ (x.1 + p.1))) σ σ, he, mul_one]
      ring
    rw [retainedDecodedPauliBranch_factor]
    change (η • (A * C : Matrix B (cvqcPrivate14_Word (3 * n) × (cvqcPrivate14_Word n × S)) ℂ)) *ᵥ input =
      σ • (A *ᵥ target)
    calc
      _ = η • (A *ᵥ (C *ᵥ input)) := by
        rw [Matrix.smul_mulVec]
        congr 1
        exact (Matrix.mulVec_mulVec _ _ _).symm
      _ = A *ᵥ (η • (C *ᵥ input)) := (Matrix.mulVec_smul _ _ _).symm
      _ = _ := by rw [hInput, Matrix.mulVec_smul]
  · rename_i hAccept
    have hp : rootPad p (0 : cvqcPrivate14_Word n × S → ℂ) = 0 := by funext x; simp [rootPad]
    simp [acceptedNode, acceptedPhysicalCSS, hAccept]
    rw [show (fun _ : cvqcPrivate14_Word n × S => (0 : ℂ)) = 0 from rfl, hp, Matrix.mulVec_zero, smul_zero]

/-- The final joint report acts on the tree's already-replayed children. -/
noncomputable def acceptedPaddedOuterRootBranch {n h : ℕ} {R S B : Type*} [Fintype S]
    (V : AddSubgroup (cvqcPrivate14_Word n)) (s : ℂ) (children : Fin 4 → CSSOuterTree n h)
    (K : LeafOperators n (h + 1)) (aux : S → ℂ) (p : cvqcPrivate14_Key n)
    (M : Matrix (cvqcPrivate14_Word (3 * n) × (R × B)) (cvqcPrivate14_Word (3 * n) × (cvqcPrivate14_Word n × S)) ℂ)
    (q : cvqcPrivate14_Key (3 * n)) (report : R) (r : TreeReports n (h + 1)) : B → ℂ :=
  acceptedPaddedCSSNodeBranch V
    (fun j => framedTree V s ((children j).instantiate (cssAmplitudes V s) (K j)) (r.1 j))
    aux p M q report r.2

/-- Keep the root pad through the final actual projection of every plaintext
measurement refinement. -/
theorem acceptedPaddedOuterRootBranch_eq_replay {n h : ℕ} {R S B : Type*} [Fintype S]
    (V : AddSubgroup (cvqcPrivate14_Word n)) (s : ℂ) (children : Fin 4 → CSSOuterTree n h)
    (K : LeafOperators n (h + 1)) (aux : S → ℂ) (p : cvqcPrivate14_Key n)
    (M : Matrix (cvqcPrivate14_Word (3 * n) × (R × B)) (cvqcPrivate14_Word (3 * n) × (cvqcPrivate14_Word n × S)) ℂ)
    (q : cvqcPrivate14_Key (3 * n)) (report : R) (r : TreeReports n (h + 1)) :
    let H := CSSOuterTree.node (measuredPaulisOfReport q) children
    let T := H.instantiate (cssAmplitudes V s) K
    acceptedPaddedOuterRootBranch V s children K aux p M q report r =
      measuredPauliFrameSign q • (retainedPauliResidual M q report *ᵥ rootPad p
        (fun x : cvqcPrivate14_Word n × S => rawTreeRoot V s T r x.1 * aux x.2)) :=
  acceptedPaddedCSSNodeBranch_eq V
    (fun j => framedTree V s ((children j).instantiate (cssAmplitudes V s) (K j)) (r.1 j))
    aux p M q report r.2

private theorem cvqcPrivate14_signFrame_dyad {n : ℕ} {B : Type*} (q : cvqcPrivate14_Key (3 * n)) (ψ : B → ℂ) :
    Matrix.vecMulVec (measuredPauliFrameSign q • ψ) (star (measuredPauliFrameSign q • ψ)) =
      Matrix.vecMulVec ψ (star ψ) := by
  let t := trapBlock q.2 1 ⬝ᵥ trapBlock q.1 1
  obtain ht | ht := (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) t
  all_goals
    ext i j
    simp [Matrix.vecMulVec_apply, measuredPauliFrameSign, show trapBlock q.2 1 ⬝ᵥ trapBlock q.1 1 = t from rfl, ht]

open Classical in
/-- Below threshold the complete accepted output of the actual final retained
Pauli/report branch is a scalar times one key-independent ciphertext residual.
The equation holds for each retained root pad, allowing its classical register
to remain in the final state. -/
theorem acceptedPaddedOuterRootBranch_density {n h : ℕ} {R S B J : Type*}
    [Fintype R] [Fintype S] [Fintype B] [Fintype J]
    (V : AddSubgroup (cvqcPrivate14_Word n)) (s : ℂ) (hs : s ≠ 0)
    (hNorm : vectorWeight (cssAmplitudes V s) = 1)
    (children : Fin 4 → CSSOuterTree n h) (K : J → LeafOperators n (h + 1))
    (aux : S → ℂ)
    (M : Matrix (cvqcPrivate14_Word (3 * n) × (R × B)) (cvqcPrivate14_Word (3 * n) × (cvqcPrivate14_Word n × S)) ℂ)
    (hM : IsKrausContraction M) (q : cvqcPrivate14_Key (3 * n)) (report : R)
    (hLeaves : (CSSOuterTree.node (measuredPaulisOfReport q) children).supportTree.badLeafCount < 2 ^ (h + 1))
    (hKraus : let H := CSSOuterTree.node (measuredPaulisOfReport q) children
      (∑ a, (H.jointOperator (K a))ᴴ * H.jointOperator (K a)) ≤ 1) (p : cvqcPrivate14_Key n) :
    let H := CSSOuterTree.node (measuredPaulisOfReport q) children
    let T := fun a => H.instantiate (cssAmplitudes V s) (K a)
    let mass := ∑ a, treeMass V s (T a)
    let residual := residualWithRootPauli (retainedPauliResidual M q report) H.rootReplacement
    let target := residual *ᵥ rootPad p (fun x : cvqcPrivate14_Word n × S => cssAmplitudes V s x.1 * aux x.2)
    let out := fun a r => acceptedPaddedOuterRootBranch V s children (K a) aux p M q report r
    (∑ a, ∑ r : TreeReports n (h + 1), Matrix.vecMulVec (out a r) (star (out a r))) =
      (mass : ℂ) • Matrix.vecMulVec target (star target) ∧ 0 ≤ mass ∧ mass ≤ 1 := by
  dsimp only
  let H := CSSOuterTree.node (measuredPaulisOfReport q) children
  obtain ⟨_, h0, h1, hd⟩ := H.correlated_ciphertext_density_below_threshold V s hs hNorm hLeaves K
    hKraus (retainedPauliResidual M q report) (retainedPauliResidual_contract M hM q report) aux
  refine ⟨?_, h0, h1⟩
  simp only [acceptedPaddedOuterRootBranch_eq_replay, cvqcPrivate14_signFrame_dyad]
  exact hd p

end QSampVerif.Distillation

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_DistillationOperatorReplay


set_option autoImplicit false

namespace QSampVerif.Distillation

open scoped Matrix

private abbrev cvqcPrivate15_Word (n : ℕ) := Fin n → ZMod 2
private abbrev cvqcPrivate15_Key (n : ℕ) := cvqcPrivate15_Word n × cvqcPrivate15_Word n
private abbrev cvqcPrivate15_Reports (n : ℕ) := Fin 3 → cvqcPrivate15_Word n

noncomputable def amplitudeDensity {B : Type*} (x : B → ℂ) : Matrix B B ℂ :=
  Matrix.vecMulVec x (star x)

theorem amplitudeDensity_sign {B : Type*} (c : ZMod 2) (x : B → ℂ) :
    amplitudeDensity (PauliBinary.sign c • x) = amplitudeDensity x := by
  obtain hc | hc := (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) c
  all_goals
    ext i j
    simp [amplitudeDensity, Matrix.vecMulVec_apply, hc]

private theorem cvqcPrivate15_rootPad_smul {n : ℕ} {S : Type*} (p : cvqcPrivate15_Key n) (c : ℂ) (x : cvqcPrivate15_Word n × S → ℂ) :
    rootPad p (c • x) = c • rootPad p x := by
  funext y
  simp [rootPad, mul_left_comm]

/-- Record the fixed joint residual. A good parent carries its Pauli byproduct
outside the plaintext frame. A bad parent keeps the original residual. -/
noncomputable def framedNodeResidual {n : ℕ} {R S B : Type*} [Fintype S] (bad : Fin 4 → Bool)
    (M : Matrix (cvqcPrivate15_Word (3 * n) × (R × B)) (cvqcPrivate15_Word (3 * n) × (cvqcPrivate15_Word n × S)) ℂ)
    (q : cvqcPrivate15_Key (3 * n)) (report : R) : Matrix B (cvqcPrivate15_Word n × S) ℂ :=
  let P := measuredPaulisOfReport q
  if parentBad bad then retainedPauliResidual M q report
  else residualWithRootPauli (retainedPauliResidual M q report)
    (replacementLabels (selectedBadChild bad) P.x P.z)

/-- The exact output density of the joint node is a product-body refinement
under the outgoing independent live pad, followed by its single fixed residual.
The assertion holds for every decoded report, including rejected reports. -/
theorem acceptedPaddedCSSNode_framed {n : ℕ} {R S B : Type*} [Fintype S]
    (V : AddSubgroup (cvqcPrivate15_Word n)) (s : ℂ) (hs : s ≠ 0) (bad : Fin 4 → Bool)
    (children : Fin 4 → cvqcPrivate15_Word n → ℂ)
    (hClean : ∀ j, bad j = false → ∃ c : ℂ, children j = fun x => cssAmplitudes V s x * c)
    (aux : S → ℂ) (p : cvqcPrivate15_Key n)
    (M : Matrix (cvqcPrivate15_Word (3 * n) × (R × B)) (cvqcPrivate15_Word (3 * n) × (cvqcPrivate15_Word n × S)) ℂ)
    (q : cvqcPrivate15_Key (3 * n)) (report : R) (r : cvqcPrivate15_Reports n) :
    amplitudeDensity (acceptedPaddedCSSNodeBranch V children aux p M q report r) =
      amplitudeDensity (framedNodeResidual bad M q report *ᵥ rootPad p (fun x : cvqcPrivate15_Word n × S =>
        framedNode V s (measuredPaulisOfReport q) bad children r x.1 * aux x.2)) := by
  rw [acceptedPaddedCSSNodeBranch_eq, measuredPauliFrameSign, amplitudeDensity_sign]
  let P := measuredPaulisOfReport q
  let Q := replacementLabels (selectedBadChild bad) P.x P.z
  let R₀ := retainedPauliResidual M q report
  cases hBad : parentBad bad
  · have hFact (u : cvqcPrivate15_Word n) := acceptedNode_clean_factor V s hs P bad children hBad hClean r u
    have hBody : (fun x : cvqcPrivate15_Word n × S => acceptedNode V P children r x.1 * aux x.2) =
        rootPad Q (fun x : cvqcPrivate15_Word n × S => framedNode V s P bad children r x.1 * aux x.2) := by
      funext x
      rw [hFact x.1]
      simp only [framedNode, hBad, Bool.false_eq_true, ↓reduceIte, rootPad, cssWithPauli, Q]
      ring
    change amplitudeDensity (R₀ *ᵥ rootPad p (fun x : cvqcPrivate15_Word n × S => acceptedNode V P children r x.1 * aux x.2)) =
      amplitudeDensity (framedNodeResidual bad M q report *ᵥ rootPad p _)
    have hRes : framedNodeResidual bad M q report = residualWithRootPauli R₀ Q := by
      simp only [framedNodeResidual, hBad, Bool.false_eq_true, ↓reduceIte, Q, P, R₀]
    rw [hBody, hRes, rootPad_commute Q p, Matrix.mulVec_smul, residualWithRootPauli_apply,
      padCharacter, amplitudeDensity_sign]
  · simp only [framedNodeResidual, framedNode, hBad, ↓reduceIte]

/-- Pull the previous history's joint operator through the prescribed honest
isometry and into the argument of the next complete round operation. -/
theorem carriedOperator_transport {A D B : Type*} [Fintype A] [Fintype D] [DecidableEq A]
    (W : Matrix D A ℂ) (hW : Wᴴ * W = 1) (G : Matrix A A ℂ) (M : Matrix B D ℂ) (ψ : A → ℂ) :
    (M * (W * G * Wᴴ)) *ᵥ (W *ᵥ ψ) = M *ᵥ (W *ᵥ (G *ᵥ ψ)) := by
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  congr 1
  calc
    _ = M * W * G * (Wᴴ * W) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hW, Matrix.mul_one]

/-- Recursively compute the single carried ciphertext operator at every outer
history prefix. The attack can depend on all earlier retained raw reports.
The support, circuit and current Pauli label determine the correction. -/
noncomputable def replayOuterOperator {n : ℕ} {R : Type*} (S : ℕ → Type*)
    [∀ k, Fintype (S k)]
    (initial : Matrix (cvqcPrivate15_Word n × S 0) (cvqcPrivate15_Word n × S 0) ℂ)
    (transport : ∀ k, Matrix (cvqcPrivate15_Word (3 * n) × (cvqcPrivate15_Word n × S (k + 1))) (cvqcPrivate15_Word n × S k) ℂ)
    (attack : ∀ k, (Fin k → R) →
      Matrix (cvqcPrivate15_Word (3 * n) × (R × (cvqcPrivate15_Word n × S (k + 1)))) (cvqcPrivate15_Word (3 * n) × (cvqcPrivate15_Word n × S (k + 1))) ℂ)
    (bad : ℕ → Fin 4 → Bool) :
    (k : ℕ) → (Fin k → cvqcPrivate15_Key (3 * n) × R) → Matrix (cvqcPrivate15_Word n × S k) (cvqcPrivate15_Word n × S k) ℂ
  | 0, _ => initial
  | k + 1, path =>
    let p := Fin.init path
    let previous := replayOuterOperator S initial transport attack bad k p
    let q := path (Fin.last k)
    let W := transport k
    let M := attack k (fun j => (p j).2) * (W * previous * Wᴴ)
    framedNodeResidual (bad k) M q.1 q.2

/-- The operator from a full prefix implements its actual accepted joint
projection on the next four factors, with the surviving pad still in place.
This applies at every chronological node, for arbitrary earlier ciphertext
reports, Pauli labels, and untouched registers. -/
theorem replayOuterOperator_actual_step {n : ℕ} {R : Type*} (S : ℕ → Type*) [∀ k, Fintype (S k)]
    (initial : Matrix (cvqcPrivate15_Word n × S 0) (cvqcPrivate15_Word n × S 0) ℂ)
    (transport : ∀ k, Matrix (cvqcPrivate15_Word (3 * n) × (cvqcPrivate15_Word n × S (k + 1))) (cvqcPrivate15_Word n × S k) ℂ)
    (attack : ∀ k, (Fin k → R) →
      Matrix (cvqcPrivate15_Word (3 * n) × (R × (cvqcPrivate15_Word n × S (k + 1)))) (cvqcPrivate15_Word (3 * n) × (cvqcPrivate15_Word n × S (k + 1))) ℂ)
    (bad : ℕ → Fin 4 → Bool) (k : ℕ) (history : Fin k → cvqcPrivate15_Key (3 * n) × R)
    (V : AddSubgroup (cvqcPrivate15_Word n)) (s : ℂ) (hs : s ≠ 0)
    (children : Fin 4 → cvqcPrivate15_Word n → ℂ)
    (hClean : ∀ j, bad k j = false → ∃ c : ℂ, children j = fun x => cssAmplitudes V s x * c)
    (aux : S (k + 1) → ℂ) (p : cvqcPrivate15_Key n) (q : cvqcPrivate15_Key (3 * n)) (report : R) (r : cvqcPrivate15_Reports n) :
    let previous := replayOuterOperator S initial transport attack bad k history
    let W := transport k
    let M := attack k (fun j => (history j).2) * (W * previous * Wᴴ)
    let next := replayOuterOperator S initial transport attack bad (k + 1) (Fin.snoc history (q, report))
    amplitudeDensity (acceptedPaddedCSSNodeBranch V children aux p M q report r) =
      amplitudeDensity (next *ᵥ rootPad p (fun x : cvqcPrivate15_Word n × S (k + 1) =>
        framedNode V s (measuredPaulisOfReport q) (bad k) children r x.1 * aux x.2)) := by
  dsimp only
  simp only [replayOuterOperator, Fin.init_snoc, Fin.snoc_last]
  exact acceptedPaddedCSSNode_framed V s hs (bad k) children hClean aux p _ q report r

end QSampVerif.Distillation

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_FiniteProgramChoice


set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity
open HonestSourceEval UnaryTupleArithmetic

/-- Select one of a fixed finite family of certified programs. Every program
receives the same payload, and a unary index chooses the returned string. -/
theorem finiteProgramChoice_polytime {n : ℕ} (p : Fin n → Str → Str)
    (hp : ∀ i, PolyTimeComputable (p i)) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ i : Fin n, ∀ payload : Str,
      f (tup [unary i.val, payload]) = p i payload := by
  obtain ⟨select, hSelect, hs⟩ := TranscriptFieldSelector.extractFieldWithIndex_polytime
  choose field hField hF using (fun i : Fin 2 => tupField_polytime i)
  let frame := TicketWordAssembly.affineField 1 0
  let programs := List.ofFn p
  let outputs (w : Str) := tup (programs.map fun q => q w)
  have hOutputs : PolyTimeComputable outputs := by
    apply tuple_polytime programs
    intro q hq
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hq
    exact hp i
  refine ⟨fun w => select (frame (field 0 w) ++ outputs (field 1 w)),
    hSelect.comp (((TicketWordAssembly.affineField_polytime _ _).comp (hField 0)).append
      (hOutputs.comp (hField 1))), ?_⟩
  intro i payload
  let t := tup (List.ofFn (![unary i.val, payload] : Fin 2 → Str))
  have h₀ : field 0 t = unary i.val := hF 0 _
  have h₁ : field 1 t = payload := hF 1 _
  have hFrame : frame (unary i.val) = encNat i.val := by
    unfold frame
    rw [TicketWordAssembly.affineField_spec, Nat.one_mul, Nat.add_zero]
  let all := programs.map fun q => q payload
  have hi : i.val < all.length := by simp [all, programs]
  have hSplit : all = all.take i.val ++ all[i.val] :: all.drop (i.val + 1) := by
    rw [← List.drop_eq_getElem_cons hi, List.take_append_drop]
  have hLen : (all.take i.val).length = i.val := by simp [min_eq_left hi.le]
  have hValue : all[i.val] = p i payload := by simp [all, programs]
  change select (frame (field 0 t) ++ outputs (field 1 t)) = _
  rw [h₀, h₁, hFrame]
  change select (encNat i.val ++ tup all) = _
  conv_lhs => rw [hSplit]
  rw [hValue]
  have h := hs (all.take i.val) (p i payload) (tup (all.drop (i.val + 1)))
  rw [hLen] at h
  simpa only [tup, List.flatMap_append, List.flatMap_cons, List.append_assoc] using h

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_DistillationReplayBudget


set_option autoImplicit false

namespace QSampVerif.Distillation

open scoped Matrix Kronecker MatrixOrder ComplexOrder

private abbrev cvqcPrivate17_Word (n : ℕ) := Fin n → ZMod 2
private abbrev cvqcPrivate17_Key (n : ℕ) := cvqcPrivate17_Word n × cvqcPrivate17_Word n

private theorem cvqcPrivate17_word_self_add {n : ℕ} (x : cvqcPrivate17_Word n) : x + x = 0 := by
  funext j
  exact (by decide : ∀ a : ZMod 2, a + a = 0) (x j)

private theorem cvqcPrivate17_sign_self_adjoint (x : ZMod 2) : star (PauliBinary.sign x) = PauliBinary.sign x := by
  obtain hx | hx := (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) x
  all_goals simp [hx]

private theorem cvqcPrivate17_sign_square (x : ZMod 2) : PauliBinary.sign x * PauliBinary.sign x = 1 := by
  rw [← PauliBinary.sign_add, (by decide : ∀ a : ZMod 2, a + a = 0), PauliBinary.sign_zero]

/-- Physical (XZ) matrix for a word pad, with the same order as the replay. -/
def wordPadMatrix {n : ℕ} (p : cvqcPrivate17_Key n) : Matrix (cvqcPrivate17_Word n) (cvqcPrivate17_Word n) ℂ :=
  (Equiv.addRight p.1).permMatrix ℂ * Matrix.diagonal (fun x => PauliBinary.sign (p.2 ⬝ᵥ x))

theorem wordPadMatrix_entry {n : ℕ} (p : cvqcPrivate17_Key n) (u x : cvqcPrivate17_Word n) :
    wordPadMatrix p u x = if x = u + p.1 then PauliBinary.sign (p.2 ⬝ᵥ x) else 0 := by
  unfold wordPadMatrix Equiv.Perm.permMatrix
  rw [PEquiv.toMatrix_toPEquiv_mul]
  simp [Matrix.submatrix_apply, Matrix.diagonal_apply, eq_comm]
  split_ifs with h <;> simp [h]

/-- The carried byproduct is unitary on the distinguished surviving word. -/
theorem wordPadMatrix_unitary {n : ℕ} (p : cvqcPrivate17_Key n) :
    wordPadMatrix p * (wordPadMatrix p)ᴴ = 1 := by
  let E := Equiv.addRight p.1
  let P := E.permMatrix ℂ
  let D := Matrix.diagonal (fun x => PauliBinary.sign (p.2 ⬝ᵥ x))
  have hDAdj : Dᴴ = D := by
    unfold D
    rw [Matrix.diagonal_conjTranspose]
    congr 1
    funext i
    exact cvqcPrivate17_sign_self_adjoint _
  have hD : D * D = 1 := by
    unfold D
    rw [Matrix.diagonal_mul_diagonal]
    simp only [cvqcPrivate17_sign_square, Matrix.diagonal_one]
  have hP : P * Pᴴ = 1 := by
    unfold P
    rw [Matrix.conjTranspose_permMatrix, ← Matrix.permMatrix_mul, inv_mul_cancel, Matrix.permMatrix_one]
  change (P * D) * (P * D)ᴴ = _
  rw [Matrix.conjTranspose_mul, hDAdj, Matrix.mul_assoc P D _, ← Matrix.mul_assoc D D, hD,
    Matrix.one_mul, hP]

private theorem cvqcPrivate17_residualWithRootPauli_mul {n : ℕ} {S B : Type*} [Fintype S] [DecidableEq S]
    (A : Matrix B (cvqcPrivate17_Word n × S) ℂ) (p : cvqcPrivate17_Key n) :
    residualWithRootPauli A p = A * (wordPadMatrix p ⊗ₖ (1 : Matrix S S ℂ)) := by
  ext b x
  rw [Matrix.mul_apply]
  symm
  rw [Finset.sum_eq_single (x.1 + p.1, x.2)]
  · have hx : x.1 = x.1 + p.1 + p.1 := by rw [add_assoc, cvqcPrivate17_word_self_add, add_zero]
    simp only [Matrix.kroneckerMap_apply, wordPadMatrix_entry, if_pos hx, Matrix.one_apply_eq, mul_one,
      residualWithRootPauli, Matrix.of_apply]
  · intro y _ hy
    have hAux : ¬ (x.1 = y.1 + p.1 ∧ y.2 = x.2) := by
      intro h
      apply hy
      apply Prod.ext
      · rw [h.1, add_assoc, cvqcPrivate17_word_self_add, add_zero]
      · exact h.2
    simp only [Matrix.kroneckerMap_apply, wordPadMatrix_entry, Matrix.one_apply]
    by_cases hShift : x.1 = y.1 + p.1
    · have hNe : y.2 ≠ x.2 := fun hn => hAux ⟨hShift, hn⟩
      simp [hNe]
    · simp [hShift]
  · simp

/-- Absorbing the fixed survivor Pauli does not change the outer
weight under the paper's maximally mixed live reference. -/
theorem residualWithRootPauli_refMass {n : ℕ} {S B : Type*} [Fintype S] [Fintype B] [DecidableEq S]
    (Ω : Matrix S S ℂ) (A : Matrix B (cvqcPrivate17_Word n × S) ℂ) (p : cvqcPrivate17_Key n) :
    refMass (liveReference (cvqcPrivate17_Word n) Ω) (residualWithRootPauli A p) =
      refMass (liveReference (cvqcPrivate17_Word n) Ω) A := by
  let P := wordPadMatrix p ⊗ₖ (1 : Matrix S S ℂ)
  rw [cvqcPrivate17_residualWithRootPauli_mul]
  change refMass (liveReference (cvqcPrivate17_Word n) Ω) (A * P) = _
  have h := liveReference_unitary (wordPadMatrix p) (wordPadMatrix_unitary p) Ω
  unfold refMass
  rw [Matrix.conjTranspose_mul]
  have ht : A * P * liveReference (cvqcPrivate17_Word n) Ω * (Pᴴ * Aᴴ) =
      A * (P * liveReference (cvqcPrivate17_Word n) Ω * Pᴴ) * Aᴴ := by simp only [Matrix.mul_assoc]
  rw [ht, show P * liveReference (cvqcPrivate17_Word n) Ω * Pᴴ = liveReference (cvqcPrivate17_Word n) Ω from h]

/-- Absorbing the fixed Pauli correction does not change the outer weight
of a decoded distillation branch. -/
theorem framedNodeResidual_refMass {n : ℕ} {R S B : Type*} [Fintype S] [Fintype B] [DecidableEq S]
    (Ω : Matrix S S ℂ) (bad : Fin 4 → Bool)
    (M : Matrix (cvqcPrivate17_Word (3 * n) × (R × B)) (cvqcPrivate17_Word (3 * n) × (cvqcPrivate17_Word n × S)) ℂ)
    (q : cvqcPrivate17_Key (3 * n)) (report : R) :
    refMass (extendMeasuredReference n Ω) (framedNodeResidual bad M q report) =
      refMass (extendMeasuredReference n Ω) (retainedPauliResidual M q report) := by
  unfold framedNodeResidual
  dsimp only
  split
  · rfl
  · exact residualWithRootPauli_refMass Ω _ _

private def cvqcPrivate17_appendHistory {I : Type*} (k : ℕ) : ((Fin k → I) × I) ≃ (Fin (k + 1) → I) where
  toFun r := Fin.snoc r.1 r.2
  invFun r := (Fin.init r, r (Fin.last k))
  left_inv r := Prod.ext (Fin.init_snoc (α := fun _ => I) r.2 r.1)
    (Fin.snoc_last (α := fun _ => I) r.2 r.1)
  right_inv := Fin.snoc_init_self

/-- The outer operators of the actual operator-aware replay obey the joint
reference bound after summing every retained raw report and twirled label.
The reference equation is the exact live-wire transport identity. -/
theorem replayOuterOperator_joint_budget {n rounds : ℕ} {R : Type*} [Fintype R]
    (S : ℕ → Type*) [∀ k, Fintype (S k)] [∀ k, DecidableEq (S k)]
    (initial : Matrix (cvqcPrivate17_Word n × S 0) (cvqcPrivate17_Word n × S 0) ℂ)
    (transport : ∀ k, Matrix (cvqcPrivate17_Word (3 * n) × (cvqcPrivate17_Word n × S (k + 1))) (cvqcPrivate17_Word n × S k) ℂ)
    (attack : ∀ k, (Fin k → R) →
      Matrix (cvqcPrivate17_Word (3 * n) × (R × (cvqcPrivate17_Word n × S (k + 1)))) (cvqcPrivate17_Word (3 * n) × (cvqcPrivate17_Word n × S (k + 1))) ℂ)
    (bad : ℕ → Fin 4 → Bool)
    (Ω : ∀ k, Matrix (S k) (S k) ℂ) (hΩ : ∀ k, (Ω k).PosSemidef)
    (hIso : ∀ k, k < rounds → (transport k)ᴴ * transport k = 1)
    (hAttack : ∀ k, k < rounds → ∀ reports, IsKrausContraction (attack k reports))
    (hReference : ∀ k, k < rounds →
      transport k * extendMeasuredReference n (Ω k) * (transport k)ᴴ =
        extendMeasuredReference (3 * n) (extendMeasuredReference n (Ω (k + 1)))) :
    (∑ path : Fin rounds → cvqcPrivate17_Key (3 * n) × R,
      refMass (extendMeasuredReference n (Ω rounds))
        (replayOuterOperator S initial transport attack bad rounds path)) ≤
      refMass (extendMeasuredReference n (Ω 0)) initial := by
  let w := fun k path => refMass (extendMeasuredReference n (Ω k))
    (replayOuterOperator S initial transport attack bad k path)
  have hRound (k : ℕ) (hk : k < rounds) (past : Fin k → cvqcPrivate17_Key (3 * n) × R) :
      (∑ next : cvqcPrivate17_Key (3 * n) × R, w (k + 1) (Fin.snoc past next)) ≤ w k past := by
    rw [Fintype.sum_prod_type]
    simp only [w, replayOuterOperator, Fin.init_snoc, Fin.snoc_last, framedNodeResidual_refMass]
    exact outerResidual_joint_reference_transport (transport k) (hIso k hk) _ _
      (hAttack k hk (fun j => (past j).2)) _ (extendMeasuredReference_pos (Ω (k + 1)) (hΩ (k + 1)))
      _ (hReference k hk)
  have hAll (k : ℕ) (hk : k ≤ rounds) : (∑ path : Fin k → cvqcPrivate17_Key (3 * n) × R, w k path) ≤ w 0 Fin.elim0 := by
    induction k with
    | zero =>
      simp only [Fintype.sum_unique]
      rw [Subsingleton.elim (default : Fin 0 → cvqcPrivate17_Key (3 * n) × R) Fin.elim0]
    | succ k ih =>
      rw [← Equiv.sum_comp (cvqcPrivate17_appendHistory k) (w (k + 1)), Fintype.sum_prod_type]
      exact (Finset.sum_le_sum fun p _ => hRound k hk p).trans (ih (Nat.le_of_succ_le hk))
  exact hAll rounds (Nat.le_refl rounds)

private theorem cvqcPrivate17_dotProduct_self_weight {A : Type*} [Fintype A] (x : A → ℂ) :
    star x ⬝ᵥ x = ((∑ i, ‖x i‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro i _
  change star (x i) * x i = _
  rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private theorem cvqcPrivate17_isKraus_of_weight_le {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A]
    (K : Matrix B A ℂ) (hK : ∀ x, (∑ i, ‖(K *ᵥ x) i‖ ^ 2) ≤ ∑ j, ‖x j‖ ^ 2) :
    IsKrausContraction K := by
  apply Matrix.le_iff.mpr
  apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
  constructor
  · change (1 - Kᴴ * K)ᴴ = _
    simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose]
  · intro x
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, ← Matrix.star_mulVec, cvqcPrivate17_dotProduct_self_weight, cvqcPrivate17_dotProduct_self_weight,
      ← Complex.ofReal_sub]
    exact (RCLike.ofReal_nonneg (K := ℂ)).mpr (sub_nonneg.mpr (hK x))

/-- Each fixed accepted report and byproduct yields a contraction on all inputs. -/
theorem framedNodeResidual_contract {n : ℕ} {R S B : Type*}
    [Fintype S] [Fintype R] [Fintype B] [DecidableEq S]
    (bad : Fin 4 → Bool) (M : Matrix (cvqcPrivate17_Word (3 * n) × (R × B)) (cvqcPrivate17_Word (3 * n) × (cvqcPrivate17_Word n × S)) ℂ)
    (hM : IsKrausContraction M) (q : cvqcPrivate17_Key (3 * n)) (report : R) :
    IsKrausContraction (framedNodeResidual bad M q report) := by
  have hR := cvqcPrivate17_isKraus_of_weight_le (retainedPauliResidual M q report)
    (retainedPauliResidual_contract M hM q report)
  unfold framedNodeResidual
  dsimp only
  split
  · exact hR
  · rw [cvqcPrivate17_residualWithRootPauli_mul]
    let P := measuredPaulisOfReport q
    let Q := replacementLabels (selectedBadChild bad) P.x P.z
    have hQ : IsKrausContraction (wordPadMatrix Q) :=
      (mul_eq_one_comm.mp (wordPadMatrix_unitary Q)).le
    exact IsKrausContraction.mul _ _ hR (IsKrausContraction.kronecker_one _ hQ)

private theorem cvqcPrivate17_isometry_adjoint_contract {A D : Type*} [Fintype A] [Fintype D]
    [DecidableEq A] [DecidableEq D] (W : Matrix D A ℂ) (hW : Wᴴ * W = 1) :
    IsKrausContraction Wᴴ := by
  apply Matrix.le_iff.mpr
  rw [Matrix.conjTranspose_conjTranspose]
  let P := W * Wᴴ
  change ((1 : Matrix D D ℂ) - P).PosSemidef
  have hp : Pᴴ = P := by
    simp only [P, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hp2 : P * P = P := by
    dsimp only [P]
    calc
      _ = W * (Wᴴ * W) * Wᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hW, Matrix.mul_one]
  have hSquare : (1 - P)ᴴ * (1 - P) = 1 - P := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hp, Matrix.sub_mul, Matrix.mul_sub P,
      Matrix.one_mul, Matrix.mul_one, hp2, sub_self, sub_zero]
  rw [← hSquare]
  exact Matrix.posSemidef_conjTranspose_mul_self _

/-- Every outer-history operator remains contractive, even before the joint
reference budget is used to sum those histories. -/
theorem replayOuterOperator_contract {n rounds : ℕ} {R : Type*} [Fintype R]
    (S : ℕ → Type*) [∀ k, Fintype (S k)] [∀ k, DecidableEq (S k)]
    (initial : Matrix (cvqcPrivate17_Word n × S 0) (cvqcPrivate17_Word n × S 0) ℂ)
    (transport : ∀ k, Matrix (cvqcPrivate17_Word (3 * n) × (cvqcPrivate17_Word n × S (k + 1))) (cvqcPrivate17_Word n × S k) ℂ)
    (attack : ∀ k, (Fin k → R) →
      Matrix (cvqcPrivate17_Word (3 * n) × (R × (cvqcPrivate17_Word n × S (k + 1)))) (cvqcPrivate17_Word (3 * n) × (cvqcPrivate17_Word n × S (k + 1))) ℂ)
    (bad : ℕ → Fin 4 → Bool) (hInitial : IsKrausContraction initial)
    (hIso : ∀ k, k < rounds → (transport k)ᴴ * transport k = 1)
    (hAttack : ∀ k, k < rounds → ∀ reports, IsKrausContraction (attack k reports))
    (path : Fin rounds → cvqcPrivate17_Key (3 * n) × R) :
    IsKrausContraction (replayOuterOperator S initial transport attack bad rounds path) := by
  have hAll (k : ℕ) (hk : k ≤ rounds) (history : Fin k → cvqcPrivate17_Key (3 * n) × R) :
      IsKrausContraction (replayOuterOperator S initial transport attack bad k history) := by
    induction k with
    | zero => exact hInitial
    | succ k ih =>
      rw [replayOuterOperator]
      apply framedNodeResidual_contract
      apply IsKrausContraction.mul _ _ (hAttack k hk _)
      apply IsKrausContraction.mul _ _ _ (cvqcPrivate17_isometry_adjoint_contract _ (hIso k hk))
      apply IsKrausContraction.mul _ _ ((hIso k hk).le)
      exact ih (Nat.le_of_succ_le hk) (Fin.init history)
  exact hAll rounds (Nat.le_refl rounds) path

end QSampVerif.Distillation

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_UnaryTupleLookup


set_option autoImplicit false

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval

/-- The variable-index tuple selector with an ordinary two-field input. -/
theorem unaryTupleLookup_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (items : List Str) (i : ℕ) (h : i < items.length),
      f (tup [unary i, tup items]) = items[i] := by
  obtain ⟨read, hRead, hR⟩ := TranscriptFieldSelector.extractFieldWithIndex_polytime
  choose field hField hF using (fun j : Fin 2 => tupField_polytime j)
  let frame := TicketWordAssembly.affineField 1 0
  refine ⟨fun w => read (frame (field 0 w) ++ field 1 w),
    hRead.comp (((TicketWordAssembly.affineField_polytime _ _).comp (hField 0)).append (hField 1)), ?_⟩
  intro items i hi
  let w := tup [unary i, tup items]
  have h₀ : field 0 w = unary i := hF 0 ![unary i, tup items]
  have h₁ : field 1 w = tup items := hF 1 ![unary i, tup items]
  have hFrame : frame (unary i) = encNat i := by
    unfold frame
    rw [TicketWordAssembly.affineField_spec, Nat.one_mul, Nat.add_zero]
  have hTake : (items.take i).length = i := by simp [Nat.min_eq_left hi.le]
  have hSplit : items = items.take i ++ items[i] :: items.drop (i+1) := by
    rw [← List.drop_eq_getElem_cons hi, List.take_append_drop]
  change read (frame (field 0 w) ++ field 1 w) = _
  rw [h₀, h₁, hFrame]
  conv_lhs => rw [hSplit]
  have he := hR (items.take i) items[i] (tup (items.drop (i+1)))
  rw [hTake] at he
  simpa only [tup, List.flatMap_append, List.flatMap_cons, List.append_assoc] using he

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_BrickworkEdgeStream


set_option autoImplicit false

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic

namespace BrickworkEdge

def encode : BrickworkEdge → Str
  | .vertical row column => tup [[false],unary row,unary column]
  | .horizontal row column => tup [[true],unary row,unary column]

end BrickworkEdge

private theorem cvqcPrivate19_residueReadout_polytime (m : ℕ) [NeZero m] (read : ZMod m → Str) :
    PolyTimeComputable (fun (w : Str) => read (w.length : ZMod m)) := by
  let incr (r : ZMod m) (_ : Bool) := r + 1
  have hFold (w : Str) (r : ZMod m) : w.foldl incr r = r + (w.length : ZMod m) := by
    induction w generalizing r with
    | nil => simp
    | cons b w ih =>
      rw [List.foldl_cons,ih]
      simp [incr,Nat.cast_succ,add_comm,add_left_comm]
  have hEq : (fun (w : Str) => read (w.foldl incr 0)) = fun w => read (w.length : ZMod m) := by
    funext w
    rw [hFold,zero_add]
  rw [← hEq]
  exact FiniteStateReadout.polytime incr read 0

theorem brickworkVertical_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ row column : ℕ, f (tup [unary row,unary column]) = unary (brickworkVertical row column).toNat := by
  choose field hField hF using (fun j : Fin 2 => tupField_polytime j)
  let rowParity (w : Str) := [decide ((w.length : ZMod 2).val = 0)]
  let colFlags (w : Str) := [decide ((w.length : ZMod 8).val = 2 ∨ (w.length : ZMod 8).val = 4),
    decide ((w.length : ZMod 8).val = 6),decide ((w.length : ZMod 8).val = 0)]
  let positive (w : Str) := [w.foldl (fun (_ : Bool) _ => true) false]
  let calcFlag (w : Str) := unary ((if w.getD 0 false then w.getD 1 false
    else w.getD 2 false || (w.getD 3 false && w.getD 4 false)) : Bool).toNat
  have hRow : PolyTimeComputable rowParity := cvqcPrivate19_residueReadout_polytime 2 (fun r => [decide (r.val = 0)])
  have hCol : PolyTimeComputable colFlags := cvqcPrivate19_residueReadout_polytime 8 (fun r =>
    [decide (r.val = 2 ∨ r.val = 4),decide (r.val = 6),decide (r.val = 0)])
  have hPos : PolyTimeComputable positive := FiniteStateReadout.polytime (fun (_ : Bool) _ => true) (fun b => [b]) false
  obtain ⟨pick,hPick,hp⟩ := FiniteStateReadout.bounded_polytime 5 calcFlag
  let flags (w : Str) := rowParity (field 0 w) ++ colFlags (field 1 w) ++ positive (field 1 w)
  refine ⟨pick ∘ flags,hPick.comp (((hRow.comp (hField 0)).append (hCol.comp (hField 1))).append
    (hPos.comp (hField 1))),?_⟩
  intro row column
  let w := tup [unary row,unary column]
  have h₀ : field 0 w = unary row := hF 0 ![unary row,unary column]
  have h₁ : field 1 w = unary column := hF 1 ![unary row,unary column]
  have hPosEq : positive (unary column) = [decide (column ≠ 0)] := by
    have hTrue (s : Str) : s.foldl (fun (_ : Bool) _ => true) true = true := by
      induction s with
      | nil => rfl
      | cons _ _ ih => exact ih
    cases column with
    | zero => rfl
    | succ n => simp [positive,unary,List.replicate_succ,hTrue]
  have hFlags : flags w = [decide (row%2 = 0),decide (column%8 = 2 ∨ column%8 = 4),
      decide (column%8 = 6),decide (column%8 = 0),decide (column ≠ 0)] := by
    dsimp only [flags]
    rw [h₀,h₁,hPosEq]
    simp only [rowParity,colFlags,unary,List.length_replicate,ZMod.val_natCast]
    rfl
  change pick (flags w) = _
  rw [hFlags,hp _ (by rfl)]
  dsimp [calcFlag]
  by_cases h : row%2 = 0
  · simp [brickworkVertical,h]
  · simp [brickworkVertical,h]

/-- Generate the exact public edge list in polynomial time. A vertical
matching precedes all horizontal edges of its column. -/
theorem brickworkEdgesWord_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (rows columns : ℕ), f (tup [unary rows,unary columns]) = tup ((brickworkEdges rows columns).map BrickworkEdge.encode) := by
  obtain ⟨test,hTest,ht⟩ := brickworkVertical_polytime
  obtain ⟨lookup,hLookup,hl⟩ := unaryTupleLookup_polytime
  obtain ⟨countV,hCountV,hv⟩ := sub (argument (0 : Fin 3)) (constant 1)
  obtain ⟨countH,hCountH,hh⟩ := ifLt (add (argument (2 : Fin 3)) (constant 1)) (argument 1)
    (argument 0) (constant 0)
  choose field hField hF using (fun j : Fin 2 => tupField_polytime j)
  let row := field 1
  let column := field 0
  let address (w : Str) := tup [row w,column w]
  have hAddr : PolyTimeComputable address := (hField 1).tup2 (hField 0)
  let tag (b : Bool) := StringTransducers.rewriteBits (selfDelim [b]) [] (fun b => [b])
  have hTag (b : Bool) : PolyTimeComputable (tag b) := StringTransducers.rewriteBits_polytime ..
  let record (b : Bool) := selfDelim ∘ tag b ∘ address
  have hRecord (b : Bool) : PolyTimeComputable (record b) :=
    StringTransducers.selfDelim_polytime.comp ((hTag b).comp hAddr)
  let options (w : Str) := selfDelim [] ++ selfDelim (record false w)
  have hOptions : PolyTimeComputable options := (StringTransducers.prepend_polytime _).comp
    (StringTransducers.selfDelim_polytime.comp (hRecord false))
  let candidate (w : Str) := lookup (tup [test (address w),options w])
  have hCandidate : PolyTimeComputable candidate := hLookup.comp ((hTest.comp hAddr).tup2 hOptions)
  obtain ⟨vertical,hVertical,hvs⟩ := NativeTemplateStream.indexedRows_polytime hCandidate
  obtain ⟨horizontal,hHorizontal,hhs⟩ := NativeTemplateStream.indexedRows_polytime (hRecord true)
  let geometry (w : Str) := field 0 w ++ selfDelim (field 1 w)
  have hGeo : PolyTimeComputable geometry := (hField 0).append (StringTransducers.selfDelim_polytime.comp (hField 1))
  let vInput (w : Str) := tup [field 1 w,countV (geometry w)]
  let hInput (w : Str) := tup [field 1 w,countH (geometry w)]
  have hvInput : PolyTimeComputable vInput := (hField 1).tup2 (hCountV.comp hGeo)
  have hhInput : PolyTimeComputable hInput := (hField 1).tup2 (hCountH.comp hGeo)
  let sweep (w : Str) := vertical (vInput w) ++ horizontal (hInput w)
  have hSweep : PolyTimeComputable sweep := (hVertical.comp hvInput).append (hHorizontal.comp hhInput)
  obtain ⟨run,hRun,hr⟩ := NativeTemplateStream.indexedRows_polytime hSweep
  let pack (w : Str) := tup [w,field 1 w]
  have hId : PolyTimeComputable (id : Str → Str) := by
    have hEq : StringTransducers.rewriteBits [] [] (fun b => [b]) = (id : Str → Str) := by
      funext w
      simp [StringTransducers.rewriteBits]
    exact hEq ▸ StringTransducers.rewriteBits_polytime ..
  refine ⟨run ∘ pack,hRun.comp (hId.tup2 (hField 1)),?_⟩
  intro rows columns
  let head := tup [unary rows,unary columns]
  have hHeader : field 1 head = unary columns := hF 1 ![unary rows,unary columns]
  change run (tup [head,field 1 head]) = _
  rw [hHeader,hr]
  have hRecordEq (b : Bool) (r c : ℕ) : record b (tup [unary c,unary r]) =
      selfDelim ((if b then BrickworkEdge.horizontal r c else BrickworkEdge.vertical r c).encode) := by
    have h₀ : field 0 (tup [unary c,unary r]) = unary c := hF 0 ![unary c,unary r]
    have h₁ : field 1 (tup [unary c,unary r]) = unary r := hF 1 ![unary c,unary r]
    change selfDelim (tag b (tup [field 1 (tup [unary c,unary r]),field 0 (tup [unary c,unary r])])) = _
    rw [h₀,h₁]
    cases b <;> simp [tag,tup,StringTransducers.rewriteBits,BrickworkEdge.encode]
  have hCandidateEq (r c : ℕ) : candidate (tup [unary c,unary r]) =
      if brickworkVertical r c then selfDelim ((BrickworkEdge.vertical r c).encode) else [] := by
    let w := tup [unary c,unary r]
    have h₀ : column w = unary c := hF 0 ![unary c,unary r]
    have h₁ : row w = unary r := hF 1 ![unary c,unary r]
    have hOpt : options w = tup [[],selfDelim ((BrickworkEdge.vertical r c).encode)] := by
      rw [show options w = selfDelim [] ++ selfDelim (record false w) from rfl,hRecordEq]
      simp [tup]
    change lookup (tup [test (tup [row w,column w]),options w]) = _
    rw [h₀,h₁,ht,hOpt]
    cases hb : brickworkVertical r c
    · exact hl _ 0 (by change 0 < 2; decide)
    · exact hl _ 1 (by change 1 < 2; decide)
  have hCol (c : ℕ) : sweep (tup [head,unary c]) = tup ((brickworkColumnEdges rows columns c).map BrickworkEdge.encode) := by
    let w := tup [head,unary c]
    have h₀ : field 0 w = head := hF 0 ![head,unary c]
    have h₁ : field 1 w = unary c := hF 1 ![head,unary c]
    have hG : geometry w = input (![rows,columns,c] : Fin 3 → ℕ) := by
      change field 0 w ++ selfDelim (field 1 w) = _
      rw [h₀,h₁]
      simp [head,input,tup,List.append_assoc]
    change vertical (tup [field 1 w,countV (geometry w)]) ++ horizontal (tup [field 1 w,countH (geometry w)]) = _
    rw [h₁,hG,hv,hh,hvs,hhs]
    change ((List.range (rows-1)).flatMap fun r => candidate (tup [unary c,unary r])) ++
      ((List.range (if c+1 < columns then rows else 0)).flatMap fun r => record true (tup [unary c,unary r])) = _
    simp only [hCandidateEq,hRecordEq,if_true]
    simp only [brickworkColumnEdges,List.map_append,tup,List.flatMap_append,List.flatMap_map]
    have hVert (l : List ℕ) :
        (l.flatMap fun r => if brickworkVertical r c then selfDelim (BrickworkEdge.encode (.vertical r c)) else []) =
          (l.filter fun r => brickworkVertical r c).flatMap (fun r => selfDelim (BrickworkEdge.encode (.vertical r c))) := by
      induction l with
      | nil => rfl
      | cons r l ih => cases h : brickworkVertical r c <;> simp [h,ih]
    rw [hVert]
    by_cases h : c+1 < columns <;> simp [h,List.flatMap_map]
  change (List.range columns).flatMap (fun c => sweep (tup [head,unary c])) = _
  simp only [hCol]
  simp only [brickworkEdges,tup,List.map_flatMap,List.flatMap_assoc]

/-- The public edge count is a polynomial-time function of the dimensions. -/
theorem brickworkEdgeCount_program : HasProgram (fun a : Fin 2 → ℕ => (brickworkEdges (a 0) (a 1)).length) := by
  obtain ⟨edges,hEdges,he⟩ := brickworkEdgesWord_polytime
  let one := StringTransducers.rewriteBits [true] [] (fun _ => [])
  have hOne : PolyTimeComputable one := StringTransducers.rewriteBits_polytime ..
  obtain ⟨count,hCount,hc⟩ := StackMachineComposition.TupleMap.map_polytime hOne
  refine ⟨count ∘ edges,hCount.comp hEdges,fun a => ?_⟩
  change count (edges (tup [unary (a 0),unary (a 1)])) = _
  rw [he,hc,List.flatMap_map]
  have hConst (edge : BrickworkEdge) : one edge.encode = [true] := by
    simp [one,StringTransducers.rewriteBits]
  simp only [hConst]
  induction brickworkEdges (a 0) (a 1) with
  | nil => rfl
  | cons _ _ ih => simpa [unary,List.replicate_succ] using ih

/-- Compute the encoded edge currently scheduled by a public round index. -/
theorem brickworkEdgeAt_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (rows columns i : ℕ) (hi : i < (brickworkEdges rows columns).length),
      f (tup [unary rows,unary columns,unary i]) = ((brickworkEdges rows columns)[i]).encode := by
  obtain ⟨edges,hEdges,he⟩ := brickworkEdgesWord_polytime
  obtain ⟨lookup,hLookup,hl⟩ := unaryTupleLookup_polytime
  choose field hField hF using (fun j : Fin 3 => tupField_polytime j)
  let pair (w : Str) := tup [field 0 w,field 1 w]
  have hPair : PolyTimeComputable pair := (hField 0).tup2 (hField 1)
  refine ⟨fun w => lookup (tup [field 2 w,edges (pair w)]),hLookup.comp ((hField 2).tup2 (hEdges.comp hPair)),?_⟩
  intro rows columns i hi
  let a : Fin 3 → Str := ![unary rows,unary columns,unary i]
  let w := tup (List.ofFn a)
  have h₀ : field 0 w = unary rows := hF 0 a
  have h₁ : field 1 w = unary columns := hF 1 a
  have h₂ : field 2 w = unary i := hF 2 a
  have hi' : i < ((brickworkEdges rows columns).map BrickworkEdge.encode).length := by simpa only [List.length_map] using hi
  change lookup (tup [field 2 w,edges (tup [field 0 w,field 1 w])]) = _
  rw [h₀,h₁,h₂,he,hl _ i hi',List.getElem_map]

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_PriorityCompare


set_option autoImplicit false

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic

private def cvqcPrivate20_priorityCompareStep : Ordering × Option Bool → Bool → Ordering × Option Bool
  | (order,none), b => (order,some b)
  | (order,some a), b => (if a = b then order else if a then .gt else .lt,none)

private def cvqcPrivate20_thresholdComparison (l r : ℕ) (tie : Ordering) : Ordering :=
  if l < r then .lt else if r < l then .gt else tie

private theorem cvqcPrivate20_priorityCompareStep_correct (l r : Str) (h : l.length = r.length) (o : Ordering) :
    (ComparatorEmitter.intervalInput l r).foldl cvqcPrivate20_priorityCompareStep (o,none) =
      (cvqcPrivate20_thresholdComparison (thresholdNumber l) (thresholdNumber r) o,none) := by
  induction l generalizing r o with
  | nil => cases r <;> simp_all [ComparatorEmitter.intervalInput,thresholdNumber,cvqcPrivate20_thresholdComparison]
  | cons a l ih =>
    cases r with
    | nil => simp at h
    | cons b r =>
      have hWidth : l.length = r.length := Nat.succ.inj h
      simp only [ComparatorEmitter.intervalInput,List.foldl_cons,cvqcPrivate20_priorityCompareStep,ih r hWidth,thresholdNumber]
      congr 1
      cases a <;> cases b <;>
        simp only [Bool.toNat_false,Bool.toNat_true,Nat.zero_add,cvqcPrivate20_thresholdComparison,reduceCtorEq,if_false,if_true]
      all_goals split_ifs <;> first | rfl | omega

/-- Compare the two equal-width fair words and return the less-than and
equality bits. Each more significant bit takes precedence over earlier bits. -/
theorem comparePriorityWords_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ l r : Str, l.length = r.length →
      f (tup [l,r]) = [decide (thresholdNumber l < thresholdNumber r),decide (thresholdNumber l = thresholdNumber r)] := by
  obtain ⟨interleave,hInterleave,hEq⟩ := ThresholdInterleave.interleave_polytime
  let answer (s : Ordering × Option Bool) : Str := [s.1 == .lt,s.1 == .eq]
  let compare := fun w : Str => answer (w.foldl cvqcPrivate20_priorityCompareStep (.eq,none))
  have hCompare : PolyTimeComputable compare := FiniteStateReadout.polytime cvqcPrivate20_priorityCompareStep answer (.eq,none)
  refine ⟨compare ∘ interleave,hCompare.comp hInterleave,?_⟩
  intro l r h
  change answer ((interleave (tup [l,r])).foldl cvqcPrivate20_priorityCompareStep (.eq,none)) = _
  rw [hEq l r h,cvqcPrivate20_priorityCompareStep_correct l r h]
  rcases lt_trichotomy (thresholdNumber l) (thresholdNumber r) with hl | he | hg
  · simp [answer,cvqcPrivate20_thresholdComparison,hl,hl.ne]
  · simp [answer,cvqcPrivate20_thresholdComparison,he]
  · simp [answer,cvqcPrivate20_thresholdComparison,hg,not_lt_of_gt hg,hg.ne.symm]

/-- Output one tally mark exactly for a strict priority predecessor.
The index field resolves all ties, including tapes with repeated priorities. -/
theorem priorityPredecessor_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (l r : Str) (i j : ℕ), l.length = r.length →
      f (tup [l,r,unary i,unary j]) = unary (if
        thresholdNumber l < thresholdNumber r ∨ thresholdNumber l = thresholdNumber r ∧ i < j then 1 else 0) := by
  obtain ⟨compare,hCompare,hc⟩ := comparePriorityWords_polytime
  obtain ⟨indexLt,hIndexLt,hi⟩ := ifLt (argument (0 : Fin 2)) (argument 1) (constant 1) (constant 0)
  obtain ⟨test,hTest,ht⟩ := FiniteStateReadout.bounded_polytime 3 (fun w =>
    if w.getD 0 false || (w.getD 1 false && w.getD 2 false) then [true] else [])
  choose field hField hF using (fun j : Fin 4 => tupField_polytime j)
  refine ⟨fun w => test (compare (tup [field 0 w,field 1 w]) ++ indexLt (tup [field 2 w,field 3 w])),
    hTest.comp ((hCompare.comp ((hField 0).tup2 (hField 1))).append (hIndexLt.comp ((hField 2).tup2 (hField 3)))),?_⟩
  intro l r i j h
  let a : Fin 4 → Str := ![l,r,unary i,unary j]
  let w := tup (List.ofFn a)
  have hA (k : Fin 4) : field k w = a k := hF k a
  have hC : compare (tup [field 0 w,field 1 w]) = [decide (thresholdNumber l < thresholdNumber r),decide (thresholdNumber l = thresholdNumber r)] := by
    rw [hA 0,hA 1]
    exact hc l r h
  have hI : indexLt (tup [field 2 w,field 3 w]) = unary (if i < j then 1 else 0) := by
    rw [hA 2,hA 3]
    exact hi ![i,j]
  change test (compare (tup [field 0 w,field 1 w]) ++ indexLt (tup [field 2 w,field 3 w])) = _
  rw [hC,hI]
  by_cases hij : i < j <;> by_cases he : thresholdNumber l = thresholdNumber r <;>
    by_cases hl : thresholdNumber l < thresholdNumber r <;>
    simp [hij,he,hl,unary] <;> rw [ht _ (by decide)] <;> rfl

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_PriorityShuffleProgram


set_option autoImplicit false

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval

private theorem cvqcPrivate21_map_val_finRange (n : ℕ) : (List.finRange n).map Fin.val = List.range n := by
  apply List.ext_getElem
  · simp
  · intro i _ _
    simp only [List.getElem_map,List.getElem_finRange,List.getElem_range]
    rfl

private theorem cvqcPrivate21_priorityTally (n : ℕ) (p : Fin n → Bool) :
    (List.finRange n).flatMap (fun j => unary (if p j then 1 else 0)) =
      unary (Finset.univ.filter fun j => p j).card := by
  have hTally (js : List (Fin n)) : js.flatMap (fun j => unary (if p j then 1 else 0)) =
      unary (js.filter p).length := by
    induction js with
    | nil => rfl
    | cons j js ih =>
      simp only [List.flatMap_cons,ih]
      cases h : p j <;> simp [h,unary,List.replicate_succ]
  rw [hTally]
  congr 1
  have hSet : ((List.finRange n).filter p).toFinset = Finset.univ.filter (fun j => p j) := by
    ext j
    simp
  rw [← hSet]
  exact (List.toFinset_card_of_nodup ((List.nodup_finRange n).filter p)).symm

/-- Turn independently supplied equal-width fair words into the private
permutation table by tallying every pairwise comparison. All indices and
tallies are at most the number of supplied words. -/
theorem priorityRanks_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (width n : ℕ) (p : Fin n → Fin (2^width)),
      f (tup [tup (List.ofFn fun i => thresholdBits width (p i).val),unary n]) =
        tup (List.ofFn fun i => unary (priorityOrder p i).val) := by
  obtain ⟨before,hBefore,hb⟩ := priorityPredecessor_polytime
  obtain ⟨lookup,hLookup,hl⟩ := unaryTupleLookup_polytime
  choose field hField hF using (fun j : Fin 2 => tupField_polytime j)
  let words := field 0 ∘ field 0
  let chosen := field 1 ∘ field 0
  let compareWord (f : Str → Str) (w : Str) := lookup (tup [f w,words w])
  have hWord {f : Str → Str} (hf : PolyTimeComputable f) : PolyTimeComputable (compareWord f) :=
    hLookup.comp (hf.tup2 ((hField 0).comp (hField 0)))
  let pair (w : Str) := tup [compareWord (field 1) w,compareWord chosen w,field 1 w,chosen w]
  have hChosen : PolyTimeComputable chosen := (hField 1).comp (hField 0)
  have hPair : PolyTimeComputable pair := by
    apply UnaryTupleArithmetic.tuple_polytime [compareWord (field 1),compareWord chosen,field 1,chosen]
    intro g hg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl
    · exact hWord (hField 1)
    · exact hWord hChosen
    · exact hField 1
    · exact hChosen
  obtain ⟨count,hCount,hc⟩ := NativeTemplateStream.indexedRows_polytime (hBefore.comp hPair)
  let packet (w : Str) := tup [tup [words w,field 1 w],chosen w]
  have hPacket : PolyTimeComputable packet := (((hField 0).comp (hField 0)).tup2 (hField 1)).tup2 hChosen
  let rank := selfDelim ∘ count ∘ packet
  have hRank : PolyTimeComputable rank := StringTransducers.selfDelim_polytime.comp (hCount.comp hPacket)
  obtain ⟨emit,hEmit,hs⟩ := NativeTemplateStream.indexedRows_polytime hRank
  let identity := StringTransducers.rewriteBits [] [] (fun b => [b])
  have hIdentity : PolyTimeComputable identity := StringTransducers.rewriteBits_polytime ..
  refine ⟨fun w => emit (tup [identity w,field 1 w]),hEmit.comp (hIdentity.tup2 (hField 1)),?_⟩
  intro width n p
  let items := List.ofFn fun i => thresholdBits width (p i).val
  let payload := tup items
  let header := tup [payload,unary n]
  have hPairEq (i j : Fin n) : pair (tup [tup [payload,unary i.val],unary j.val]) =
      tup [thresholdBits width (p j).val,thresholdBits width (p i).val,unary j.val,unary i.val] := by
    let inner := tup [payload,unary i.val]
    let w := tup [inner,unary j.val]
    have hw : field 0 w = inner := hF 0 ![inner,unary j.val]
    have hj : field 1 w = unary j.val := hF 1 ![inner,unary j.val]
    have hWords : words w = payload := by
      change field 0 (field 0 w) = _
      rw [hw]
      exact hF 0 ![payload,unary i.val]
    have hi : chosen w = unary i.val := by
      change field 1 (field 0 w) = _
      rw [hw]
      exact hF 1 ![payload,unary i.val]
    have hAt (k : Fin n) : lookup (tup [unary k.val,payload]) = thresholdBits width (p k).val := by
      have hk : k.val < items.length := by simpa only [items,List.length_ofFn] using k.isLt
      rw [show payload = tup items from rfl,hl _ _ hk]
      simp only [items,List.getElem_ofFn]
    change pair w = _
    dsimp only [pair,compareWord]
    rw [hWords,hi,hj,hAt i,hAt j]
  have hRankEq (i : Fin n) : rank (tup [header,unary i.val]) = selfDelim (unary (priorityRank p i)) := by
    let w := tup [header,unary i.val]
    have h0 : field 0 w = header := hF 0 ![header,unary i.val]
    have h1 : field 1 w = unary i.val := hF 1 ![header,unary i.val]
    have hPacketEq : packet w = tup [tup [payload,unary i.val],unary n] := by
      dsimp only [packet,words,chosen,Function.comp_apply]
      rw [h0,h1,show field 0 header = payload from hF 0 ![payload,unary n],
        show field 1 header = unary n from hF 1 ![payload,unary n]]
    change selfDelim (count (packet w)) = _
    rw [hPacketEq,hc,← cvqcPrivate21_map_val_finRange n,List.flatMap_map]
    change selfDelim ((List.finRange n).flatMap (fun j => before (pair (tup [tup [payload,unary i.val],unary j.val])))) = _
    congr 1
    have hBit (j : Fin n) : before (pair (tup [tup [payload,unary i.val],unary j.val])) =
        unary (if decide (priorityBefore p j i) then 1 else 0) := by
      rw [hPairEq,hb _ _ _ _ (by simp),thresholdNumber_thresholdBits _ _ (p j).isLt,
        thresholdNumber_thresholdBits _ _ (p i).isLt]
      simp only [decide_eq_true_eq,priorityBefore,Fin.ext_iff]
      rfl
    rw [List.flatMap_congr (fun j _ => hBit j)]
    simpa only [priorityRank,decide_eq_true_eq] using cvqcPrivate21_priorityTally n (fun j => decide (priorityBefore p j i))
  have hId : identity header = header := by simp [identity,StringTransducers.rewriteBits]
  change emit (tup [identity header,field 1 header]) = _
  rw [hId,show field 1 header = unary n from hF 1 ![payload,unary n],hs,← cvqcPrivate21_map_val_finRange n,List.flatMap_map]
  change (List.finRange n).flatMap (fun i => rank (tup [header,unary i.val])) = _
  rw [List.flatMap_congr (fun i _ => hRankEq i),List.ofFn_eq_map]
  simp only [tup,List.flatMap_map,priorityOrder_val]

end QSampVerif

end


