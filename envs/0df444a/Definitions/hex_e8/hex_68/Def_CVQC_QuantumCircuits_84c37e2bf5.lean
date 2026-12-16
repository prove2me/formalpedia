-- Prove2me | Definitions.hex_e8.hex_68.Def_CVQC_QuantumCircuits_84c37e2bf5
-- name    : CVQC_QuantumCircuits_84c37e2bf5
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-16T19:50:45.44557+00:00
-- url     : https://prove2.me/theorems/e8689faa-904c-55ca-a42d-02b6c38644f7
-- title:
--   Normalization of the native distinguisher input state
-- statement:
--   - **Distinguisher Input Normalization.** Replace repeated input destinations by a fresh input bank and the reversible circuit computing exactly the original wire-wise OR mask.
--
--   The corresponding formal source files are [Lem_QSampVerif_NativeDistinguisherInputNormalization](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeDistinguisherInputNormalization.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeDistinguisherInputNormalization.lean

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

import Definitions.hex_fb.hex_b0.Def_CVQC_QuantumCircuits_83948099e6
import Definitions.hex_11.hex_da.Def_CVQC_Compiler_9a003403a2
import Definitions.hex_25.hex_c9.Def_CVQC_QuantumCircuits_42bd0d0243
import Definitions.hex_58.hex_9f.Def_CVQC_QuantumCircuits_78a26fb0a2



set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 6800

namespace QSampVerif.QDistinguisher

open QAlgorithms QAlgorithms.Complexity NativePacket BoundedStackExecution
open scoped Classical

private theorem input_ne_scratch (k : ℕ) (i : Fin k) (j : Fin (k+4)) :
    coreWire k (k+4) i ≠ packetWire k (k+4) j := by
  intro h
  have he := congrArg Fin.val h
  change i.val = k+j.val at he
  omega

private def inputLayout (n k : ℕ) : NativeGroupedOr.Layout (n+(k+(k+4))) n k :=
  NativeGroupedOr.packetLayout (coreWire k (k+4)) (packetWire k (k+4)) (input_ne_scratch k)

/-- Replace repeated input destinations by a fresh input bank and the
reversible circuit computing exactly the original wire-wise OR mask. -/
def normalizeInput (D : QDistinguisher) : QDistinguisher :=
  let k := D.inW.length
  let packet := k+(k+4)
  ⟨D.n+packet,List.ofFn (inputLayout D.n k).inputWire,
    NativeGroupedOr.circuit D.inW (inputLayout D.n k) ++
      Steane.embedCircuit (coreWire D.n packet) (singletonLayers D.circ),
    coreWire D.n packet D.outWire⟩

theorem normalizeInput_valid (D : QDistinguisher) : D.normalizeInput.Valid := by
  refine ⟨List.nodup_ofFn.mpr (inputLayout D.n D.inW.length).inputWire.injective,?_⟩
  intro layer hl
  change layer ∈ NativeGroupedOr.circuit D.inW (inputLayout D.n D.inW.length) ++
    Steane.embedCircuit (coreWire D.n (D.inW.length+(D.inW.length+4))) (singletonLayers D.circ) at hl
  rcases List.mem_append.mp hl with h | h
  · exact NativeGroupedOr.circuit_valid _ _ layer h
  · exact NativeRoutedLookup.embedCircuit_valid _ _ (singletonLayers_layerOk D.circ) layer h

/-- Normalization matches the original accepted probability for every
encoded verifier output, including the rejection flag. -/
theorem normalizeInput_accept (D : QDistinguisher) (z : Option Str) : D.normalizeInput.accept z = D.accept z := by
  let k := D.inW.length
  let p := k+(k+4)
  let m := padEnc (encOpt z)
  let input := coreWire k (k+4)
  let scratch := packetWire k (k+4)
  let wires := List.ofFn input
  let a : Qubits p := xmask wires m
  have hInput (i : Fin k) : a (input i) = m.getD i.val false := by
    unfold a wires
    rw [Padded.xmask_ofFn,Steane.replaceBits_inside]
  have hScratch (j : Fin (k+4)) : a (scratch j) = false := by
    unfold a wires
    rw [Padded.xmask_ofFn]
    exact Steane.replaceBits_outside _ _ _ _ (fun ⟨i,h⟩ => input_ne_scratch k i j h)
  have hLoad : loadX (List.ofFn (inputLayout D.n k).inputWire) m (zeroState (D.n+p)) = withPacket (zeroState D.n) a := by
    have hWires : List.ofFn (inputLayout D.n k).inputWire = wires.map (packetWire D.n p) := by
      rw [List.map_ofFn]
      rfl
    rw [hWires,← withPacket_zero,withPacket_load]
    simp only [Bool.false_xor,a]
  have hRun : runLayered D.normalizeInput.circ (loadX D.normalizeInput.inW m (zeroState (D.n+p))) =
      withPacket (runLayered D.circ (loadX D.inW m (zeroState D.n))) a := by
    have hAppend (c d : Layered (D.n+p)) (ψ : QState (D.n+p)) :
        runLayered (c++d) ψ = runLayered d (runLayered c ψ) := List.foldl_append ..
    change runLayered (NativeGroupedOr.circuit D.inW (inputLayout D.n k) ++
      Steane.embedCircuit (coreWire D.n p) (singletonLayers D.circ))
      (loadX (List.ofFn (inputLayout D.n k).inputWire) m (zeroState (D.n+p))) = _
    have hMaskRun : runLayered (NativeGroupedOr.circuit D.inW (inputLayout D.n k)) (withPacket (zeroState D.n) a) =
        withPacket (loadX D.inW m (zeroState D.n)) a :=
      NativeGroupedOr.withPacket_run D.inW input scratch (input_ne_scratch k) m _ a hInput hScratch
    rw [hAppend,hLoad,hMaskRun,withPacket_embed,singletonLayers_run]
  change (∑ x : Qubits (D.n+p), if x (coreWire D.n p D.outWire) then
    ‖runLayered D.normalizeInput.circ (loadX D.normalizeInput.inW m (zeroState (D.n+p))) x‖^2 else 0) = D.accept z
  rw [hRun]
  exact withPacket_event _ a (fun x => x D.outWire)

/-- The exact normalization has a fixed polynomial overhead in the
original circuit size, uniformly over all verifier output lengths. -/
theorem normalizeInput_size_le (D : QDistinguisher) :
    D.normalizeInput.size ≤ 3*D.size+4+D.size*(3+35*(126*(D.size+1)+92)) := by
  let k := D.inW.length
  let p := k+(k+4)
  have hCount := NativeGroupedOr.circuit_numInstr_le D.inW (inputLayout D.n k)
  have hSum (c d : Layered (D.n+p)) : numInstr (c++d) = numInstr c+numInstr d := by simp [numInstr]
  have hSize : D.normalizeInput.size =
      D.size+2*k+4+numInstr (NativeGroupedOr.circuit D.inW (inputLayout D.n k)) := by
    change D.n+p+(List.ofFn (inputLayout D.n k).inputWire).length+
      numInstr (NativeGroupedOr.circuit D.inW (inputLayout D.n k) ++
        Steane.embedCircuit (coreWire D.n p) (singletonLayers D.circ))+1 =
      (D.n+k+numInstr D.circ+1)+2*k+4+numInstr (NativeGroupedOr.circuit D.inW (inputLayout D.n k))
    rw [List.length_ofFn,hSum,NativeRoutedLookup.embedCircuit_numInstr,singletonLayers_numInstr]
    change D.n+(k+(k+4))+k+(numInstr (NativeGroupedOr.circuit D.inW (inputLayout D.n k))+numInstr D.circ)+1 = _
    omega
  have hInput : k ≤ D.size := by unfold k size; omega
  rw [hSize]
  have hCost : numInstr (NativeGroupedOr.circuit D.inW (inputLayout D.n k)) ≤
      D.size*(3+35*(126*(D.size+1)+92)) := by
    refine hCount.trans ?_
    change k*(3+35*(126*(k+1)+92)) ≤ _
    gcongr
  omega

/-- A common polynomial bound for the original prover, the normalized
distinguisher and the acceptance flag. -/
noncomputable def normalizedTestBudget (q : Polynomial ℕ) : Polynomial ℕ :=
  Polynomial.C 3*q + Polynomial.C 4 +
    q*(Polynomial.C 3+Polynomial.C 35*(Polynomial.C 126*(q+1)+Polynomial.C 92)) +
    Polynomial.C acceptedFlagDistinguisher.size

theorem normalizedTestBudget_bounds (q : Polynomial ℕ) (t : ℕ) :
    q.eval t ≤ (normalizedTestBudget q).eval t ∧
    acceptedFlagDistinguisher.size ≤ (normalizedTestBudget q).eval t ∧
    ∀ D : QDistinguisher, D.size ≤ q.eval t → D.normalizeInput.size ≤ (normalizedTestBudget q).eval t := by
  simp only [normalizedTestBudget,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_one]
  refine ⟨by omega,by omega,fun D hD => ?_⟩
  have hSize := D.normalizeInput_size_le
  refine hSize.trans ?_
  have hSize' : 3*D.size+4+D.size*(3+35*(126*(D.size+1)+92)) ≤
      3*q.eval t+4+q.eval t*(3+35*(126*(q.eval t+1)+92)) := by
    gcongr
  exact hSize'.trans (Nat.le_add_right _ _)

theorem normalizeInput_acceptedExpectation (D : QDistinguisher) (f : Str → ℝ) :
    acceptedExpectation D.normalizeInput f = acceptedExpectation D f := by
  simp only [acceptedExpectation,normalizeInput_accept]

end QSampVerif.QDistinguisher


