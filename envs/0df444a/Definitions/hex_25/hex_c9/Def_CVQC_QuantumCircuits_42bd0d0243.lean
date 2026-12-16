-- Prove2me | Definitions.hex_25.hex_c9.Def_CVQC_QuantumCircuits_42bd0d0243
-- name    : CVQC_QuantumCircuits_42bd0d0243
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-16T19:35:25.2544+00:00
-- url     : https://prove2.me/theorems/25c9e0b0-83f3-5795-b8e2-54290ba863d8
-- title:
--   Native packet banks and separate key and ciphertext loading
-- statement:
--   The native packet layout uses separate wire banks for the padded key and ciphertext. Loading each bank produces the expected input word and leaves the workspace, record bits, and output bits clean. The packet-loading identities also show how loading packet or core wires acts on a joint state.
--
--   See the Lean source in [Native packet banks](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativePacketBanks.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativePacketBanks.lean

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
import Definitions.hex_60.hex_31.Def_CVQC_QuantumCircuits_0d10a08110



set_option autoImplicit false

namespace QSampVerif.NativePacket

open QAlgorithms QAlgorithms.Complexity
open NativeProgramInterpreter (recordWire)
open scoped Classical

variable {keyCap cipherCap outputs : ℕ}

def keyWires (keyCap cipherCap outputs : ℕ) : List (Fin (width keyCap cipherCap outputs)) :=
  List.ofFn ((Fin.castAddEmb (2 * cipherCap)).trans (inputWire keyCap cipherCap outputs))

def cipherWires (keyCap cipherCap outputs : ℕ) : List (Fin (width keyCap cipherCap outputs)) :=
  List.ofFn ((Fin.natAddEmb (2 * keyCap)).trans (inputWire keyCap cipherCap outputs))

theorem keyWires_nodup (keyCap cipherCap outputs : ℕ) : (keyWires keyCap cipherCap outputs).Nodup :=
  List.nodup_ofFn_ofInjective (Function.Embedding.injective _)

theorem cipherWires_nodup (keyCap cipherCap outputs : ℕ) : (cipherWires keyCap cipherCap outputs).Nodup :=
  List.nodup_ofFn_ofInjective (Function.Embedding.injective _)

noncomputable def initial (keyCap cipherCap outputs : ℕ) (ek ct : Str) : Qubits (width keyCap cipherCap outputs) :=
  Steane.replaceBits (inputWire keyCap cipherCap outputs) (fun _ => false) (inputWord keyCap cipherCap ek ct)

theorem initial_input (ek ct : Str) :
    initial keyCap cipherCap outputs ek ct ∘ inputWire keyCap cipherCap outputs = inputWord keyCap cipherCap ek ct := by
  funext i
  exact Steane.replaceBits_inside (inputWire keyCap cipherCap outputs) (fun _ => false) (inputWord keyCap cipherCap ek ct) i

private theorem initial_past (ek ct : Str) (i : Fin (width keyCap cipherCap outputs))
    (hi : inputs keyCap cipherCap ≤ i.val) : initial keyCap cipherCap outputs ek ct i = false := by
  apply Steane.replaceBits_outside
  rintro ⟨j, he⟩
  have hv := congrArg Fin.val he
  change j.val = i.val at hv
  have hj := j.isLt
  omega

theorem initial_records (ek ct : Str) (i : Fin outputs) (j : Fin 5) :
    initial keyCap cipherCap outputs ek ct ((Fin.natAddEmb (inputs keyCap cipherCap)) (recordWire outputs outputs 5 i j)) = false :=
  initial_past ek ct _ (Nat.le_add_right _ _)

theorem initial_clean (ek ct : Str) :
    ¬NativeProgramInterpreter.dirty (initial keyCap cipherCap outputs ek ct ∘ Fin.natAddEmb (inputs keyCap cipherCap)) := by
  have h : initial keyCap cipherCap outputs ek ct ∘ Fin.natAddEmb (inputs keyCap cipherCap) =
      (fun _ : Fin (NativeProgramInterpreter.width outputs outputs 5) => false) :=
    funext fun _ => initial_past ek ct _ (Nat.le_add_right _ _)
  rw [h]
  simp [NativeProgramInterpreter.dirty]

theorem initial_result (ek ct : Str) (i : Fin outputs) :
    initial keyCap cipherCap outputs ek ct (outputWire keyCap cipherCap outputs i) = false :=
  initial_past ek ct _ (Nat.le_add_right _ _)

theorem initial_empty : initial keyCap cipherCap outputs [] [] = fun _ => false := by
  funext j
  by_cases h : ∃ i, inputWire keyCap cipherCap outputs i = j
  · obtain ⟨i, rfl⟩ := h
    change (initial keyCap cipherCap outputs [] [] ∘ inputWire keyCap cipherCap outputs) i = false
    rw [initial_input]
    refine Fin.addCases (m := 2 * keyCap) (n := 2 * cipherCap) (motive := fun i => inputWord keyCap cipherCap [] [] i = false)
      (fun i => by simp [inputWord, BoundedStackExecution.paddedBank, padEnc])
      (fun i => by simp [inputWord, BoundedStackExecution.paddedBank, padEnc]) i
  · exact Steane.replaceBits_outside (inputWire keyCap cipherCap outputs) _ _ j h

private theorem left_off_right (i : Fin (2 * keyCap)) (j : Fin (2 * cipherCap)) :
    Fin.castAdd (2 * cipherCap) i ≠ Fin.natAdd (2 * keyCap) j := by
  intro he
  have hi := i.isLt
  have h := congrArg Fin.val he
  simp at h
  omega

theorem initial_key (ek : Str) :
    xmask (keyWires keyCap cipherCap outputs) (padEnc ek) = initial keyCap cipherCap outputs ek [] := by
  rw [keyWires, BoundedStackExecution.Padded.xmask_ofFn]
  let e := inputWire keyCap cipherCap outputs
  let k := (Fin.castAddEmb (2 * cipherCap)).trans e
  funext j
  by_cases hj : ∃ i, e i = j
  · obtain ⟨i, rfl⟩ := hj
    rw [show initial keyCap cipherCap outputs ek [] (e i) = inputWord keyCap cipherCap ek [] i from
      congrFun (initial_input ek []) i]
    refine Fin.addCases (m := 2 * keyCap) (n := 2 * cipherCap) (motive := fun i =>
      Steane.replaceBits k (fun _ => false) (fun i => (padEnc ek).getD i.val false) (e i) =
      inputWord keyCap cipherCap ek [] i) ?_ ?_ i
    · intro p
      rw [show e (Fin.castAdd (2 * cipherCap) p) = k p from rfl, Steane.replaceBits_inside]
      simp [inputWord, BoundedStackExecution.paddedBank]
    · intro p
      rw [Steane.replaceBits_outside _ _ _ _ (fun ⟨q, h⟩ => left_off_right q p (e.injective h))]
      simp [inputWord, BoundedStackExecution.paddedBank, padEnc]
  · unfold initial
    rw [Steane.replaceBits_outside e _ _ _ hj,
      Steane.replaceBits_outside k _ _ _ (fun ⟨i, hi⟩ => hj ⟨Fin.castAdd (2 * cipherCap) i, hi⟩)]

theorem initial_add_cipher (ek ct : Str) :
    (fun i => xor (initial keyCap cipherCap outputs ek [] i)
        (xmask (cipherWires keyCap cipherCap outputs) (padEnc ct) i)) =
      initial keyCap cipherCap outputs ek ct := by
  rw [cipherWires, BoundedStackExecution.Padded.xmask_ofFn]
  let e := inputWire keyCap cipherCap outputs
  let c := (Fin.natAddEmb (2 * keyCap)).trans e
  funext j
  by_cases hj : ∃ i, e i = j
  · obtain ⟨i, rfl⟩ := hj
    rw [show initial keyCap cipherCap outputs ek [] (e i) = inputWord keyCap cipherCap ek [] i from
      congrFun (initial_input ek []) i,
      show initial keyCap cipherCap outputs ek ct (e i) = inputWord keyCap cipherCap ek ct i from
        congrFun (initial_input ek ct) i]
    refine Fin.addCases (m := 2 * keyCap) (n := 2 * cipherCap) (motive := fun i =>
      xor (inputWord keyCap cipherCap ek [] i)
        (Steane.replaceBits c (fun _ => false) (fun i => (padEnc ct).getD i.val false) (e i)) =
      inputWord keyCap cipherCap ek ct i) ?_ ?_ i
    · intro p
      rw [Steane.replaceBits_outside _ _ _ _ (fun ⟨q, h⟩ => left_off_right p q (e.injective h).symm)]
      simp [inputWord]
    · intro p
      rw [show e (Fin.natAdd (2 * keyCap) p) = c p from rfl, Steane.replaceBits_inside]
      simp [inputWord, BoundedStackExecution.paddedBank, padEnc]
  · unfold initial
    rw [Steane.replaceBits_outside e _ _ _ hj, Steane.replaceBits_outside e _ _ _ hj,
      Steane.replaceBits_outside c _ _ _ (fun ⟨i, hi⟩ => hj ⟨Fin.natAdd (2 * keyCap) i, hi⟩)]
    rfl

theorem withPacket_load {n packet : ℕ} (wires : List (Fin packet)) (msg : Str)
    (ψ : QState n) (a : Qubits packet) :
    loadX (wires.map (packetWire n packet)) msg (withPacket ψ a) =
      withPacket ψ (fun i => xor (a i) (xmask wires msg i)) := by
  funext x
  let f := xmask wires msg
  let u := fun i => xor (x i) (xmask (wires.map (packetWire n packet)) msg i)
  have hc : u ∘ coreWire n packet = x ∘ coreWire n packet := by
    funext i
    have h : ¬∃ j, packetWire n packet j = coreWire n packet i := by
      rintro ⟨j, hj⟩
      have he := congrArg Fin.val hj
      have hi := i.isLt
      change n + j.val = i.val at he
      omega
    change xor (x (coreWire n packet i)) (xmask (wires.map (packetWire n packet)) msg (coreWire n packet i)) = _
    rw [NativeRoundSerializer.xmask_outside _ _ _ _ h, Bool.xor_false]
    rfl
  have hMask : u ∘ packetWire n packet = (fun j => xor (x (packetWire n packet j)) (f j)) := by
    funext j
    change xor (x (packetWire n packet j)) (xmask (wires.map (packetWire n packet)) msg (packetWire n packet j)) = _
    rw [NativeRoundSerializer.xmask_embedded]
  have h : (fun j => xor (x (packetWire n packet j)) (f j)) = a ↔
      x ∘ packetWire n packet = (fun i => xor (a i) (f i)) := by
    constructor
    · intro he
      funext j
      have hj : xor (x (packetWire n packet j)) (f j) = a j := congrFun he j
      change x (packetWire n packet j) = xor (a j) (f j)
      simpa [Bool.xor_assoc] using congrArg (fun b => xor b (f j)) hj
    · intro he
      funext j
      have hj : x (packetWire n packet j) = xor (a j) (f j) := congrFun he j
      simpa [Bool.xor_assoc] using congrArg (fun b => xor b (f j)) hj
  change withPacket ψ a u = _
  simp only [withPacket, hc, hMask, h, f]

theorem withPacket_load_core {n packet : ℕ} (wires : List (Fin n)) (msg : Str)
    (ψ : QState n) (a : Qubits packet) :
    loadX (wires.map (coreWire n packet)) msg (withPacket ψ a) = withPacket (loadX wires msg ψ) a := by
  funext x
  let u := fun i => xor (x i) (xmask (wires.map (coreWire n packet)) msg i)
  have hSide : u ∘ packetWire n packet = x ∘ packetWire n packet := by
    funext i
    have h : ¬∃ j, coreWire n packet j = packetWire n packet i := by
      rintro ⟨j, hj⟩
      have he := congrArg Fin.val hj
      have hi := j.isLt
      change j.val = n + i.val at he
      omega
    change xor (x (packetWire n packet i)) (xmask (wires.map (coreWire n packet)) msg (packetWire n packet i)) = _
    rw [NativeRoundSerializer.xmask_outside _ _ _ _ h, Bool.xor_false]
    rfl
  have hCore : u ∘ coreWire n packet = (fun j => xor (x (coreWire n packet j)) (xmask wires msg j)) := by
    funext j
    change xor (x (coreWire n packet j)) (xmask (wires.map (coreWire n packet)) msg (coreWire n packet j)) = _
    rw [NativeRoundSerializer.xmask_embedded]
  change withPacket ψ a u = _
  simp only [withPacket, hSide, hCore]
  rfl

end QSampVerif.NativePacket


