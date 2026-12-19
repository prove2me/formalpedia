-- Prove2me | Definitions.hex_90.hex_aa.Def_CVQC_Authentication_93d760f659
-- name    : CVQC_Authentication_93d760f659
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T17:18:43.113911+00:00
-- url     : https://prove2.me/theorems/90aa5a30-7661-575f-91bc-dfdbda216b84
-- title:
--   Terminal Pauli Diagonal
-- statement:
--   - **Terminal Pauli Diagonal.** Public physical wire order for a single terminal round's authenticated packet. Flattening a Pauli, pad or original report uses the same chart.
--   - **Packet Pauli High Weight.** A high-weight read is selected from the actual chronological Pauli labels, with its physical support specified before the secret trap permutation.
--   - **Prepared Packet Pauli History.** Insert the maximally mixed measured word in the chart of the original physical read, then transport the entire reference through its actual loaded preparation.
--
--   The corresponding formal source files are [Lem_QSampVerif_NativeTerminalPauliDiagonal](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeTerminalPauliDiagonal.lean), [Lem_QSampVerif_NativePacketPauliHighWeight](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativePacketPauliHighWeight.lean), [Lem_QSampVerif_NativePreparedPacketPauliHistory](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativePreparedPacketPauliHistory.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeTerminalPauliDiagonal.lean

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

import Definitions.hex_7f.hex_83.Def_CVQC_Authentication_838a0334e1
import Definitions.hex_52.hex_e3.Def_CVQC_TargetCircuit_dbf5398667
import Definitions.hex_4c.hex_e9.Def_CVQC_QuantumCircuits_86b4a3e2d9
import Definitions.hex_c7.hex_c4.Def_CVQC_CCZ_20ffa344ec


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeTerminalPauliDiagonal


set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8500

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity TrapCode Distillation
open scoped Matrix Classical

/-- Public physical wire order for a single terminal round's authenticated
packet. Flattening a Pauli, pad or original report uses the same chart. -/
def nativeTerminalPauliAddress (v packets : ℕ) :
    Fin packets × Positions v ≃ Fin (packets*(3*7^v)) :=
  ((Equiv.refl _).prodCongr finProdFinEquiv).trans finProdFinEquiv

/-- The original measured word in the packet coordinates read by the
strict terminal decoder. -/
def nativeTerminalPauliReport (v packets : ℕ) :
    NativeMeasuredWord (packets*(3*7^v)) ≃ RegisterBasis v packets where
  toFun w := fun i p => w (nativeTerminalPauliAddress v packets (i,p))
  invFun a := fun x =>
    let y := (nativeTerminalPauliAddress v packets).symm x
    a y.1 y.2
  left_inv w := by
    funext j
    exact congrArg w ((nativeTerminalPauliAddress v packets).apply_symm_apply j)
  right_inv a := by
    funext i p
    change (fun z : Fin packets × Positions v => a z.1 z.2)
      ((nativeTerminalPauliAddress v packets).symm (nativeTerminalPauliAddress v packets (i,p))) = a i p
    rw [Equiv.symm_apply_apply]

/-- Decode the hidden, unpadded terminal word with the original strict
trap and Steane decoder. The public raw bytes are retained by the outer
native packet matrix. -/
noncomputable def nativeTerminalPauliAccept (v packets : ℕ) (π : Equiv.Perm (Positions v))
    (b : Qubits packets) : Finset (NativeMeasuredWord (packets*(3*7^v))) :=
  Finset.univ.filter fun y =>
    decodeRegisterZ v packets π (fun _ => ⟨0,0⟩) (nativeTerminalPauliReport v packets y) = some b

/-- Packetwise physical Pauli labels in the original measured-word chart. -/
def nativeTerminalPauliErrors (v packets : ℕ)
    (q : NativeMeasuredWord (packets*(3*7^v)) × NativeMeasuredWord (packets*(3*7^v))) : RegisterKeys v packets :=
  fun j => ⟨nativeTerminalPauliReport v packets q.1 j,nativeTerminalPauliReport v packets q.2 j⟩

/-- Put the actual authenticated input (with its consumed pad removed)
into the native packet twirl chart, with an arbitrary quantum reference. -/
noncomputable def nativeTerminalPauliInput {R : Type*} {v packets : ℕ}
    (π : Equiv.Perm (Positions v)) (ψ : Qubits packets → R → ℂ) :
    NativeMeasuredWord (packets*(3*7^v)) × R → ℂ :=
  fun x => encodeRegister v packets π (fun _ => ⟨0,0⟩) ψ (nativeTerminalPauliReport v packets x.1) x.2

private theorem cvqcPrivate1_terminalPauli_shift_trapZero {R : Type*} {v packets : ℕ}
    (π : Equiv.Perm (Positions v)) (ψ : Qubits packets → R → ℂ)
    (b : Qubits packets) (j : Fin packets)
    (q : NativeMeasuredWord (packets*(3*7^v)) × NativeMeasuredWord (packets*(3*7^v)))
    (hTrap : ¬ (MeasurementBasis.z.flipSupport (nativeTerminalPauliErrors v packets q j)).map π.symm.toEmbedding ⊆
      MeasurementBasis.z.unchecked)
    (decoded : NativeMeasuredWord (packets*(3*7^v))) (hDecoded : decoded ∈ nativeTerminalPauliAccept v packets π b)
    (r : R) : nativeTerminalPauliInput π ψ (decoded+q.1,r) = 0 := by
  let e := nativeTerminalPauliErrors v packets q
  let k (_ : Fin packets) : Pad (Positions v) := ⟨0,0⟩
  let raw := nativeTerminalPauliReport v packets decoded
  have h := terminalAttackedDecodedDensity_trapZero π e k ψ raw b j hTrap
  have ha : decodeRegisterZ v packets π k raw = some b := (Finset.mem_filter.mp hDecoded).2
  simp only [terminalAttackedDecodedDensity,if_pos ha] at h
  let c := terminalAttackedRegister π e k ψ raw r
  have hZero : c * star c = 0 := congrArg (fun M : Matrix R R ℂ => M r r) h
  have hc : c = 0 := by
    rcases mul_eq_zero.mp hZero with h0 | h0
    · exact h0
    · exact star_eq_zero.mp h0
  dsimp only [c] at hc
  rw [terminalAttackedRegister_physical] at hc
  have hPhase : (∏ i, PauliBinary.sign ((e i).z ⬝ᵥ (raw i+(e i).x))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun _ _ => PauliBinary.sign_ne_zero _)
  exact (mul_eq_zero.mp hc).resolve_left hPhase

/-- In the exact arbitrary native measured-Pauli expansion, a terminal
label that hits a checked trap has zero accepted vector for each hidden
decoded result, regardless of the outer ciphertext continuation. -/
theorem nativeTerminalPauliDiagonal_trapZero {R B : Type*} [Fintype R] {v packets : ℕ}
    (π : Equiv.Perm (Positions v)) (ψ : Qubits packets → R → ℂ) (b : Qubits packets)
    (F : (NativeMeasuredWord (packets*(3*7^v)) × NativeMeasuredWord (packets*(3*7^v))) → Matrix B R ℂ)
    (q : NativeMeasuredWord (packets*(3*7^v)) × NativeMeasuredWord (packets*(3*7^v)))
    (j : Fin packets)
    (hTrap : ¬ (MeasurementBasis.z.flipSupport (nativeTerminalPauliErrors v packets q j)).map π.symm.toEmbedding ⊆
      MeasurementBasis.z.unchecked) :
    ∀ y ∈ nativeTerminalPauliAccept v packets π b,
      retainedDecodedPauliBranch F y q *ᵥ nativeTerminalPauliInput π ψ = 0 := by
  intro y hy
  rw [nativePacketDecodedPauliBranch_apply]
  have hZero : (fun r => nativeTerminalPauliInput π ψ (y+q.1,r)) = 0 :=
    funext (cvqcPrivate1_terminalPauli_shift_trapZero π ψ b j q hTrap y hy)
  rw [hZero,Matrix.mulVec_zero,smul_zero]

private theorem cvqcPrivate1_terminalPauli_decode_shift {v : ℕ} (π : Equiv.Perm (Positions v))
    (e : Pad (Positions v)) (raw : Report v) (b : Bool)
    (hLow : (MeasurementBasis.z.flipSupport e).card < 3^v)
    (hRaw : MeasurementBasis.z.decode v π ⟨0,0⟩ raw = some b) :
    MeasurementBasis.z.decode v π ⟨0,0⟩ (raw+e.x) =
      if MeasurementBasis.z.undetectedFlip v π e then some b else none := by
  let zero : Pad (Positions v) := ⟨0,0⟩
  have hAdd : (raw+e.x)+(0+e.x) = raw+0 := by
    funext i
    simp only [Pi.add_apply,Pi.zero_apply,zero_add,add_zero,add_assoc]
    have h : ∀ a : ZMod 2, a+a=0 := by decide
    rw [h,add_zero]
  have hShift : MeasurementBasis.z.decode v π (MeasurementBasis.z.translateKey e zero) (raw+e.x) =
      MeasurementBasis.z.decode v π zero raw := by
    change decodeRawZ _ π (MeasurementBasis.z.translateKey e zero) (raw+e.x) = decodeRawZ _ π zero raw
    unfold decodeRawZ
    have hIndex : rawZIndex π (MeasurementBasis.z.translateKey e zero) (raw+e.x) = rawZIndex π zero raw := by
      exact congrArg (· ∘ π) hAdd
    simp only [hIndex]
  exact MeasurementBasis.z.decode_lowWeight π e zero (raw+e.x) b hLow (hShift.trans hRaw)

private theorem cvqcPrivate1_terminalPauli_decode_shift_of_decode {v packets : ℕ} (π : Equiv.Perm (Positions v))
    (q : NativeMeasuredWord (packets*(3*7^v)) × NativeMeasuredWord (packets*(3*7^v)))
    (hLow : ∀ j, (MeasurementBasis.z.flipSupport (nativeTerminalPauliErrors v packets q j)).card < 3^v)
    (raw : NativeMeasuredWord (packets*(3*7^v))) (b : Qubits packets)
    (hDecode : decodeRegisterZ v packets π (fun _ => ⟨0,0⟩) (nativeTerminalPauliReport v packets raw) = some b) :
    decodeRegisterZ v packets π (fun _ => ⟨0,0⟩) (nativeTerminalPauliReport v packets (raw+q.1)) =
      if ∀ j, MeasurementBasis.z.undetectedFlip v π (nativeTerminalPauliErrors v packets q j) then some b else none := by
  let e := nativeTerminalPauliErrors v packets q
  have hAt := (decodeRegisterZ_eq_some v packets π _ _ b).mp hDecode
  have hStep (j : Fin packets) :
      MeasurementBasis.z.decode v π ⟨0,0⟩ (nativeTerminalPauliReport v packets (raw+q.1) j) =
        if MeasurementBasis.z.undetectedFlip v π (e j) then some (b j) else none :=
    cvqcPrivate1_terminalPauli_decode_shift π (e j) (nativeTerminalPauliReport v packets raw j) (b j) (hLow j) (hAt j)
  by_cases hp : ∀ j, MeasurementBasis.z.undetectedFlip v π (e j)
  · rw [if_pos hp,decodeRegisterZ_eq_some]
    intro j
    exact (hStep j).trans (if_pos (hp j))
  · rw [if_neg hp]
    obtain ⟨j,hj⟩ := not_forall.mp hp
    cases he : decodeRegisterZ v packets π (fun _ => ⟨0,0⟩) (nativeTerminalPauliReport v packets (raw+q.1)) with
    | none => rfl
    | some a =>
      have h' := (decodeRegisterZ_eq_some v packets π _ _ a).mp he j
      have hZero := (hStep j).trans (if_neg hj)
      change MeasurementBasis.z.decode _ _ _ _ = _ at h'
      rw [hZero] at h'
      contradiction

/-- Sum the exact positive hidden-report rows of a given terminal Pauli
label. If its low-weight flips pass, the remaining operator is precisely
the selected logical Born conditional state on the surviving system. -/
theorem nativeTerminalPauliPlainRows_lowWeight {R : Type*} {v packets : ℕ}
    (π : Equiv.Perm (Positions v)) (ψ : Qubits packets → R → ℂ) (b : Qubits packets)
    (q : NativeMeasuredWord (packets*(3*7^v)) × NativeMeasuredWord (packets*(3*7^v)))
    (hLow : ∀ j, (MeasurementBasis.z.flipSupport (nativeTerminalPauliErrors v packets q j)).card < 3^v) :
    (∑ y ∈ nativeTerminalPauliAccept v packets π b,
      let u (r : R) := nativeTerminalPauliInput π ψ (y+q.1,r)
      Matrix.vecMulVec u (star u)) =
    if ∀ j, MeasurementBasis.z.undetectedFlip v π (nativeTerminalPauliErrors v packets q j) then
      Matrix.vecMulVec (ψ b) (star (ψ b)) else 0 := by
  let e := nativeTerminalPauliErrors v packets q
  let W := NativeMeasuredWord (packets*(3*7^v))
  let δ := nativeTerminalPauliReport v packets
  let k (_ : Fin packets) : Pad (Positions v) := ⟨0,0⟩
  let d (y : W) := decodeRegisterZ v packets π k (δ y)
  let u (y : W) (r : R) := nativeTerminalPauliInput π ψ (y,r)
  let D (y : W) := Matrix.vecMulVec (u y) (star (u y))
  have hShift (x : W) : (x+q.1)+q.1 = x := by
    funext i
    exact (by decide : ∀ a b : ZMod 2, (a+b)+b=a) (x i) (q.1 i)
  have hStep (y : W) (b' : Qubits packets) (h : d y = some b') :
      d (y+q.1) = if ∀ j, MeasurementBasis.z.undetectedFlip v π (e j) then some b' else none :=
    cvqcPrivate1_terminalPauli_decode_shift_of_decode π q hLow y b' h
  have hD (y : W) (h : d y = none) : D y = 0 := by
    ext r s
    change encodeRegister v packets π k ψ (δ y) r *
      star (encodeRegister v packets π k ψ (δ y) s) = 0
    have hz : encodeRegister v packets π k ψ (δ y) r = 0 := by
      rw [encodeRegister_decodeZ_factor]
      change decodeRegisterZ v packets π k (δ y) = none at h
      rw [h]
    rw [hz,zero_mul]
  rw [nativeTerminalPauliAccept,Finset.sum_filter]
  change (∑ y : W, if d y = some b then D (y+q.1) else 0) = _
  by_cases hp : ∀ j, MeasurementBasis.z.undetectedFlip v π (e j)
  · rw [if_pos hp]
    have hTerm (y : W) :
        (if d y = some b then D (y+q.1) else 0) =
          if d (y+q.1) = some b then D (y+q.1) else 0 := by
      apply if_congr _ rfl rfl
      constructor
      · intro h
        exact (hStep y b h).trans (if_pos hp)
      · intro h
        exact (show d y = d ((y+q.1)+q.1) by rw [hShift]).trans ((hStep (y+q.1) b h).trans (if_pos hp))
    simp only [hTerm]
    let translate : W ≃ W := Equiv.addRight q.1
    calc
      _ = ∑ y : W, if d y = some b then D y else 0 := translate.sum_comp _
      _ = ∑ y : RegisterBasis v packets, if decodeRegisterZ v packets π k y = some b then
          Matrix.vecMulVec (encodeRegister v packets π k ψ y) (star (encodeRegister v packets π k ψ y)) else 0 := by
        exact δ.sum_comp (fun y : RegisterBasis v packets =>
          if decodeRegisterZ v packets π k y = some b then
            Matrix.vecMulVec (encodeRegister v packets π k ψ y) (star (encodeRegister v packets π k ψ y)) else 0)
      _ = _ := decodedRegisterZDensity_eq v packets π k ψ b
  · rw [if_neg hp]
    apply Finset.sum_eq_zero
    intro y _
    by_cases h : d y = some b
    · rw [if_pos h]
      exact hD _ ((hStep y b h).trans (if_neg hp))
    · rw [if_neg h]

private theorem cvqcPrivate1_nativeTerminalPauliDiagonalRow_density {R B : Type*} [Fintype R] {v packets : ℕ}
    (π : Equiv.Perm (Positions v)) (ψ : Qubits packets → R → ℂ)
    (F : (NativeMeasuredWord (packets*(3*7^v)) × NativeMeasuredWord (packets*(3*7^v))) → Matrix B R ℂ)
    (q : NativeMeasuredWord (packets*(3*7^v)) × NativeMeasuredWord (packets*(3*7^v)))
    (y : NativeMeasuredWord (packets*(3*7^v))) :
    let ν := retainedDecodedPauliBranch F y q *ᵥ nativeTerminalPauliInput π ψ
    let u (r : R) := nativeTerminalPauliInput π ψ (y+q.1,r)
    Matrix.vecMulVec ν (star ν) = CCZInjection.physicalConjugation (F q) (Matrix.vecMulVec u (star u)) := by
  intro ν u
  change Matrix.vecMulVec (retainedDecodedPauliBranch F y q *ᵥ nativeTerminalPauliInput π ψ)
    (star (retainedDecodedPauliBranch F y q *ᵥ nativeTerminalPauliInput π ψ)) = _
  rw [nativePacketDecodedPauliBranch_apply,CCZInjection.physicalConjugation_dyad]
  let a := PauliBinary.sign (q.2 ⬝ᵥ (y+q.1))
  have unitSign (t : ZMod 2) : PauliBinary.sign t * star (PauliBinary.sign t) = 1 := by
    by_cases h : t = 0 <;> simp [PauliBinary.sign,h]
  have ha : a * star a = 1 := unitSign _
  ext x z
  change (a * (F q *ᵥ u) x) * star (a * (F q *ᵥ u) z) = (F q *ᵥ u) x * star ((F q *ᵥ u) z)
  rw [star_mul]
  calc
    _ = (a * star a) * ((F q *ᵥ u) x * star ((F q *ᵥ u) z)) := by ring
    _ = _ := by rw [ha,one_mul]

/-- Every actual low-weight terminal Pauli diagonal preserves the ideal
selected output operator, after summing its own accepted hidden reports
and retaining the whole raw-dependent ciphertext map. -/
theorem nativeTerminalPauliDiagonal_lowWeight {R B : Type*} [Fintype R] {v packets : ℕ}
    (π : Equiv.Perm (Positions v)) (ψ : Qubits packets → R → ℂ) (b : Qubits packets)
    (F : (NativeMeasuredWord (packets*(3*7^v)) × NativeMeasuredWord (packets*(3*7^v))) → Matrix B R ℂ)
    (q : NativeMeasuredWord (packets*(3*7^v)) × NativeMeasuredWord (packets*(3*7^v)))
    (hLow : ∀ j, (MeasurementBasis.z.flipSupport (nativeTerminalPauliErrors v packets q j)).card < 3^v) :
    (∑ y ∈ nativeTerminalPauliAccept v packets π b,
      let ν := retainedDecodedPauliBranch F y q *ᵥ nativeTerminalPauliInput π ψ
      Matrix.vecMulVec ν (star ν)) =
    if ∀ j, MeasurementBasis.z.undetectedFlip v π (nativeTerminalPauliErrors v packets q j) then
      CCZInjection.physicalConjugation (F q) (Matrix.vecMulVec (ψ b) (star (ψ b))) else 0 := by
  simp only [cvqcPrivate1_nativeTerminalPauliDiagonalRow_density,← map_sum,nativeTerminalPauliPlainRows_lowWeight π ψ b q hLow]
  split
  · rfl
  · exact map_zero _

/-- The sum of all positive accepted rows for one fixed outer Pauli
label and its entire original raw report. -/
noncomputable def nativeTerminalPauliAcceptedMass {R B : Type*} [Fintype R] [Fintype B] {v packets : ℕ}
    (π : Equiv.Perm (Positions v)) (ψ : Qubits packets → R → ℂ)
    (F : (NativeMeasuredWord (packets*(3*7^v)) × NativeMeasuredWord (packets*(3*7^v))) → Matrix B R ℂ)
    (q : NativeMeasuredWord (packets*(3*7^v)) × NativeMeasuredWord (packets*(3*7^v))) : ℝ :=
  ∑ b : Qubits packets, ∑ y ∈ nativeTerminalPauliAccept v packets π b,
    ∑ z : B, ‖(retainedDecodedPauliBranch F y q *ᵥ nativeTerminalPauliInput π ψ) z‖^2

/-- Every compatible hidden terminal report is charged once. The
accepted diagonal's total mass is bounded by the fixed ciphertext
reference mass before any trap-conditioned acceptance. -/
theorem nativeTerminalPauliAcceptedMass_le {R B : Type*} [Fintype R] [Fintype B] {v packets : ℕ}
    (π : Equiv.Perm (Positions v)) (ψ : Qubits packets → R → ℂ)
    (F : (NativeMeasuredWord (packets*(3*7^v)) × NativeMeasuredWord (packets*(3*7^v))) → Matrix B R ℂ)
    (q : NativeMeasuredWord (packets*(3*7^v)) × NativeMeasuredWord (packets*(3*7^v))) :
    nativeTerminalPauliAcceptedMass π ψ F q ≤
      refMass (∑ b : Qubits packets, Matrix.vecMulVec (ψ b) (star (ψ b))) (F q) := by
  let W := NativeMeasuredWord (packets*(3*7^v))
  let d (y : W) := decodeRegisterZ v packets π (fun _ => ⟨0,0⟩) (nativeTerminalPauliReport v packets y)
  let u (y : W) (r : R) := nativeTerminalPauliInput π ψ (y,r)
  let mass (y : W) := refMass (Matrix.vecMulVec (u y) (star (u y))) (F q)
  have hNonneg (y : W) : 0 ≤ mass y := by
    simp only [mass,refMass_ket]
    positivity
  have hAt (y : W) :
      (∑ z : B, ‖(retainedDecodedPauliBranch F y q *ᵥ nativeTerminalPauliInput π ψ) z‖^2) =
        mass (y+q.1) := by
    rw [nativePacketDecodedPauliBranch_apply]
    simp only [mass,refMass_ket]
    have hUnit (p : ZMod 2) : ‖PauliBinary.sign p‖ = 1 := by
      by_cases h : p = 0 <;> simp [PauliBinary.sign,h]
    simp only [Pi.smul_apply,smul_eq_mul,norm_mul,hUnit,one_mul,u]
  have hBudget : ∑ y : W, mass y = refMass (∑ b : Qubits packets, Matrix.vecMulVec (ψ b) (star (ψ b))) (F q) := by
    have hDensity := targetSelectedTerminalDensity_eq π (fun _ => ⟨0,0⟩) [] ψ (some [])
    simp only [List.map_nil,targetSelectedTerminalOutput,targetTerminalOutput,List.all_nil,if_true] at hDensity
    let δ := nativeTerminalPauliReport v packets
    rw [← refMass_sum]
    apply congrArg (fun X : Matrix R R ℂ => refMass X (F q))
    have hChart := δ.sum_comp (fun r : RegisterBasis v packets =>
      Matrix.vecMulVec (encodeRegister v packets π (fun _ => ⟨0,0⟩) ψ r)
        (star (encodeRegister v packets π (fun _ => ⟨0,0⟩) ψ r)))
    exact hChart.trans hDensity
  unfold nativeTerminalPauliAcceptedMass
  simp only [hAt,nativeTerminalPauliAccept,Finset.sum_filter]
  change (∑ b : Qubits packets, ∑ y : W, if d y = some b then mass (y+q.1) else 0) ≤ _
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ y : W, mass (y+q.1) := by
      apply Finset.sum_le_sum
      intro y _
      cases hd : d y with
      | none => simp [hNonneg (y+q.1)]
      | some b =>
        simp only [Option.some.injEq,Finset.sum_ite_eq,Finset.mem_univ,if_true,le_refl]
    _ = ∑ y : W, mass y := Equiv.sum_comp (Equiv.addRight q.1) mass
    _ = _ := hBudget

/-- The real positive diagonal mass of a high-weight terminal Pauli is
bounded by the unchecked-trap probability in the original secret
permutation average. The outer ciphertext operator may retain the
entire original report and is fixed for this outer history. -/
theorem nativeTerminalPauliAcceptedMass_highWeight {R B : Type*} [Fintype R] [Fintype B] {v packets : ℕ}
    (ψ : Qubits packets → R → ℂ)
    (F : (NativeMeasuredWord (packets*(3*7^v)) × NativeMeasuredWord (packets*(3*7^v))) → Matrix B R ℂ)
    (q : NativeMeasuredWord (packets*(3*7^v)) × NativeMeasuredWord (packets*(3*7^v))) (j : Fin packets)
    (hHigh : 3^v ≤ (MeasurementBasis.z.flipSupport (nativeTerminalPauliErrors v packets q j)).card) :
    let μ := refMass (∑ b : Qubits packets, Matrix.vecMulVec (ψ b) (star (ψ b))) (F q)
    (Fintype.card (Equiv.Perm (Positions v)) : ℝ)⁻¹ *
      (∑ π : Equiv.Perm (Positions v), nativeTerminalPauliAcceptedMass π ψ F q) ≤ μ * (2 / 3 : ℝ)^(3^v) := by
  intro μ
  let V := Positions v
  let W := MeasurementBasis.z.flipSupport (nativeTerminalPauliErrors v packets q j)
  let free : Finset V := MeasurementBasis.z.unchecked
  have hN : Fintype.card V = 3*7^v := by simp [V,Positions,Fintype.card_prod]
  have hFree : free.card = 2*7^v := by
    simpa only [Fintype.card_fin] using unchecked_card (ι := Fin (7^v)) MeasurementBasis.z
  have hμ : 0 ≤ μ := by
    dsimp only [μ]
    rw [refMass_sum]
    simp only [refMass_ket]
    positivity
  let f (π : Equiv.Perm V) := nativeTerminalPauliAcceptedMass π.symm ψ F q
  have hh := highWeightMeasurement_mass_le (7^v) (3^v) hN W free hHigh hFree μ hμ f
  have hResult : ∀ π : Equiv.Perm V, f π ≤ if W.map π.toEmbedding ⊆ free then μ else 0 := by
    intro π
    by_cases ht : W.map π.toEmbedding ⊆ free
    · rw [if_pos ht]
      exact nativeTerminalPauliAcceptedMass_le π.symm ψ F q
    · rw [if_neg ht]
      have hz (b : Qubits packets) (y : NativeMeasuredWord (packets*(3*7^v)))
          (hy : y ∈ nativeTerminalPauliAccept v packets π.symm b) :
          retainedDecodedPauliBranch F y q *ᵥ nativeTerminalPauliInput π.symm ψ = 0 := by
        apply nativeTerminalPauliDiagonal_trapZero π.symm ψ b F q j _ y hy
        simpa only [W,free,Equiv.symm_symm] using ht
      change (∑ b : Qubits packets, ∑ y ∈ nativeTerminalPauliAccept v packets π.symm b,
         ∑ z : B, ‖(retainedDecodedPauliBranch F y q *ᵥ nativeTerminalPauliInput π.symm ψ) z‖^2) ≤ 0
      apply le_of_eq
      apply Finset.sum_eq_zero
      intro b _
      apply Finset.sum_eq_zero
      intro y hy
      simp [hz b y hy]
  have hFinal := hh hResult
  change (Fintype.card (Equiv.Perm V) : ℝ)⁻¹ *
      (∑ π : Equiv.Perm V, nativeTerminalPauliAcceptedMass π.symm ψ F q) ≤ _ at hFinal
  rw [show (∑ π : Equiv.Perm V, nativeTerminalPauliAcceptedMass π.symm ψ F q) =
      ∑ π : Equiv.Perm V, nativeTerminalPauliAcceptedMass π ψ F q from
    Equiv.sum_comp (Equiv.inv (Equiv.Perm V)) (fun π => nativeTerminalPauliAcceptedMass π ψ F q)] at hFinal
  exact hFinal

end QSampVerif.NativeFixedTranscript

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativePacketPauliHighWeight


set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 6000
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity TrapCode Distillation
open scoped Matrix ComplexOrder Classical

/-- A high-weight read is selected from the actual chronological Pauli labels,
with its physical support specified before the secret trap permutation. -/
structure NativePacketHighRead (v : ℕ) where
  basis : MeasurementBasis
  support : Finset (Positions v)
  high : 3^v ≤ support.card

/-- Sum over the hidden trap permutation for each physical Pauli history
and charge its weight to the same reference budget. -/
theorem nativePacketFirstHigh_mass_le {v : ℕ} {History : Type*} [Fintype History]
    (firstHigh : History → Option (NativePacketHighRead v))
    (accepted : History → Equiv.Perm (Positions v) → ℝ) (μ : History → ℝ)
    (hNonneg : ∀ q, 0 ≤ μ q) (hBudget : ∀ q π, accepted q π ≤ μ q)
    (hTrapZero : ∀ q π r, firstHigh q = some r →
      ¬ r.support.map π.symm.toEmbedding ⊆ r.basis.unchecked → accepted q π = 0) :
    (Fintype.card (Equiv.Perm (Positions v)) : ℝ)⁻¹ *
      (∑ π : Equiv.Perm (Positions v), ∑ q : History,
        if (firstHigh q).isSome then accepted q π else 0) ≤
      (2 / 3 : ℝ) ^ (3^v) * ∑ q : History, μ q := by
  let V := Positions v
  let δ : ℝ := (2 / 3 : ℝ) ^ (3^v)
  have hEach (q : History) : (Fintype.card (Equiv.Perm V) : ℝ)⁻¹ *
      (∑ π : Equiv.Perm V, if (firstHigh q).isSome then accepted q π else 0) ≤ δ * μ q := by
    cases hr : firstHigh q with
    | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, if_false, Finset.sum_const_zero, mul_zero]
      exact mul_nonneg (by positivity) (hNonneg q)
    | some r =>
      have hN : Fintype.card V = 3*7^v := by simp [V,Positions,Fintype.card_prod]
      have hFree : (r.basis.unchecked : Finset V).card = 2*7^v := by
        simpa only [Fintype.card_fin] using unchecked_card (ι := Fin (7^v)) r.basis
      have hDom (π : Equiv.Perm V) : accepted q π.symm ≤
          if r.support.map π.toEmbedding ⊆ r.basis.unchecked then μ q else 0 := by
        by_cases hp : r.support.map π.toEmbedding ⊆ r.basis.unchecked
        · rw [if_pos hp]
          exact hBudget q π.symm
        · rw [if_neg hp,hTrapZero q π.symm r hr (by simpa only [Equiv.symm_symm] using hp)]
      have h := highWeightMeasurement_mass_le (V := V) (7^v) (3^v) hN r.support r.basis.unchecked
        r.high hFree (μ q) (hNonneg q) (fun π : Equiv.Perm V => accepted q π.symm) hDom
      rw [show (∑ π : Equiv.Perm V, accepted q π.symm) = ∑ π : Equiv.Perm V, accepted q π from
        Equiv.sum_comp (Equiv.inv (Equiv.Perm V)) (accepted q)] at h
      simpa only [hr,Option.isSome_some,if_true,mul_comm] using h
  rw [Finset.sum_comm, Finset.mul_sum]
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum (fun q _ => hEach q)

/-- Sum the accepted first-high trajectories over the full native reports
and Pauli coefficients of an arbitrary prover. A checked trap zero kills
its complete positive accepting weight. The ciphertext reference budget
is charged once per outer path with no conditioning on the secret traps. -/
theorem nativePacketPauliHistory_highWeight_le {v n : ℕ} {A C : ℕ → Type}
    [∀ k, Fintype (A k)] [∀ k, Fintype (C k)]
    (width : ℕ → ℕ) (step : ℕ → RoundStep n)
    (select : ∀ k, Transcript → Qubits (step k).outW.length → NativeMeasuredWord (width k))
    (next : Transcript → Str) (initial : Transcript)
    (physical : ∀ k, Transcript → NativeMeasuredWord (width k) × A k ≃ Qubits n)
    (plain : ∀ k, NativeMeasuredWord (width k) × C (k+1) ≃ C k)
    (K : Matrix (Qubits n) (C 0) ℂ) (Ω : ∀ k, Matrix (C k) (C k) ℂ)
    (hΩ : ∀ k, Ω k = nativePacketInitialReference (plain k) (Ω (k+1))) (rounds : ℕ)
    (hPos : (Ω rounds).PosSemidef)
    (firstHigh : NativePacketPauliHistory width step rounds → Option (NativePacketHighRead v))
    (accepted : NativePacketPauliHistory width step rounds → Equiv.Perm (Positions v) → ℝ)
    (hBudget : ∀ q π, accepted q π ≤ refMass (Ω rounds)
      (nativePacketPauliHistoryOperator width step select next initial physical plain K rounds q))
    (hTrapZero : ∀ q π r, firstHigh q = some r →
      ¬ r.support.map π.symm.toEmbedding ⊆ r.basis.unchecked → accepted q π = 0) :
    (Fintype.card (Equiv.Perm (Positions v)) : ℝ)⁻¹ *
      (∑ π : Equiv.Perm (Positions v), ∑ q : NativePacketPauliHistory width step rounds,
        if (firstHigh q).isSome then accepted q π else 0) ≤
      (2 / 3 : ℝ) ^ (3^v) * refMass (Ω 0) K := by
  let mass (q : NativePacketPauliHistory width step rounds) := refMass (Ω rounds)
    (nativePacketPauliHistoryOperator width step select next initial physical plain K rounds q)
  have hNonneg (q : NativePacketPauliHistory width step rounds) : 0 ≤ mass q :=
    (RCLike.nonneg_iff.mp (hPos.mul_mul_conjTranspose_same
      (nativePacketPauliHistoryOperator width step select next initial physical plain K rounds q)).trace_nonneg).1
  have h := nativePacketFirstHigh_mass_le firstHigh accepted mass hNonneg hBudget hTrapZero
  change _ ≤ (2 / 3 : ℝ) ^ (3^v) * ∑ q : NativePacketPauliHistory width step rounds,
    refMass (Ω rounds) (nativePacketPauliHistoryOperator width step select next initial physical plain K rounds q) at h
  rwa [nativePacketPauliHistory_reference width step select next initial physical plain K Ω hΩ rounds] at h

end QSampVerif.NativeFixedTranscript

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativePreparedPacketPauliHistory


set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity Distillation TrapCode
open scoped Matrix Kronecker Classical ComplexOrder

private abbrev cvqcPrivate3_Word (m : ℕ → ℕ) (k : ℕ) := NativeMeasuredWord (m k)
private abbrev cvqcPrivate3_Label (m : ℕ → ℕ) (k : ℕ) := cvqcPrivate3_Word m k × cvqcPrivate3_Word m k

/-- Insert the maximally mixed measured word in the chart of the
original physical read, then transport the entire reference through its
actual loaded preparation. -/
noncomputable def nativePreparedPacketReference {width : ℕ} {B C : Type*} [Fintype C]
    (W : Matrix (NativeMeasuredWord width × C) B ℂ)
    (Ω : Matrix C C ℂ) : Matrix B B ℂ :=
  let M := NativeMeasuredWord width
  Wᴴ * ((((Fintype.card M : ℂ)⁻¹) • (1 : Matrix M M ℂ)) ⊗ₖ Ω) * W

/-- One exact measured-Pauli coefficient of the literal native reply
after a possibly non-permutation original physical preparation. -/
noncomputable def nativePreparedPacketPauliBranch {n width : ℕ} {A B C : Type*}
    [Fintype B] [Fintype A] [Fintype C]
    (step : RoundStep n) (select : Qubits step.outW.length → NativeMeasuredWord width) (msg : Str)
    (physical : NativeMeasuredWord width × A ≃ Qubits n)
    (W : Matrix (NativeMeasuredWord width × C) B ℂ)
    (K : Matrix (Qubits n) B ℂ) (raw : Qubits step.outW.length)
    (q : NativeMeasuredWord width × NativeMeasuredWord width) : Matrix (Qubits n) C ℂ :=
  nativePacketPauliCarriedRawBranch step select msg physical ((K * Wᴴ).submatrix physical id) raw q

/-- The exact Pauli and full raw reply refinements preserve the original
reference budget through the physical preparation matrix itself. -/
theorem nativePreparedPacketPauliBranch_reference {n width : ℕ} {A B C : Type*}
    [Fintype B] [Fintype A] [Fintype C]
    (step : RoundStep n) (select : Qubits step.outW.length → NativeMeasuredWord width) (msg : Str)
    (physical : NativeMeasuredWord width × A ≃ Qubits n)
    (W : Matrix (NativeMeasuredWord width × C) B ℂ)
    (K : Matrix (Qubits n) B ℂ) (Ω : Matrix C C ℂ) :
    (∑ raw : Qubits step.outW.length, ∑ q : NativeMeasuredWord width × NativeMeasuredWord width,
      refMass Ω (nativePreparedPacketPauliBranch step select msg physical W K raw q)) =
      refMass (nativePreparedPacketReference W Ω) K := by
  unfold nativePreparedPacketPauliBranch
  rw [nativePacketPauliCarriedRawBranch_reference,nativePacket_refMass_reindex_rows]
  simp only [refMass,nativePreparedPacketReference,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]

/-- Carry the actual native coefficients in chronological order, using
the physical preparations from the same fixed public history. -/
noncomputable def nativePreparedPacketHistoryOperator {n : ℕ} {A C : ℕ → Type}
    [∀ k, Fintype (A k)] [∀ k, Fintype (C k)]
    (m : ℕ → ℕ) (step : ℕ → RoundStep n)
    (select : ∀ k, Transcript → Qubits (step k).outW.length → cvqcPrivate3_Word m k)
    (next : Transcript → Str) (initial : Transcript)
    (physical : ∀ k, Transcript → cvqcPrivate3_Word m k × A k ≃ Qubits n)
    (W : ∀ k, Transcript → Matrix (cvqcPrivate3_Word m k × C (k+1)) (C k) ℂ)
    (K : Matrix (Qubits n) (C 0) ℂ) :
    (k : ℕ) → NativePacketPauliHistory m step k → Matrix (Qubits n) (C k) ℂ
  | 0,_ => K
  | k+1,(old,raw,q) =>
    let tr := nativePacketPauliTranscript m step next initial k old
    nativePreparedPacketPauliBranch (step k) (select k tr) (next tr) (physical k tr) (W k tr)
      (nativePreparedPacketHistoryOperator m step select next initial physical W K k old) raw q

/-- The adaptive chronological coefficient sum preserves the original
reference budget even when each prescribed full read is a physical
Clifford operation. All original reports remain in the history. -/
theorem nativePreparedPacketHistory_reference {n : ℕ} {A C : ℕ → Type}
    [∀ k, Fintype (A k)] [∀ k, Fintype (C k)]
    (m : ℕ → ℕ) (step : ℕ → RoundStep n)
    (select : ∀ k, Transcript → Qubits (step k).outW.length → cvqcPrivate3_Word m k)
    (next : Transcript → Str) (initial : Transcript)
    (physical : ∀ k, Transcript → cvqcPrivate3_Word m k × A k ≃ Qubits n)
    (W : ∀ k, Transcript → Matrix (cvqcPrivate3_Word m k × C (k+1)) (C k) ℂ)
    (K : Matrix (Qubits n) (C 0) ℂ) (Ω : ∀ k, Matrix (C k) (C k) ℂ)
    (hReference : ∀ k tr, Ω k = nativePreparedPacketReference (W k tr) (Ω (k+1))) (rounds : ℕ) :
    (∑ history : NativePacketPauliHistory m step rounds, refMass (Ω rounds)
      (nativePreparedPacketHistoryOperator m step select next initial physical W K rounds history)) =
        refMass (Ω 0) K := by
  induction rounds with
  | zero =>
    change (∑ _ : Unit, refMass (Ω 0) K) = _
    simp
  | succ k ih =>
    rw [← ih]
    change (∑ history : NativePacketPauliHistory m step k ×
         (Qubits (step k).outW.length × cvqcPrivate3_Label m k),
        refMass (Ω (k+1)) (nativePreparedPacketHistoryOperator m step select next initial physical W K (k+1) history)) = _
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro prev _
    rw [Fintype.sum_prod_type]
    let tr := nativePacketPauliTranscript m step next initial k prev
    let prior := nativePreparedPacketHistoryOperator m step select next initial physical W K k prev
    rw [hReference k tr]
    exact nativePreparedPacketPauliBranch_reference (step k) (select k tr) (next tr)
      (physical k tr) (W k tr) prior (Ω (k+1))

/-- A first high physical Pauli incurs exactly one hidden trap estimate
in the original prepared native history. The trajectory weight is
charged to the reference transported by the actual read matrices. -/
theorem nativePreparedPacketHistory_firstHigh_le {v n : ℕ} {A C : ℕ → Type}
    [∀ k, Fintype (A k)] [∀ k, Fintype (C k)]
    (m : ℕ → ℕ) (step : ℕ → RoundStep n)
    (select : ∀ k, Transcript → Qubits (step k).outW.length → cvqcPrivate3_Word m k)
    (next : Transcript → Str) (initial : Transcript)
    (physical : ∀ k, Transcript → cvqcPrivate3_Word m k × A k ≃ Qubits n)
    (W : ∀ k, Transcript → Matrix (cvqcPrivate3_Word m k × C (k+1)) (C k) ℂ)
    (K : Matrix (Qubits n) (C 0) ℂ) (Ω : ∀ k, Matrix (C k) (C k) ℂ)
    (hReference : ∀ k tr, Ω k = nativePreparedPacketReference (W k tr) (Ω (k+1))) (rounds : ℕ)
    (hPos : (Ω rounds).PosSemidef)
    (firstHigh : NativePacketPauliHistory m step rounds → Option (NativePacketHighRead v))
    (accepted : NativePacketPauliHistory m step rounds → Equiv.Perm (Positions v) → ℝ)
    (hBudget : ∀ q π, accepted q π ≤ refMass (Ω rounds)
      (nativePreparedPacketHistoryOperator m step select next initial physical W K rounds q))
    (hTrapZero : ∀ q π r, firstHigh q = some r →
      ¬ r.support.map π.symm.toEmbedding ⊆ r.basis.unchecked → accepted q π = 0) :
    (Fintype.card (Equiv.Perm (Positions v)) : ℝ)⁻¹ *
      (∑ π : Equiv.Perm (Positions v), ∑ q : NativePacketPauliHistory m step rounds,
        if (firstHigh q).isSome then accepted q π else 0) ≤ (2 / 3 : ℝ) ^ (3^v) * refMass (Ω 0) K := by
  let mass (q : NativePacketPauliHistory m step rounds) := refMass (Ω rounds)
    (nativePreparedPacketHistoryOperator m step select next initial physical W K rounds q)
  have hNonneg (q : NativePacketPauliHistory m step rounds) : 0 ≤ mass q :=
    (RCLike.nonneg_iff.mp (hPos.mul_mul_conjTranspose_same
      (nativePreparedPacketHistoryOperator m step select next initial physical W K rounds q)).trace_nonneg).1
  have h := nativePacketFirstHigh_mass_le firstHigh accepted mass hNonneg hBudget hTrapZero
  change _ ≤ (2 / 3 : ℝ) ^ (3^v) * ∑ q : NativePacketPauliHistory m step rounds,
    refMass (Ω rounds) (nativePreparedPacketHistoryOperator m step select next initial physical W K rounds q) at h
  rwa [nativePreparedPacketHistory_reference m step select next initial physical W K Ω hReference rounds] at h

end QSampVerif.NativeFixedTranscript

end


