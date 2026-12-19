-- Prove2me | Definitions.hex_4d.hex_9c.Def_CVQC_QuantumCircuits_5d1316e4bb
-- name    : CVQC_QuantumCircuits_5d1316e4bb
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T17:00:20.988357+00:00
-- url     : https://prove2.me/theorems/4d9cf7b5-74c9-5013-8dd9-0c9b8e15ff83
-- title:
--   Packet Semantics
-- statement:
--   - **Packet Semantics.** The single-packet Fourier basis change used by every X read and Bell read.
--   - **Bell Physical.** Pair register slots occur in the literal first-packet, second-packet order of the Bell command.
--   - **Placed Honest Hadamard.** The complete ambient amplitudes of a loaded honest H. The spectator chart identifies the fresh recipient, the retained working packets, and any other original prover wires.
--   - **Placed Honest Controlled.** The selected member's actual resource and arbitrary coherent data in its measured Bell chart, with every endpoint and spectator explicit.
--
--   The corresponding formal source files are [Lem_QSampVerif_NativePacketSemantics](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativePacketSemantics.lean), [Lem_QSampVerif_NativeBellPhysical](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeBellPhysical.lean), [Lem_QSampVerif_NativePlacedHonestHadamard](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativePlacedHonestHadamard.lean), [Lem_QSampVerif_NativePlacedHonestControlled](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativePlacedHonestControlled.lean), [Lem_QSampVerif_NativeHonestHadamardPlacement](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeHonestHadamardPlacement.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativePacketSemantics.lean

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

import Definitions.hex_04.hex_91.Def_CVQC_CCZ_4356b4ed06
import Definitions.hex_fb.hex_b1.Def_CVQC_QuantumCircuits_4cdd1a595e
import Definitions.hex_53.hex_e8.Def_CVQC_CCZ_f40e83122b
import Definitions.hex_2a.hex_73.Def_CVQC_QuantumCircuits_adf97e4abc
import Definitions.hex_52.hex_79.Def_CVQC_CCZ_ad479dd2fc
import Definitions.hex_35.hex_43.Def_CVQC_CCZ_825584ca9f
import Definitions.hex_31.hex_f6.Def_CVQC_CCZ_dbbb91a4df
import Definitions.hex_4b.hex_6b.Def_CVQC_QuantumCircuits_6f0b53bf15
import Definitions.hex_4c.hex_e9.Def_CVQC_QuantumCircuits_86b4a3e2d9


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativePacketSemantics


set_option autoImplicit false
set_option maxRecDepth 4200
set_option maxHeartbeats 1600000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode PauliBinary CCZInjection
open scoped Classical Matrix

private def cvqcPrivate1_packetWireEmbed {roles width ambient : ℕ} (place : Fin roles × Fin width ↪ Fin ambient)
    (row : Fin roles) : Fin width ↪ Fin ambient :=
  ⟨fun j => place (row,j),fun _ _ h => congrArg Prod.snd (place.injective h)⟩

private def cvqcPrivate1_packetReportEquiv (v : ℕ) : Qubits (3*7^v) ≃ Report v :=
  (bitsEquiv (3*7^v)).symm.trans (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl (ZMod 2)))

private theorem cvqcPrivate1_packetReportEquiv_at {v : ℕ} (b : Qubits (3*7^v)) (p : Positions v) :
    cvqcPrivate1_packetReportEquiv v b p = packetBit (b (finProdFinEquiv p)) := rfl

private theorem cvqcPrivate1_packetReplace {v roles ambient : ℕ} (place : Fin roles × Fin (3*7^v) ↪ Fin ambient)
    (row : Fin roles) (x : Qubits ambient) (b : Qubits (3*7^v)) :
    let a := ambientPacketBasis place x
    ambientPacketBasis place (Steane.replaceBits (cvqcPrivate1_packetWireEmbed place row) x b) =
      (Function.update a.1 row (cvqcPrivate1_packetReportEquiv v b),a.2) := by
  intro a
  apply Prod.ext
  · funext r p
    change (ambientPacketBasis place (Steane.replaceBits (cvqcPrivate1_packetWireEmbed place row) x b)).1 r p =
      Function.update a.1 row (cvqcPrivate1_packetReportEquiv v b) r p
    rw [ambientPacketBasis_used]
    by_cases hr : r = row
    · subst r
      rw [Function.update_self,cvqcPrivate1_packetReportEquiv_at]
      change packetBit (Steane.replaceBits (cvqcPrivate1_packetWireEmbed place row) x b
        (cvqcPrivate1_packetWireEmbed place row (finProdFinEquiv p))) = _
      rw [Steane.replaceBits_inside]
    · rw [Function.update_of_ne hr,ambientPacketBasis_used,Steane.replaceBits_outside]
      rintro ⟨j,h⟩
      exact hr (congrArg Prod.fst (place.injective h)).symm
  · funext r
    rw [ambientPacketBasis_unused,ambientPacketBasis_unused,Steane.replaceBits_outside]
    rintro ⟨j,h⟩
    exact r.2 ⟨(row,j),h⟩

private theorem cvqcPrivate1_packetKernel {v roles ambient : ℕ} (place : Fin roles × Fin (3*7^v) ↪ Fin ambient)
    (row : Fin roles) (x : Qubits ambient) (b : Qubits (3*7^v)) :
    (∏ j, hMat (x (cvqcPrivate1_packetWireEmbed place row j)) (b j)) =
      plusTrapScale (Positions v) * PauliBinary.sign ((ambientPacketBasis place x).1 row ⬝ᵥ cvqcPrivate1_packetReportEquiv v b) := by
  let g (p : Positions v) := (ambientPacketBasis place x).1 row p * cvqcPrivate1_packetReportEquiv v b p
  have hSign (s : Finset (Positions v)) : PauliBinary.sign (∑ p ∈ s, g p) = ∏ p ∈ s, PauliBinary.sign (g p) := by
    induction s using Finset.induction_on with
    | empty => simp [PauliBinary.sign]
    | insert p s hp ih => rw [Finset.sum_insert hp,Finset.prod_insert hp,PauliBinary.sign_add,ih]
  have hScale : plusTrapScale (Positions v) = ∏ _ : Positions v, (Real.sqrt 2 : ℂ)⁻¹ := by
    simp [plusTrapScale]
  unfold dotProduct
  change _ = plusTrapScale (Positions v) * PauliBinary.sign (∑ p, g p)
  rw [hSign,hScale,← Finset.prod_mul_distrib]
  refine (Equiv.prod_comp (finProdFinEquiv : Positions v ≃ Fin (3*7^v))
    (fun j => hMat (x (cvqcPrivate1_packetWireEmbed place row j)) (b j))).symm.trans ?_
  apply Finset.prod_congr rfl
  intro p _
  unfold g
  rw [ambientPacketBasis_used,cvqcPrivate1_packetReportEquiv_at]
  change hMat (x (place (row,finProdFinEquiv p))) (b (finProdFinEquiv p)) = _
  generalize x (place (row,finProdFinEquiv p)) = a
  generalize b (finProdFinEquiv p) = c
  change hMat a c = (Real.sqrt 2 : ℂ)⁻¹ * PauliBinary.sign (packetBit a * packetBit c)
  cases a <;> cases c <;> simp [hMat,packetBit,PauliBinary.sign]

/-- The single-packet Fourier basis change used by every X read and Bell read. -/
noncomputable def physicalPacketFourierAt {Ref : Type*} {v roles : ℕ} (row : Fin roles)
    (φ : RegisterBasis v roles → Ref → ℂ) (a : RegisterBasis v roles) (r : Ref) : ℂ :=
  TrapCode.fourier (fun b t => φ (Function.update a row b) t) (a row) r

theorem alignedHadamardPacketEval_run {v roles ambient : ℕ} (place : Fin roles × Fin (3*7^v) ↪ Fin ambient)
    (row : Fin roles) (φ : RegisterBasis v roles → AmbientPacketReference place → ℂ) :
    runLayered (packetCliffordEval [PacketGate.hadamard row] [] place).circ (ambientPacketState place φ) =
      ambientPacketState place (physicalPacketFourierAt row φ) := by
  funext x
  change Qubits ambient at x
  have hWord : (packetCliffordEval [PacketGate.hadamard row] [] place).circ =
      List.ofFn (fun j : Fin (3*7^v) => [Instr.h (cvqcPrivate1_packetWireEmbed place row j)]) := by
    rw [packetCliffordEval_circuit,List.flatMap_singleton]
    rfl
  rw [hWord]
  change runLayered (List.ofFn (fun j => [Instr.h (cvqcPrivate1_packetWireEmbed place row j)]))
    (ambientPacketState place φ) x = _
  rw [runPlacedHadamards]
  simp only [cvqcPrivate1_packetKernel,ambientPacketState,cvqcPrivate1_packetReplace]
  unfold physicalPacketFourierAt TrapCode.fourier
  rw [Finset.mul_sum]
  simpa only [mul_assoc] using Equiv.sum_comp (cvqcPrivate1_packetReportEquiv v) (fun b =>
    plusTrapScale (Positions v) *
      (PauliBinary.sign ((ambientPacketBasis place x).1 row ⬝ᵥ b) *
        φ (Function.update (ambientPacketBasis place x).1 row b) (ambientPacketBasis place x).2))

/-- The two packet gates used by the placed Section 10 Clifford words. -/
inductive CipherPacketGate (roles : ℕ) where
  | cnot (rows : Fin 2 ↪ Fin roles)
  | hadamard (row : Fin roles)

def CipherPacketGate.placed {roles : ℕ} : CipherPacketGate roles → PacketGate roles
  | .cnot rows => PacketGate.cnot rows
  | .hadamard row => PacketGate.hadamard row

noncomputable def applyPacketGate {Ref : Type*} {v roles : ℕ} (g : CipherPacketGate roles)
    (φ : RegisterBasis v roles → Ref → ℂ) : RegisterBasis v roles → Ref → ℂ :=
  match g with
  | .cnot g => physicalCNOTAt g φ
  | .hadamard i => physicalPacketFourierAt i φ

noncomputable def runPacketCipher {Ref : Type*} {v roles : ℕ} (gs : List (CipherPacketGate roles))
    (φ : RegisterBasis v roles → Ref → ℂ) : RegisterBasis v roles → Ref → ℂ :=
  gs.foldl (fun ψ g => applyPacketGate g ψ) φ

theorem packetCliffordEval_run {v roles ambient : ℕ} (place : Fin roles × Fin (3*7^v) ↪ Fin ambient)
    (gs : List (CipherPacketGate roles)) (reads : List (Fin roles))
    (φ : RegisterBasis v roles → AmbientPacketReference place → ℂ) :
    runLayered (packetCliffordEval (gs.map CipherPacketGate.placed) reads place).circ (ambientPacketState place φ) =
      ambientPacketState place (runPacketCipher gs φ) := by
  induction gs generalizing φ with
  | nil => rfl
  | cons g gs ih =>
    let a : Layered ambient := (packetCliffordEval [g.placed] [] place).circ
    let b : Layered ambient := (packetCliffordEval (gs.map CipherPacketGate.placed) reads place).circ
    have hAppend : (packetCliffordEval ((g::gs).map CipherPacketGate.placed) reads place).circ = a ++ b := by
      simp only [a,b,packetCliffordEval_circuit,List.map_cons,List.flatMap_cons,List.flatMap_nil,List.append_nil]
      rfl
    have hRun : runLayered (a ++ b) (ambientPacketState place φ) =
        runLayered b (runLayered a (ambientPacketState place φ)) := List.foldl_append ..
    have hA : runLayered a (ambientPacketState place φ) = ambientPacketState place (applyPacketGate g φ) := by
      cases g with
      | cnot h => exact alignedCnotPacketEval_run place h φ
      | hadamard r => exact alignedHadamardPacketEval_run place r φ
    rw [hAppend]
    change runLayered (a ++ b) (ambientPacketState place φ) = _
    rw [hRun,hA]
    exact ih (applyPacketGate g φ)

/-- The literal read list taken from the public command preserves the
selected packet order and every physical coordinate in a packet. -/
theorem packetCliffordEval_rawPacket {v roles ambient : ℕ}
    (place : Fin roles × Fin (3*7^v) ↪ Fin ambient) (gs : List (PacketGate roles))
    (reads : List (Fin roles)) (x : Qubits ambient) (i : Fin reads.length) :
    nativeRawPacket (HonestSourceEval.evalReport (packetCliffordEval gs reads place)
      (reads.length*(3*7^v)) x) i = (ambientPacketBasis place x).1 (reads.get i) := by
  let n := 3*7^v
  let index : Fin reads.length × Fin n ≃ Fin (reads.length*n) := finProdFinEquiv
  let out (j : Fin (reads.length*n)) : Fin ambient := place (reads.get (index.symm j).1,(index.symm j).2)
  have hOut : (packetCliffordEval gs reads place).outW = List.ofFn out := by
    change (reads.flatMap fun r => List.ofFn fun p : Fin n => place (r,p)) = _
    unfold out
    rw [List.ofFn_mul,List.flatMap_def]
    apply congrArg List.flatten
    conv_lhs => rw [← List.ofFn_get reads,List.map_ofFn]
    apply congrArg List.ofFn
    funext i
    apply congrArg List.ofFn
    funext j
    have hVal : (index (i,j)).val = i.val*n+j.val := by
      change j.val+n*i.val = i.val*n+j.val
      ac_rfl
    have hBound : i.val*n+j.val < reads.length*n := hVal ▸ (index (i,j)).isLt
    have hi : index (i,j) = ⟨i.val*n+j.val,hBound⟩ := by
      apply Fin.ext
      exact hVal
    change place (reads.get i,j) = place (reads.get (index.symm ⟨i.val*n+j.val,hBound⟩).1,
      (index.symm ⟨i.val*n+j.val,hBound⟩).2)
    rw [← hi,Equiv.symm_apply_apply]
  have hCell (j : Fin (reads.length*n)) : HonestSourceEval.evalReport (packetCliffordEval gs reads place)
      (reads.length*n) x j = x (out j) := by
    change (((packetCliffordEval gs reads place).outW[j.val]?).map x).getD false = _
    rw [hOut]
    change ((List.ofFn out)[j.val]?.map x).getD false = x (out j)
    have hj : j.val < (List.ofFn out).length := by simpa only [List.length_ofFn] using j.isLt
    rw [List.getElem?_eq_getElem hj,List.getElem_ofFn]
    rfl
  funext p
  change ((HonestSourceEval.evalReport (packetCliffordEval gs reads place) (reads.length*n) x
    (index (i,finProdFinEquiv p))).toNat : ZMod 2) = _
  rw [hCell,ambientPacketBasis_used]
  simp only [out,Equiv.symm_apply_apply]
  exact (by decide : ∀ b : Bool, (b.toNat : ZMod 2) = packetBit b) _

theorem packetCliffordEval_rawPacket_of_length {v roles ambient reports : ℕ}
    (place : Fin roles × Fin (3*7^v) ↪ Fin ambient) (gs : List (PacketGate roles))
    (reads : List (Fin roles)) (h : reads.length = reports) (x : Qubits ambient) (i : Fin reports) :
    nativeRawPacket (HonestSourceEval.evalReport (packetCliffordEval gs reads place)
      (reports*(3*7^v)) x) i = (ambientPacketBasis place x).1 (reads.get (i.cast h.symm)) := by
  subst reports
  exact packetCliffordEval_rawPacket place gs reads x i

/-- A literal one-packet read is its physical X or Z branch on an arbitrary
joint state, keeping the entire unmeasured core as reference. -/
theorem nativePacketReadEval_amplitude {v ambient : ℕ} (basis : MeasurementBasis)
    (place : Fin 1 × Fin (3*7^v) ↪ Fin ambient)
    (φ : Report v → AmbientPacketReference place → ℂ) (x : Qubits ambient) :
    let a := ambientPacketBasis place x
    runLayered (nativePacketReadEval basis place).circ (ambientPacketState place (fun b => φ (b 0))) x =
      basis.amplitude φ (a.1 0) a.2 := by
  intro a
  cases basis with
  | z => rfl
  | x =>
    change runLayered (packetCliffordEval [PacketGate.hadamard 0] [0] place).circ
      (ambientPacketState place (fun b => φ (b 0))) x = _
    have h := alignedHadamardPacketEval_run place 0 (fun b => φ (b 0))
    change runLayered (packetCliffordEval [PacketGate.hadamard 0] [0] place).circ
      (ambientPacketState place (fun b => φ (b 0))) = _ at h
    rw [h]
    simp only [ambientPacketState,physicalPacketFourierAt,Function.update_self,MeasurementBasis.amplitude]
    rfl

end QSampVerif.TriorthogonalCCZ

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeBellPhysical


set_option autoImplicit false
set_option maxRecDepth 5500
set_option maxHeartbeats 2600000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode PauliBinary CCZInjection
open scoped Classical Matrix

/-- Pair register slots occur in the literal first-packet, second-packet
order of the Bell command. -/
def bellPacketBasis (v pairs : ℕ) : RegisterBasis v (pairs*2) ≃ (Fin pairs → BellRecord v) :=
  (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl (Report v))).trans
    ((Equiv.curry _ _ _).trans (Equiv.piCongrRight fun _ : Fin pairs => finTwoArrowEquiv (Report v)))

@[simp] theorem bellPacketBasis_left {v pairs : ℕ} (x : RegisterBasis v (pairs*2)) (i : Fin pairs) :
    (bellPacketBasis v pairs x i).1 = x (bellReadPacketRole i 0) := rfl

@[simp] theorem bellPacketBasis_right {v pairs : ℕ} (x : RegisterBasis v (pairs*2)) (i : Fin pairs) :
    (bellPacketBasis v pairs x i).2 = x (bellReadPacketRole i 1) := rfl

private theorem cvqcPrivate2_bellCnotChart {v pairs : ℕ} (i : Fin pairs) (x : RegisterBasis v (pairs*2)) :
    bellPacketBasis v pairs (Function.update x (bellReadPacketRole i 1)
      (x (bellReadPacketRole i 1) + x (bellReadPacketRole i 0))) =
      Function.update (bellPacketBasis v pairs x) i ((bellPacketBasis v pairs x i).1,
        (bellPacketBasis v pairs x i).2 + (bellPacketBasis v pairs x i).1) := by
  have hSlot {j k : Fin pairs} {b c : Fin 2} (h : bellReadPacketRole j b = bellReadPacketRole k c) :
      j = k ∧ b = c := Prod.ext_iff.mp (finProdFinEquiv.injective h)
  funext j
  by_cases h : j = i
  · subst j
    rw [Function.update_self]
    exact Prod.ext (Function.update_of_ne (fun he => (by decide : (0 : Fin 2) ≠ 1) (hSlot he).2) ..)
      (Function.update_self ..)
  · rw [Function.update_of_ne h]
    exact Prod.ext (Function.update_of_ne (fun he => h (hSlot he).1) ..)
      (Function.update_of_ne (fun he => h (hSlot he).1) ..)

private def cvqcPrivate2_cnotPairTable {v pairs : ℕ} (s : List (Fin pairs)) (x : Fin pairs → BellRecord v) : Fin pairs → BellRecord v :=
  fun i => if i ∈ s then ((x i).1,(x i).2 + (x i).1) else x i

private theorem cvqcPrivate2_cnotPairTable_cons {v pairs : ℕ} (i : Fin pairs) (ls : List (Fin pairs)) (h : i ∉ ls)
    (x : Fin pairs → BellRecord v) :
    Function.update (cvqcPrivate2_cnotPairTable ls x) i (((cvqcPrivate2_cnotPairTable ls x i).1),
      (cvqcPrivate2_cnotPairTable ls x i).2 + (cvqcPrivate2_cnotPairTable ls x i).1) = cvqcPrivate2_cnotPairTable (i::ls) x := by
  funext j
  by_cases hji : j = i
  · subst j
    simp [cvqcPrivate2_cnotPairTable,h]
  · simp [cvqcPrivate2_cnotPairTable,hji]

private theorem cvqcPrivate2_runBellCnotPairs {Ref : Type*} {v pairs : ℕ} (ls : List (Fin pairs))
    (h : ls.Nodup) (φ : (Fin pairs → BellRecord v) → Ref → ℂ) (x : RegisterBasis v (pairs*2)) (r : Ref) :
    runPacketCipher (ls.map (CipherPacketGate.cnot ∘ bellReadAddressPair))
      (fun a => φ (bellPacketBasis v pairs a)) x r = φ (cvqcPrivate2_cnotPairTable ls (bellPacketBasis v pairs x)) r := by
  induction ls generalizing φ with
  | nil => rfl
  | cons i ls ih =>
    rw [List.nodup_cons] at h
    let F (a : Fin pairs → BellRecord v) := φ (Function.update a i ((a i).1,(a i).2 + (a i).1))
    have hh : applyPacketGate (.cnot (bellReadAddressPair i)) (fun a => φ (bellPacketBasis v pairs a)) =
        fun a : RegisterBasis v (pairs*2) => F (bellPacketBasis v pairs a) := by
      funext a t
      change φ (bellPacketBasis v pairs (Function.update a (bellReadPacketRole i 1)
        (a (bellReadPacketRole i 1) + a (bellReadPacketRole i 0)))) t = _
      rw [cvqcPrivate2_bellCnotChart]
    change runPacketCipher (ls.map (CipherPacketGate.cnot ∘ bellReadAddressPair))
      (applyPacketGate (.cnot (bellReadAddressPair i)) (fun a => φ (bellPacketBasis v pairs a))) x r = _
    rw [hh, ih h.2 F]
    unfold F
    rw [cvqcPrivate2_cnotPairTable_cons i ls h.1]

/-- At the midpoint of a Bell command the full ciphertext pair table has
its CNOTs applied, including when all the pairs share an entangled input. -/
theorem runBellCnotWord {Ref : Type*} {v pairs : ℕ} (φ : (Fin pairs → BellRecord v) → Ref → ℂ)
    (x : RegisterBasis v (pairs*2)) (r : Ref) :
    runPacketCipher ((List.finRange pairs).map (CipherPacketGate.cnot ∘ bellReadAddressPair))
      (fun a => φ (bellPacketBasis v pairs a)) x r =
      φ (fun i => ((bellPacketBasis v pairs x i).1,
        (bellPacketBasis v pairs x i).2 + (bellPacketBasis v pairs x i).1)) r := by
  rw [cvqcPrivate2_runBellCnotPairs _ (List.nodup_finRange _) φ]
  congr 1
  funext i
  simp [cvqcPrivate2_cnotPairTable]

private noncomputable def cvqcPrivate2_bellFourierAt {Ref : Type*} {v pairs : ℕ} (i : Fin pairs)
    (φ : (Fin pairs → BellRecord v) → Ref → ℂ) (a : Fin pairs → BellRecord v) (r : Ref) : ℂ :=
  TrapCode.fourier (fun b t => φ (Function.update a i (b,(a i).2)) t) (a i).1 r

private theorem cvqcPrivate2_bellHChart {v pairs : ℕ} (i : Fin pairs) (x : RegisterBasis v (pairs*2)) (a : Report v) :
    bellPacketBasis v pairs (Function.update x (bellReadPacketRole i 0) a) =
      Function.update (bellPacketBasis v pairs x) i (a,(bellPacketBasis v pairs x i).2) := by
  have hSlot {j k : Fin pairs} {b c : Fin 2} (h : bellReadPacketRole j b = bellReadPacketRole k c) :
      j = k ∧ b = c := Prod.ext_iff.mp (finProdFinEquiv.injective h)
  funext j
  by_cases h : j = i
  · subst j
    rw [Function.update_self]
    exact Prod.ext (Function.update_self ..)
      (Function.update_of_ne (fun he => (by decide : (1 : Fin 2) ≠ 0) (hSlot he).2) ..)
  · rw [Function.update_of_ne h]
    exact Prod.ext (Function.update_of_ne (fun he => h (hSlot he).1) ..)
      (Function.update_of_ne (fun he => h (hSlot he).1) ..)

private theorem cvqcPrivate2_runBellH_congr {Ref : Type*} {v pairs : ℕ} (ls : List (Fin pairs))
    (φ : (Fin pairs → BellRecord v) → Ref → ℂ) (x : RegisterBasis v (pairs*2)) (r : Ref) :
    runPacketCipher (ls.map (fun i => CipherPacketGate.hadamard (bellReadPacketRole i 0)))
      (fun a => φ (bellPacketBasis v pairs a)) x r =
        ls.foldl (fun ψ i => cvqcPrivate2_bellFourierAt i ψ) φ (bellPacketBasis v pairs x) r := by
  induction ls generalizing φ with
  | nil => rfl
  | cons i ls ih =>
    have hh : applyPacketGate (.hadamard (bellReadPacketRole i 0))
        (fun a => φ (bellPacketBasis v pairs a)) =
        fun a : RegisterBasis v (pairs*2) => cvqcPrivate2_bellFourierAt i φ (bellPacketBasis v pairs a) := by
      funext a t
      change TrapCode.fourier (fun b r => φ (bellPacketBasis v pairs (Function.update a (bellReadPacketRole i 0) b)) r)
        (a (bellReadPacketRole i 0)) t = cvqcPrivate2_bellFourierAt i φ (bellPacketBasis v pairs a) t
      have hIn : (fun b r => φ (bellPacketBasis v pairs (Function.update a (bellReadPacketRole i 0) b)) r) =
          fun b r => φ (Function.update (bellPacketBasis v pairs a) i (b,(bellPacketBasis v pairs a i).2)) r := by
        funext b r
        rw [cvqcPrivate2_bellHChart]
      rw [hIn]
      rfl
    change runPacketCipher (ls.map (fun i => CipherPacketGate.hadamard (bellReadPacketRole i 0)))
      (applyPacketGate (.hadamard (bellReadPacketRole i 0)) (fun a => φ (bellPacketBasis v pairs a))) x r = _
    rw [hh,ih (cvqcPrivate2_bellFourierAt i φ)]
    rfl

private theorem cvqcPrivate2_bellFourier_tail {Ref : Type*} {v pairs : ℕ} (ls : List (Fin pairs))
    (φ : (Fin (pairs+1) → BellRecord v) → Ref → ℂ) (head : BellRecord v)
    (tail : Fin pairs → BellRecord v) (r : Ref) :
    (ls.map Fin.succ).foldl (fun ψ i => cvqcPrivate2_bellFourierAt i ψ) φ (Fin.cons head tail) r =
      ls.foldl (fun ψ i => cvqcPrivate2_bellFourierAt i ψ) (fun a => φ (Fin.cons head a)) tail r := by
  induction ls generalizing φ with
  | nil => rfl
  | cons i ls ih =>
    simp only [List.map_cons,List.foldl_cons]
    rw [ih (cvqcPrivate2_bellFourierAt i.succ φ)]
    have h : (fun a : Fin pairs → BellRecord v => cvqcPrivate2_bellFourierAt i.succ φ (Fin.cons head a)) =
        cvqcPrivate2_bellFourierAt i (fun a => φ (Fin.cons head a)) := by
      funext a t
      unfold cvqcPrivate2_bellFourierAt
      simp only [Fin.cons_succ,Fin.cons_update]
    rw [h]

private theorem cvqcPrivate2_bellFourier_afterCnot {Ref : Type*} {v : ℕ} (pairs : ℕ)
    (φ : (Fin pairs → BellRecord v) → Ref → ℂ) (x : Fin pairs → BellRecord v) (r : Ref) :
    (List.finRange pairs).foldl (fun ψ i => cvqcPrivate2_bellFourierAt i ψ)
      (fun a => φ (fun j => ((a j).1,(a j).2+(a j).1))) x r = sequentialBellReads v pairs φ x r := by
  induction pairs with
  | zero =>
    change φ (fun j : Fin 0 => _) r = φ Fin.elim0 r
    congr 1
    funext i
    exact i.elim0
  | succ n ih =>
    let a := x 0
    let tail := Fin.tail x
    have hx : x = Fin.cons a tail := (Fin.cons_self_tail x).symm
    rw [List.finRange_succ,List.foldl_cons]
    conv_lhs => rw [hx]
    rw [cvqcPrivate2_bellFourier_tail]
    let P (s : Fin n → BellRecord v) := measureRawPair (fun y z t => φ (Fin.cons (y,z) s) t) a
    have hCut : (fun w : Fin n → BellRecord v => cvqcPrivate2_bellFourierAt 0
        (fun u => φ (fun j : Fin (n+1) => ((u j).1,(u j).2+(u j).1))) (Fin.cons a w)) =
          fun w => P (fun j => ((w j).1,(w j).2+(w j).1)) := by
      funext w t
      unfold cvqcPrivate2_bellFourierAt P measureRawPair
      simp only [Fin.cons_zero,Fin.update_cons_zero]
      let c (z : Report v) : Fin (n+1) → BellRecord v := Fin.cons (z,a.2) w
      have hCons (z : Report v) : (fun j : Fin (n+1) => ((c z j).1,(c z j).2+(c z j).1)) =
          Fin.cons (z,a.2+z) (fun j : Fin n => ((w j).1,(w j).2+(w j).1)) := by
        funext j
        refine Fin.cases ?_ (fun i => ?_) j <;> rfl
      unfold TrapCode.fourier
      simp only [c] at hCons
      simp only [hCons]
    rw [hCut]
    exact ih P tail

/-- Exact placed Bell amplitudes, including all physical outcomes and
arbitrary entanglement with the prover's remaining wires. -/
theorem nativeBellReadEval_measureRawPairs {v pairs ambient : ℕ}
    (place : Fin (pairs*2) × Fin (3*7^v) ↪ Fin ambient)
    (φ : (Fin pairs → BellRecord v) → AmbientPacketReference place → ℂ) (x : Qubits ambient) :
    let a := ambientPacketBasis place x
    runLayered (nativeBellReadEval place).circ (ambientPacketState place (fun b => φ (bellPacketBasis v pairs b))) x =
      measureRawPairs v pairs φ (bellPacketBasis v pairs a.1) a.2 := by
  intro a
  let C := (List.finRange pairs).map (CipherPacketGate.cnot ∘ bellReadAddressPair)
  let H := (List.finRange pairs).map (fun i => CipherPacketGate.hadamard (bellReadPacketRole i 0))
  have hPlaced : (C ++ H).map CipherPacketGate.placed = nativeBellReadGateWord pairs := by
    simp only [C,H,nativeBellReadGateWord,List.map_append,List.map_map]
    rfl
  have hRun := packetCliffordEval_run place (C ++ H) (List.finRange (pairs*2)) (fun b => φ (bellPacketBasis v pairs b))
  rw [hPlaced] at hRun
  change runLayered (packetCliffordEval (nativeBellReadGateWord pairs) (List.finRange (pairs*2)) place).circ
    (ambientPacketState place (fun b => φ (bellPacketBasis v pairs b))) x = _
  rw [hRun]
  unfold ambientPacketState
  have hSeq : runPacketCipher (C ++ H) (fun b => φ (bellPacketBasis v pairs b)) =
      runPacketCipher H (runPacketCipher C (fun b => φ (bellPacketBasis v pairs b))) := List.foldl_append ..
  have hC : runPacketCipher C (fun b => φ (bellPacketBasis v pairs b)) =
      fun x r => φ (fun i => ((bellPacketBasis v pairs x i).1,
        (bellPacketBasis v pairs x i).2+(bellPacketBasis v pairs x i).1)) r := by
    funext x r
    exact runBellCnotWord φ x r
  rw [hSeq,hC]
  let F (w : Fin pairs → BellRecord v) := φ (fun i => ((w i).1,(w i).2+(w i).1))
  change runPacketCipher H (fun b => F (bellPacketBasis v pairs b)) a.1 a.2 = _
  refine (cvqcPrivate2_runBellH_congr (List.finRange pairs) F a.1 a.2).trans ?_
  exact (cvqcPrivate2_bellFourier_afterCnot pairs φ (bellPacketBasis v pairs a.1) a.2).trans
    (sequentialBellReads_eq_measureRawPairs v pairs φ (bellPacketBasis v pairs a.1) a.2)

/-- The placed command has the clean Bell measurement matrix used by the
physical cut analysis, with all additional operations acting afterward. -/
theorem nativeBellReadEval_matrix {v pairs ambient : ℕ}
    (place : Fin (pairs*2) × Fin (3*7^v) ↪ Fin ambient)
    (φ : (Fin pairs → BellRecord v) → AmbientPacketReference place → ℂ) (x : Qubits ambient) :
    let a := ambientPacketBasis place x
    runLayered (nativeBellReadEval place).circ (ambientPacketState place (fun b => φ (bellPacketBasis v pairs b))) x =
      (bellReadMatrix v pairs (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩) *ᵥ (φ · a.2)) (bellPacketBasis v pairs a.1) := by
  intro a
  exact (nativeBellReadEval_measureRawPairs place φ x).trans
    (bellReadMatrix_clean v pairs φ (bellPacketBasis v pairs a.1) a.2).symm

/-- The decoder's original Bell words are exactly the paired reports of that
same placed command. -/
theorem nativeBellReadEval_rawPairs {v pairs ambient : ℕ}
    (place : Fin (pairs*2) × Fin (3*7^v) ↪ Fin ambient) (x : Qubits ambient) :
    nativeBellRawPair (HonestSourceEval.evalReport (nativeBellReadEval place) ((pairs*2)*(3*7^v)) x) =
      bellPacketBasis v pairs (ambientPacketBasis place x).1 := by
  have h (j : Fin (pairs*2)) :
      nativeRawPacket (HonestSourceEval.evalReport (nativeBellReadEval place) ((pairs*2)*(3*7^v)) x) j =
        (ambientPacketBasis place x).1 j := by
    have hn : (List.finRange (pairs*2)).length = pairs*2 := List.length_finRange
    have hRaw := packetCliffordEval_rawPacket_of_length place (nativeBellReadGateWord pairs)
      (List.finRange (pairs*2)) hn x j
    have hGet : (List.finRange (pairs*2)).get (j.cast hn.symm) = j := by
      apply Fin.ext
      simp only [List.get_eq_getElem,List.getElem_finRange,Fin.val_cast]
    rw [hGet] at hRaw
    exact hRaw
  funext i
  exact Prod.ext (h (bellReadPacketRole i 0)) (h (bellReadPacketRole i 1))

/-- Compare the physical Bell command directly with the loaded authorized
cut matrix, after routing packet and survivor coordinates through `P`. -/
theorem nativeBellReadEval_loadedPrepare {A C : Type*} [Fintype A] [DecidableEq A] [Fintype C]
    {v pairs ambient : ℕ} (place : Fin (pairs*2) × Fin (3*7^v) ↪ Fin ambient)
    (P : Matrix ((Fin pairs → BellRecord v) × A) C ℂ) (ψ : C → ℂ)
    (spectator : AmbientPacketReference place → A) (x : Qubits ambient) :
    let a := ambientPacketBasis place x
    let φ (w : Fin pairs → BellRecord v) (r : AmbientPacketReference place) := (P *ᵥ ψ) (w,spectator r)
    runLayered (nativeBellReadEval place).circ (ambientPacketState place (fun b => φ (bellPacketBasis v pairs b))) x =
      (preparePhysicalBellRead v pairs (Equiv.refl _) P *ᵥ ψ)
        (packBellWords v pairs (bellPacketBasis v pairs a.1),spectator a.2) := by
  intro a φ
  rw [nativeBellReadEval_measureRawPairs,preparePhysicalBellRead_apply_physicalReport,
    sequentialBellReads_eq_measureRawPairs]
  rfl

end QSampVerif.TriorthogonalCCZ

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativePlacedHonestHadamard


set_option autoImplicit false
set_option maxRecDepth 5200
set_option maxHeartbeats 1800000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection

private theorem cvqcPrivate3_measureRawPairs_one {Ref : Type*} {v : ℕ}
    (φ : (Fin 1 → BellRecord v) → Ref → ℂ) (raw : Fin 1 → BellRecord v) (r : Ref) :
    measureRawPairs v 1 φ raw r = measureRawPair (fun x z => φ (fun _ => (x,z))) (raw 0) r := by
  rw [← sequentialBellReads_eq_measureRawPairs]
  change measureRawPair (fun x z => φ (Fin.cons (x,z) Fin.elim0)) (raw 0) r = _
  have h (x z : Report v) : (Fin.cons (α := fun _ : Fin 1 => BellRecord v) (x,z) Fin.elim0) = fun _ => (x,z) := by
    funext i
    have hi : i = (0 : Fin 1) := Fin.ext (Nat.lt_one_iff.mp i.isLt)
    rw [hi]
    rfl
  simp only [h]

private theorem cvqcPrivate3_splitAt_update_selected {A : Type*} {n : ℕ} (i : Fin n) (a b : A) (o : Off i → A) :
    Function.update ((splitAt i A).symm (a,o)) i b = (splitAt i A).symm (b,o) := by
  apply (splitAt i A).injective
  rw [Equiv.apply_symm_apply]
  apply Prod.ext
  · change Function.update ((splitAt i A).symm (a,o)) i b i = b
    exact Function.update_self ..
  · funext j
    change Function.update ((splitAt i A).symm (a,o)) i b j.1 = o j
    rw [Function.update_of_ne j.2,splitAt_symm_off]

/-- The complete ambient amplitudes of a loaded honest H. The spectator
chart identifies the fresh recipient, the retained working packets, and
any other original prover wires. -/
noncomputable def ambientHonestHadamardState {Ref : Type*} {v n ambient : ℕ}
    (place : Fin 2 × Fin (3*7^v) ↪ Fin ambient) (i : Fin n)
    (spectator : AmbientPacketReference place → Report v × (Off i → Report v) × Ref)
    (π : Equiv.Perm (Positions v)) (first second : Pad (Positions v)) (φ : RegisterBasis v n → Ref → ℂ) : QState ambient :=
  ambientPacketState place fun b r =>
    let s := spectator r
    φ ((splitAt i (Report v)).symm (b 0,s.2.1)) s.2.2 * encryptedHadamardResource v π first second (b 1) s.1

/-- At the actual Bell command's fixed raw word, the loaded resource gives
exactly the honest H transition in the chronological decoder schedule. -/
theorem nativeBellReadEval_honestHadamardAt {Ref : Type*} {v n ambient : ℕ}
    (place : Fin 2 × Fin (3*7^v) ↪ Fin ambient) (i : Fin n)
    (spectator : AmbientPacketReference place → Report v × (Off i → Report v) × Ref)
    (π : Equiv.Perm (Positions v)) (first second : Pad (Positions v)) (φ : RegisterBasis v n → Ref → ℂ)
    (x : Qubits ambient) :
    let b := ambientPacketBasis place x
    let s := spectator b.2
    let raw := (b.1 0,b.1 1)
    runLayered (nativeBellReadEval (pairs := 1) place).circ
      (ambientHonestHadamardState place i spectator π first second φ) x =
      physicalHadamardAt v n π i first second raw φ ((splitAt i (Report v)).symm (s.1,s.2.1)) s.2.2 := by
  intro b s raw
  let F (w : Fin 1 → BellRecord v) (r : AmbientPacketReference place) :=
    let t := spectator r
    φ ((splitAt i (Report v)).symm ((w 0).1,t.2.1)) t.2.2 * encryptedHadamardResource v π first second (w 0).2 t.1
  have hf := nativeBellReadEval_measureRawPairs (pairs := 1) place F x
  change runLayered (nativeBellReadEval (pairs := 1) place).circ
    (ambientHonestHadamardState place i spectator π first second φ) x =
    measureRawPairs v 1 F (bellPacketBasis v 1 b.1) b.2 at hf
  rw [hf,cvqcPrivate3_measureRawPairs_one]
  change measureRawPair (fun u z _ => φ ((splitAt i (Report v)).symm (u,s.2.1)) s.2.2 *
    encryptedHadamardResource v π first second z s.1) raw b.2 = _
  unfold measureRawPair physicalHadamardAt
  rw [splitAt_symm_same]
  simp only [cvqcPrivate3_splitAt_update_selected]
  rfl

/-- In the actual placed Bell command a rejected authenticated H report
has zero amplitude. An accepted one changes just the selected frame and
implements the honest logical Hadamard while keeping all spectators. -/
theorem nativeBellReadEval_honestHadamardFactor {Ref : Type*} {v n ambient : ℕ}
    (place : Fin 2 × Fin (3*7^v) ↪ Fin ambient) (i : Fin n)
    (spectator : AmbientPacketReference place → Report v × (Off i → Report v) × Ref)
    (π : Equiv.Perm (Positions v)) (first second : Pad (Positions v)) (k : RegisterKeys v n)
    (ψ : Qubits n → Ref → ℂ) (x : Qubits ambient) :
    let a := ambientPacketBasis place x
    let s := spectator a.2
    let raw := (a.1 0,a.1 1)
    runLayered (nativeBellReadEval (pairs := 1) place).circ
      (ambientHonestHadamardState place i spectator π first second (encodeRegister v n π k ψ)) x =
      match decodeBell v π (k i) first raw with
      | none => 0
      | some b => authenticatedHadamardCoeff v π (k i) first second raw b *
          encodeRegister v n π (Function.update k i (absorbLogicalFrame π second b.1 b.2))
            (logicalHadamardAt i ψ) ((splitAt i (Report v)).symm (s.1,s.2.1)) s.2.2 := by
  intro a s raw
  exact (nativeBellReadEval_honestHadamardAt place i spectator π first second (encodeRegister v n π k ψ) x).trans
    (physicalHadamardAt_factor v n π k i first second raw ψ ((splitAt i (Report v)).symm (s.1,s.2.1)) s.2.2)

end QSampVerif.TriorthogonalCCZ

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativePlacedHonestControlled


set_option autoImplicit false
set_option maxRecDepth 5300
set_option maxHeartbeats 2100000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode GardenHose CCZInjection

abbrev NativeControlledUnselected {n : ℕ} (site : Fin 2 ↪ Fin n) := {j : Fin n // j ∉ Set.range site}

abbrev NativeControlledReference (v : ℕ) {n : ℕ} (site : Fin 2 ↪ Fin n) (Ref : Type*) :=
  (Fin 4 → Report v) × ((NativeControlledUnselected site → Report v) × Ref)

private theorem cvqcPrivate4_joinCipherTracks_columns {A : Type*} (tr : Fin 4 ≃ Bool × Fin 2) (x : Fin 4 → A) :
    joinCipherTracks tr (fun i => x (tr.symm (false,i))) (fun i => x (tr.symm (true,i))) = x := by
  funext i
  rcases hi : tr i with ⟨b,j⟩
  have h : tr.symm (b,j) = i := (congrArg tr.symm hi.symm).trans (tr.symm_apply_apply i)
  cases b <;> simpa [joinCipherTracks,hi] using congrArg x h

/-- The selected member's actual resource and arbitrary coherent data in
its measured Bell chart, with every endpoint and spectator explicit. -/
noncomputable def ambientHonestControlledState {Ref : Type*} {v n ambient : ℕ}
    (place : Fin (8*2) × Fin (3*7^v) ↪ Fin ambient) (site : Fin 2 ↪ Fin n)
    (chart : AmbientPacketReference place → NativeControlledReference v site Ref)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (left right : Fin 8 → Pad (Positions v))
    (out : Fin 4 → Pad (Positions v)) (c : Bool) (φ : RegisterBasis v n → Ref → ℂ) : QState ambient :=
  ambientPacketState place fun a r =>
    let w := bellPacketBasis v 8 a
    let packet := packetData (fun i => (w i).1) (fun i => (w i).2)
    let z := chart r
    φ ((selectedRegister site (Report v)).symm (packet ∘ controlledInputSites split tracks,z.2.1)) z.2.2 *
      controlledResourceCipher split tracks π left right out c (fun i => packet i.1) z.1

/-- The new working basis selects the two actual upper output packets and
retains every other earlier working packet. -/
noncomputable def nativeControlledWorkingBasis {Ref : Type*} {v n : ℕ} (site : Fin 2 ↪ Fin n)
    (tracks : Fin 4 ≃ Bool × Fin 2) (z : NativeControlledReference v site Ref) : RegisterBasis v n :=
  (selectedRegister site (Report v)).symm (fun j => z.1 (tracks.symm (false,j)),z.2.1)

/-- The eight original placed Bell reads act by the native controlled-gadget
measurement, with the lower outputs retained as actual reference labels. -/
theorem nativeBellReadEval_honestControlledAt {Ref : Type*} {v n ambient : ℕ}
    (place : Fin (8*2) × Fin (3*7^v) ↪ Fin ambient) (site : Fin 2 ↪ Fin n)
    (chart : AmbientPacketReference place → NativeControlledReference v site Ref)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (left right : Fin 8 → Pad (Positions v))
    (out : Fin 4 → Pad (Positions v)) (c : Bool) (φ : RegisterBasis v n → Ref → ℂ) (x : Qubits ambient) :
    let b := ambientPacketBasis place x
    let z := chart b.2
    let raw := bellPacketBasis v 8 b.1
    runLayered (nativeBellReadEval (pairs := 8) place).circ
      (ambientHonestControlledState place site chart split tracks π left right out c φ) x =
      physicalControlledCNOTAt site split tracks π left right out c φ raw (fun j => z.1 (tracks.symm (true,j)))
        (nativeControlledWorkingBasis site tracks z) z.2.2 := by
  intro b z raw
  let F (w : Fin 8 → BellRecord v) (r : AmbientPacketReference place) :=
    let packet := packetData (fun i => (w i).1) (fun i => (w i).2)
    let t := chart r
    φ ((selectedRegister site (Report v)).symm (packet ∘ controlledInputSites split tracks,t.2.1)) t.2.2 *
      controlledResourceCipher split tracks π left right out c (fun i => packet i.1) t.1
  refine (nativeBellReadEval_measureRawPairs place F x).trans ?_
  unfold physicalControlledCNOTAt
  have hUp : nativeControlledWorkingBasis site tracks z ∘ site = fun j => z.1 (tracks.symm (false,j)) := by
    funext j
    exact selectedRegister_symm_used site _ _ j
  have hOff : (fun j : NativeControlledUnselected site => nativeControlledWorkingBasis site tracks z j.1) = z.2.1 :=
    funext fun j => selectedRegister_symm_unused site _ _ j
  rw [hUp,hOff,cvqcPrivate4_joinCipherTracks_columns]
  rfl

/-- The actual placed controlled Bell operation accepts and implements the
chosen logical CNOT with the exact original branch scalar, or has zero
amplitude when the strict original report is rejected. -/
theorem nativeBellReadEval_honestControlledFactor {Ref : Type*} {v n ambient : ℕ}
    (place : Fin (8*2) × Fin (3*7^v) ↪ Fin ambient) (site : Fin 2 ↪ Fin n)
    (chart : AmbientPacketReference place → NativeControlledReference v site Ref)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (left right : Fin 8 → Pad (Positions v))
    (out : Fin 4 → Pad (Positions v)) (c : Bool) (keys : RegisterKeys v n) (ψ : Qubits n → Ref → ℂ)
    (hKeys : packetData left right ∘ controlledInputSites split tracks = keys ∘ site) (x : Qubits ambient) :
    let b := ambientPacketBasis place x
    let z := chart b.2
    let raw := bellPacketBasis v 8 b.1
    let a := nativeControlledWorkingBasis site tracks z
    let down := fun j => z.1 (tracks.symm (true,j))
    runLayered (nativeBellReadEval (pairs := 8) place).circ
      (ambientHonestControlledState place site chart split tracks π left right out c (encodeRegister v n π keys ψ)) x =
      match decodeBellPairs v 8 π left right raw with
      | none => 0
      | some label => controlledCNOTRawScalar split tracks π left right out c raw label down *
          encodeRegister v n π (controlledRegisterKeys site split tracks π keys out c label)
            (if c then logicalCNOTAt site ψ else ψ) a z.2.2 := by
  intro b z raw a down
  refine (nativeBellReadEval_honestControlledAt place site chart split tracks π left right out c (encodeRegister v n π keys ψ) x).trans ?_
  cases h : decodeBellPairs v 8 π left right raw with
  | none => exact physicalControlledCNOTAt_reject site split tracks π keys left right out c hKeys ψ raw h a down z.2.2
  | some label => exact physicalControlledCNOTAt_factor site split tracks π keys left right out c hKeys ψ raw label h a down z.2.2

end QSampVerif.TriorthogonalCCZ

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeHonestHadamardPlacement


set_option autoImplicit false
set_option maxRecDepth 4900
set_option maxHeartbeats 2000000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection

/-- The currently live working packets and the independently allocated
physical endpoints of one magic Hadamard. -/
structure NativeHadamardPlacement (v n ambient : ℕ) where
  working : Fin n × Fin (3*7^v) ↪ Fin ambient
  resource : Fin 2 × Fin (3*7^v) ↪ Fin ambient
  site : Fin n
  disjoint : Disjoint (Set.range working) (Set.range resource)

namespace NativeHadamardPlacement

variable {v n ambient : ℕ} (H : NativeHadamardPlacement v n ambient)

/-- The two original Bell inputs, with the second fresh endpoint excluded. -/
def bell : Fin 2 × Fin (3*7^v) ↪ Fin ambient where
  toFun p := if p.1 = 0 then H.working (H.site,p.2) else H.resource (0,p.2)
  inj' := by
    rintro ⟨r,i⟩ ⟨s,j⟩ h
    change (if r = 0 then H.working (H.site,i) else H.resource (0,i)) =
      (if s = 0 then H.working (H.site,j) else H.resource (0,j)) at h
    by_cases hr : r = 0 <;> by_cases hs : s = 0 <;> simp only [hr,hs,if_true,if_false] at h
    · have he := H.working.injective h
      exact Prod.ext (hr.trans hs.symm) (congrArg (Prod.snd : Fin n × Fin (3*7^v) → Fin (3*7^v)) he)
    · exact ((Set.disjoint_left.mp H.disjoint) ⟨_,h⟩ ⟨_,rfl⟩).elim
    · exact ((Set.disjoint_left.mp H.disjoint) ⟨_,rfl⟩ ⟨_,h⟩).elim
    · have he : r = s := by
        fin_cases r <;> fin_cases s <;> first | rfl | exact (hr rfl).elim | exact (hs rfl).elim
      have hi := H.resource.injective h
      have hk : i = j := congrArg (Prod.snd : Fin 2 × Fin (3*7^v) → Fin (3*7^v)) hi
      exact Prod.ext he hk

@[simp] theorem bell_zero (j : Fin (3*7^v)) : H.bell (0,j) = H.working (H.site,j) := rfl
@[simp] theorem bell_one (j : Fin (3*7^v)) : H.bell (1,j) = H.resource (0,j) := rfl

private theorem cvqcPrivate5_recipient_outsideBell (j : Fin (3*7^v)) : H.resource (1,j) ∉ Set.range H.bell := by
  rintro ⟨⟨r,k⟩,h⟩
  fin_cases r
  · change H.working (H.site,k) = _ at h
    exact (Set.disjoint_left.mp H.disjoint) ⟨_,h⟩ ⟨_,rfl⟩
  · change H.resource (0,k) = _ at h
    exact (by decide : (0 : Fin 2) ≠ 1) (congrArg Prod.fst (H.resource.injective h))

private theorem cvqcPrivate5_workingOutsideBell (i : Off H.site) (j : Fin (3*7^v)) : H.working (i.1,j) ∉ Set.range H.bell := by
  rintro ⟨⟨r,k⟩,h⟩
  fin_cases r
  · change H.working (H.site,k) = _ at h
    exact i.2 (congrArg Prod.fst (H.working.injective h)).symm
  · change H.resource (0,k) = _ at h
    exact (Set.disjoint_left.mp H.disjoint) ⟨_,rfl⟩ ⟨_,h⟩

noncomputable def untouchedBase (r : AmbientPacketReference H.bell) : Qubits ambient :=
  (ambientPacketBasis H.bell).symm (0,r)

private noncomputable def cvqcPrivate5_spectator {Ref : Type*} (memory : Qubits ambient → Ref) (r : AmbientPacketReference H.bell) :
    Report v × (Off H.site → Report v) × Ref :=
  (fun p => packetBit (r ⟨H.resource (1,finProdFinEquiv p),H.cvqcPrivate5_recipient_outsideBell _⟩),
    fun i p => packetBit (r ⟨H.working (i.1,finProdFinEquiv p),H.cvqcPrivate5_workingOutsideBell i _⟩),
    memory (H.untouchedBase r))

/-- The new working basis reads the fresh recipient at the addressed slot. -/
noncomputable def outputReport (x : Qubits ambient) : RegisterBasis v n :=
  Function.update (ambientPacketBasis H.working x).1 H.site ((ambientPacketBasis H.resource x).1 1)

private theorem cvqcPrivate5_spectator_working {Ref : Type*} (memory : Qubits ambient → Ref) (x : Qubits ambient) :
    let r := (ambientPacketBasis H.bell x).2
    (H.cvqcPrivate5_spectator memory r).1 = (ambientPacketBasis H.resource x).1 1 ∧
      ∀ i : Off H.site, (H.cvqcPrivate5_spectator memory r).2.1 i = (ambientPacketBasis H.working x).1 i.1 := by
  intro r
  constructor
  · funext p
    rw [ambientPacketBasis_used]
    rfl
  · intro i
    funext p
    rw [ambientPacketBasis_used]
    rfl

private theorem cvqcPrivate5_splitAt_report {A : Type*} (i : Fin n) (a : Fin n → A) (z : A) :
    (splitAt i A).symm (z,fun j : Off i => a j.1) = Function.update a i z := by
  funext j
  by_cases h : j = i
  · subst j
    rw [splitAt_symm_same,Function.update_self]
  · rw [Function.update_of_ne h]
    exact splitAt_symm_off i z _ ⟨j,h⟩

/-- A literal placed magic-H measurement consumes the old working packet
and the first independent resource endpoint and selects the authenticated
H branch on the new working basis, with arbitrary entanglement elsewhere. -/
theorem run_honestPhysical {Ref : Type*} (memory : Qubits ambient → Ref) (π : Equiv.Perm (Positions v))
    (first second : Pad (Positions v)) (φ : RegisterBasis v n → Ref → ℂ)
    (hMemory : ∀ x, memory (H.untouchedBase (ambientPacketBasis H.bell x).2) = memory x) (x : Qubits ambient) :
    let b := ambientPacketBasis H.bell x
    let raw := (b.1 0,b.1 1)
    let ψ : QState ambient := fun y =>
      φ (ambientPacketBasis H.working y).1 (memory y) * encryptedHadamardResource v π first second
        ((ambientPacketBasis H.resource y).1 0) ((ambientPacketBasis H.resource y).1 1)
    runLayered (nativeBellReadEval (pairs := 1) H.bell).circ ψ x =
      physicalHadamardAt v n π H.site first second raw φ (H.outputReport x) (memory x) := by
  intro b raw ψ
  have hReport (y : Qubits ambient) (p : Positions v) :
      (ambientPacketBasis H.bell y).1 0 p = (ambientPacketBasis H.working y).1 H.site p ∧
        (ambientPacketBasis H.bell y).1 1 p = (ambientPacketBasis H.resource y).1 0 p := by
    simp only [ambientPacketBasis_used,bell_zero,bell_one,and_self]
  have hInput : ambientHonestHadamardState H.bell H.site (H.cvqcPrivate5_spectator memory) π first second φ = ψ := by
    funext y
    let w := ambientPacketBasis H.bell y
    let a := ambientPacketBasis H.working y
    let s := H.cvqcPrivate5_spectator memory w.2
    have hs := H.cvqcPrivate5_spectator_working memory y
    dsimp only at hs
    have hu : s.2.1 = fun j => a.1 j.1 := funext hs.2
    have hm : s.2.2 = memory y := hMemory y
    change φ ((splitAt H.site (Report v)).symm (w.1 0,s.2.1)) s.2.2 *
      encryptedHadamardResource v π first second (w.1 1) s.1 = _
    rw [hu,hm,show w.1 0 = a.1 H.site from funext fun p => (hReport y p).1,
      show w.1 1 = (ambientPacketBasis H.resource y).1 0 from funext fun p => (hReport y p).2]
    have hz : s.1 = (ambientPacketBasis H.resource y).1 1 := hs.1
    rw [hz,cvqcPrivate5_splitAt_report,Function.update_eq_self]
  have h := nativeBellReadEval_honestHadamardAt H.bell H.site (H.cvqcPrivate5_spectator memory) π first second φ x
  dsimp only at h
  let layers : Layered ambient := (nativeBellReadEval (pairs := 1) H.bell).circ
  change runLayered layers (ambientHonestHadamardState H.bell H.site (H.cvqcPrivate5_spectator memory) π first second φ) x = _ at h
  rw [hInput] at h
  let s := H.cvqcPrivate5_spectator memory b.2
  have hs := H.cvqcPrivate5_spectator_working memory x
  dsimp only at hs
  have hu : s.2.1 = fun j => (ambientPacketBasis H.working x).1 j.1 := funext hs.2
  have hm : s.2.2 = memory x := hMemory x
  have hz : s.1 = (ambientPacketBasis H.resource x).1 1 := hs.1
  change _ = physicalHadamardAt v n π H.site first second raw φ ((splitAt H.site (Report v)).symm (s.1,s.2.1)) s.2.2 at h
  rw [hu,hm,hz,cvqcPrivate5_splitAt_report] at h
  exact h

end NativeHadamardPlacement

end QSampVerif.TriorthogonalCCZ

end


