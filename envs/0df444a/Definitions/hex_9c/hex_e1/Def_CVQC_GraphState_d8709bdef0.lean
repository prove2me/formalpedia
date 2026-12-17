-- Prove2me | Definitions.hex_9c.hex_e1.Def_CVQC_GraphState_d8709bdef0
-- name    : CVQC_GraphState_d8709bdef0
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-17T01:31:57.909547+00:00
-- url     : https://prove2.me/theorems/9ce14514-bfc4-5ded-b2c7-7529f0de162b
-- title:
--   MBQC Natively Controlled Angle
-- statement:
--   - **MBQC Natively Controlled Angle.** Three classical phase bits control one physical T exponent using one clean scratch qubit. All command and scratch wires are preserved.
--   - **MBQC Edge Runtime.** At a horizontal edge the real copy supplies its computation angle, and the trap copy supplies the private status of the measured endpoint.
--   - **MBQC Honest Edge Round.** Honest horizontal round ports with their native presence/value encoding. The input bank and the phase scratch wire are allocated separately from the two data qubits.
--   - **MBQC Copy Replay.** Real angles and trap colors are private. Both choices use the same public brickwork edge schedule.
--
--   The corresponding formal source files are [Lem_QSampVerif_MBQCPadWord](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_MBQCPadWord.lean), [Lem_QSampVerif_MBQCNativelyControlledAngle](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_MBQCNativelyControlledAngle.lean), [Lem_QSampVerif_MBQCEdgeRuntime](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_MBQCEdgeRuntime.lean), [Lem_QSampVerif_MBQCHonestEdgeRound](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_MBQCHonestEdgeRound.lean), [Lem_QSampVerif_MBQCCopyReplay](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_MBQCCopyReplay.lean), [Lem_QSampVerif_MBQCHonestCopySchedule](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_MBQCHonestCopySchedule.lean), [Lem_QSampVerif_MBQCCopyInput](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_MBQCCopyInput.lean), [Lem_QSampVerif_MBQCLocalKeyReplay](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_MBQCLocalKeyReplay.lean), [Lem_QSampVerif_MBQCSplitBanks](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_MBQCSplitBanks.lean), [Lem_QSampVerif_MBQCLiveKeyRuntime](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_MBQCLiveKeyRuntime.lean), [Lem_QSampVerif_MBQCMateRuntime](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_MBQCMateRuntime.lean), [Lem_QSampVerif_MBQCHorizontalKeyRuntime](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_MBQCHorizontalKeyRuntime.lean), [Lem_QSampVerif_MBQCTerminalSchedule](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_MBQCTerminalSchedule.lean), [Lem_QSampVerif_MBQCHonestRoundTemplate](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_MBQCHonestRoundTemplate.lean), [Lem_QSampVerif_MBQCVerifierCommands](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_MBQCVerifierCommands.lean), [Lem_QSampVerif_MBQCCopyDispatch](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_MBQCCopyDispatch.lean), [Lem_QSampVerif_MBQCCopyRoundIndex](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_MBQCCopyRoundIndex.lean), [Lem_QSampVerif_MBQCNativeScheduleEncoding](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_MBQCNativeScheduleEncoding.lean), [Lem_QSampVerif_MBQCSweepDispatch](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_MBQCSweepDispatch.lean), [Lem_QSampVerif_MBQCTerminalDispatch](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_MBQCTerminalDispatch.lean), [Lem_QSampVerif_MBQCTerminalKeyBank](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_MBQCTerminalKeyBank.lean), [Lem_QSampVerif_MBQCTrapChecks](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_MBQCTrapChecks.lean), [Lem_QSampVerif_MBQCPrivateTape](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_MBQCPrivateTape.lean), [Lem_QSampVerif_MBQCTrapSweep](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_MBQCTrapSweep.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_MBQCPadWord.lean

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

import Definitions.hex_00.hex_e0.Def_CVQC_QuantumCircuits_aa96dd9678
import Definitions.hex_89.hex_b7.Def_CVQC_QuantumCircuits_0d0b3c14ad
import Definitions.hex_0d.hex_28.Def_CVQC_QuantumCircuits_9e0cbfc7d6
import Definitions.hex_9e.hex_3e.Def_CVQC_Authentication_38f8c303ce
import Definitions.hex_62.hex_17.Def_CVQC_QuantumCircuits_6d59aec5c0
import Definitions.hex_11.hex_da.Def_CVQC_Compiler_9a003403a2
import Definitions.hex_60.hex_31.Def_CVQC_QuantumCircuits_0d10a08110
import Definitions.hex_51.hex_cd.Def_CVQC_QuantumCircuits_6600a8c027
import Definitions.hex_50.hex_e9.Def_CVQC_StatePreparation_9c0aac89d2
import Definitions.hex_2d.hex_51.Def_CVQC_QuantumCircuits_58b8138759
import Definitions.hex_fb.hex_b0.Def_CVQC_QuantumCircuits_83948099e6
import Definitions.hex_f6.hex_74.Def_CVQC_QuantumCircuits_f53b2eb1b3
import Definitions.hex_d8.hex_a0.Def_CVQC_Protocol_8de5c8fc2b
import Definitions.hex_49.hex_0a.Def_CVQC_Compiler_26311c596a
import Definitions.hex_26.hex_4d.Def_CVQC_StatePreparation_20e234b2c0


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_MBQCPadWord


set_option autoImplicit false

namespace QSampVerif.MBQCPadWord

open QAlgorithms

abbrev Key := ZMod 2 × ZMod 8

def phaseBits (t : ZMod 8) : Qubits 3 := (bitsEquivFin 3).symm ((ZMod.finEquiv 8).symm t)

def readPhase (b : Qubits 3) : ZMod 8 := ZMod.finEquiv 8 (bitsEquivFin 3 b)

@[simp] theorem readPhase_bits (t : ZMod 8) : readPhase (phaseBits t) = t := by
  simp [readPhase,phaseBits]

def keyBits (k : Key) : Qubits 4 := Fin.cons (decide (k.1 = 1)) (phaseBits k.2)

def readKey (b : Qubits 4) : Key := ((b 0).toNat,readPhase (Fin.tail b))

@[simp] theorem readKey_bits (k : Key) : readKey (keyBits k) = k := by
  obtain ⟨x,t⟩ := k
  have hx : ∀ a : ZMod 2, ((decide (a = 1)).toNat : ZMod 2) = a := by decide
  change (((decide (x = 1)).toNat : ZMod 2), readPhase (Fin.tail (keyBits (x,t)))) = (x,t)
  rw [hx]
  simp [keyBits]

def word (k : Key) : List Bool := List.ofFn (keyBits k)

@[simp] theorem length_word (k : Key) : (word k).length = 4 := List.length_ofFn

end QSampVerif.MBQCPadWord

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_MBQCNativelyControlledAngle


set_option autoImplicit false

namespace QSampVerif.MBQCPadWord

open QAlgorithms QAlgorithms.Complexity NativeControlledGates
open scoped Matrix

/-- Three classical phase bits control one physical T exponent using one
clean scratch qubit. All command and scratch wires are preserved. -/
structure AngleLayout (n : ℕ) where
  command : Fin 3 ↪ Fin n
  target : Fin n
  scratch : Fin n
  commandTarget : ∀ i, command i ≠ target
  commandScratch : ∀ i, command i ≠ scratch
  targetScratch : target ≠ scratch

namespace AngleLayout

def turn {n : ℕ} (L : AngleLayout n) : List (Instr n) :=
  controlledZ (L.command 0) L.target (L.commandTarget 0) ++
    controlledPhase false (L.command 1) L.target L.scratch (L.commandTarget 1) (L.commandScratch 1) L.targetScratch ++
    controlledPhase true (L.command 2) L.target L.scratch (L.commandTarget 2) (L.commandScratch 2) L.targetScratch

theorem turn_length {n : ℕ} (L : AngleLayout n) : L.turn.length = 153 := by
  simp only [turn,List.length_append,controlledPhase_length,controlledZ]
  rfl

private theorem cvqcPrivate2_update_same_of {n : ℕ} (x : Qubits n) (q : Fin n) (b : Bool) (h : x q = b) :
    Function.update x q b = x := by rw [← h,Function.update_eq_self]

private theorem cvqcPrivate2_apply_controlledPhase_diag {n : ℕ} (isT : Bool) (c t a : Fin n) (hct : c ≠ t)
    (hca : c ≠ a) (hta : t ≠ a) (ψ : QState n) (x : Qubits n) (ha : x a = false) :
    runLayer (controlledPhase isT c t a hct hca hta) ψ x =
      (if x c && x t then if isT then eighthRoot else Complex.I else 1) * ψ x := by
  rw [run_controlledPhase isT c t a hct hca hta ψ x ha]
  cases isT <;> cases hc : x c <;> cases ht : x t <;>
    simp [ht,Instr.apply,apply1,sMat,tMat,eighthRoot,cvqcPrivate2_update_same_of _ _ _ ht]

private theorem cvqcPrivate2_gateT_apply_power {n : ℕ} (q : Fin n) (k : ℕ) (ψ : QState n) (x : Qubits n) :
    apply1 (gateT ^ k) q ψ x = (if x q then eighthRoot ^ k else 1) * ψ x := by
  cases hq : x q <;> simp [hq,apply1,gateT,Matrix.diagonal_pow,eighthRoot,cvqcPrivate2_update_same_of _ _ _ hq]

private theorem cvqcPrivate2_exponent_bits (b : Qubits 3) :
    (readPhase b).val = (b 0).toNat * 4 + (b 1).toNat * 2 + (b 2).toNat := by
  revert b
  decide

private theorem cvqcPrivate2_root_sign : eighthRoot ^ 4 = -1 := by
  rw [show (4 : ℕ) = 2*2 by decide,pow_mul,eighthRoot_sq]
  exact Complex.I_sq

private theorem cvqcPrivate2_root_terms (a b c : Bool) :
    (if a then (-1 : ℂ) else 1) * (if b then Complex.I else 1) * (if c then eighthRoot else 1) =
      eighthRoot ^ (a.toNat*4 + b.toNat*2 + c.toNat) := by
  rw [pow_add,pow_add]
  cases a <;> cases b <;> cases c <;> simp [cvqcPrivate2_root_sign,eighthRoot_sq]

/-- Exact semantics on each classical command fiber, for arbitrary quantum
data and arbitrary entangled spectators. -/
theorem run_turn {n : ℕ} (L : AngleLayout n) (ψ : QState n) (x : Qubits n)
    (hScratch : x L.scratch = false) :
    runLayer L.turn ψ x = apply1 (gateT ^ (readPhase fun j => x (L.command j)).val) L.target ψ x := by
  simp only [turn,List.foldl_append,runLayer] at ⊢
  change runLayer (controlledPhase true (L.command 2) L.target L.scratch (L.commandTarget 2)
    (L.commandScratch 2) L.targetScratch) (runLayer (controlledPhase false (L.command 1) L.target L.scratch
      (L.commandTarget 1) (L.commandScratch 1) L.targetScratch)
      (runLayer (controlledZ (L.command 0) L.target (L.commandTarget 0)) ψ)) x = _
  rw [cvqcPrivate2_apply_controlledPhase_diag _ _ _ _ _ _ _ _ _ hScratch,cvqcPrivate2_apply_controlledPhase_diag _ _ _ _ _ _ _ _ _ hScratch,
    run_controlledZ,cvqcPrivate2_gateT_apply_power,cvqcPrivate2_exponent_bits]
  cases x L.target
  · simp
  · simp only [Bool.and_true,if_true,Bool.false_eq_true,if_false]
    rw [← cvqcPrivate2_root_terms]
    have sign (b : Bool) (z : ℂ) : (if b then -z else z) = (if b then -1 else 1) * z := by
      cases b <;> simp
    rw [sign]
    ring

private theorem cvqcPrivate2_hMat_eq_hadamard : hMat = hadamard := by
  ext a b
  cases a <;> cases b <;> simp [hMat,hadamard,Complex.ofReal_inv]

private theorem cvqcPrivate2_apply1_comp {n : ℕ} (A B : Matrix Bool Bool ℂ) (i : Fin n) (ψ : QState n) :
    apply1 A i (apply1 B i ψ) = apply1 (A * B) i ψ := by
  funext x
  simp only [apply1,Function.update_self,Function.update_idem,Matrix.mul_apply,
    Finset.mul_sum,Finset.sum_mul,mul_assoc]
  exact Finset.sum_comm

/-- A horizontal edge applies the prescribed CZ, turns the left wire by
the received exponent, and applies H before reporting that wire. -/
def horizontal {n : ℕ} (L : AngleLayout n) (successor : Fin n) (h : L.target ≠ successor) : List (Instr n) :=
  controlledZ L.target successor h ++ L.turn ++ [.h L.target]

theorem run_horizontal {n : ℕ} (L : AngleLayout n) (successor : Fin n) (h : L.target ≠ successor)
    (ψ : QState n) (x : Qubits n) (hScratch : x L.scratch = false) :
    runLayer (L.horizontal successor h) ψ x =
      apply1 (hadamard * gateT ^ (readPhase fun j => x (L.command j)).val) L.target
        (runLayer (controlledZ L.target successor h) ψ) x := by
  let state := runLayer (controlledZ L.target successor h) ψ
  have hWord : runLayer (L.horizontal successor h) ψ = apply1 hMat L.target (runLayer L.turn state) := by
    unfold horizontal runLayer
    rw [List.foldl_append,List.foldl_append]
    rfl
  rw [hWord,cvqcPrivate2_hMat_eq_hadamard,← cvqcPrivate2_apply1_comp]
  unfold apply1
  apply Finset.sum_congr rfl
  intro b _
  let y := Function.update x L.target b
  have hY : y L.scratch = false := (Function.update_of_ne L.targetScratch.symm b x).trans hScratch
  have hCmd : (fun j => y (L.command j)) = fun j => x (L.command j) := by
    funext j
    exact Function.update_of_ne (L.commandTarget j) b x
  have hTurn := L.run_turn state y hY
  rw [hCmd] at hTurn
  exact congrArg (hadamard (x L.target) b * ·) hTurn

end AngleLayout

end QSampVerif.MBQCPadWord

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_MBQCEdgeRuntime


set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity MBQCPadWord

/-- At a horizontal edge the real copy supplies its computation angle, and
the trap copy supplies the private status of the measured endpoint. -/
inductive MBQCHorizontalMode where
  | real (angle : ZMod 8)
  | trap (leftIsTrap : Bool)
  deriving DecidableEq

namespace MBQCHorizontalMode

def angle : MBQCHorizontalMode → ZMod 8
  | .real t => t
  | .trap _ => 0

def bits : MBQCHorizontalMode → Qubits 4
  | .real t => Fin.cons false (phaseBits t)
  | .trap checked => Fin.cons true (fun _ => checked)

private def cvqcPrivate3_read (b : Qubits 4) : MBQCHorizontalMode :=
  if b 0 then .trap (b 1) else .real (readPhase (Fin.tail b))

@[simp] private theorem cvqcPrivate3_read_bits (mode : MBQCHorizontalMode) : cvqcPrivate3_read mode.bits = mode := by
  cases mode <;> simp [cvqcPrivate3_read,bits]

end MBQCHorizontalMode

/-- CZ updates both live keys. The vertical edge has no outcome. -/
def mbqcCZKeys (left right : Key) : Key × Key :=
  let k := updateCZ left.1 left.2 right.1 right.2
  ((k.1,k.2.1),(k.2.2.1,k.2.2.2))

/-- The exponent sent before measuring the left qubit. -/
def mbqcHorizontalInstruction (mode : MBQCHorizontalMode) (left right : Key) (mask : Bool) : ZMod 8 :=
  let left' := (mbqcCZKeys left right).1
  teleportInstruction mode.angle left'.1 left'.2 (mask.toNat : ZMod 2)

/-- Only the successor key and a private check result survive a horizontal edge. -/
def mbqcHorizontalResult (mode : MBQCHorizontalMode) (left right : Key) (mask report : Bool) :
    Key × Bool :=
  let right' := (mbqcCZKeys left right).2
  match mode with
  | .real _ => (teleportOutputKeyEquiv (decodedTeleportBit report (mask.toNat : ZMod 2)) right',true)
  | .trap checked => (right',!checked || report == mask)

theorem mbqcRealEdge_instruction (site : RealTeleportSite) (mask : Bool)
    (hm : site.mask = (mask.toNat : ZMod 2)) :
    mbqcHorizontalInstruction (.real site.angle) (site.leftBit,site.leftPhase)
        (site.rightBit,site.rightPhase) mask =
      let k := updateCZ site.leftBit site.leftPhase site.rightBit site.rightPhase
      teleportInstruction site.angle k.1 k.2.1 site.mask := by
  rw [hm]
  rfl

theorem mbqcRealEdge_key (site : RealTeleportSite) (mask : Bool)
    (hm : site.mask = (mask.toNat : ZMod 2)) :
    padXT (mbqcHorizontalResult (.real site.angle) (site.leftBit,site.leftPhase)
      (site.rightBit,site.rightPhase) mask site.report).1.1
      (mbqcHorizontalResult (.real site.angle) (site.leftBit,site.leftPhase)
        (site.rightBit,site.rightPhase) mask site.report).1.2 = site.outgoingPad := by
  simp only [mbqcHorizontalResult,mbqcCZKeys,RealTeleportSite.outgoingPad,hm]

/-- A rejecting trap report has zero honest amplitude. The same instruction
and successor key are also used on trap copies' dummy vertices. -/
theorem mbqcTrapEdge_rejected_zero (left right : Key) (mask report out : Bool)
    (h : (mbqcHorizontalResult (.trap true) left right mask report).2 = false) :
    TrapCopy.horizontalCiphertext true left.1 right.1 (mask.toNat : ZMod 2)
      left.2 right.2 (report,out) = 0 := by
  apply TrapCopy.horizontalCiphertext_trap_wrong_zero
  cases mask <;> cases report <;> simp_all [mbqcHorizontalResult]

private def cvqcPrivate3_readBits {n : ℕ} (w : Str) : Qubits n := fun i => w.getD i.val false

private theorem cvqcPrivate3_readBits_ofFn {n : ℕ} (b : Qubits n) : cvqcPrivate3_readBits (List.ofFn b) = b := by
  funext i
  have hi : i.val < (List.ofFn b).length := by simpa only [List.length_ofFn] using i.isLt
  simp only [cvqcPrivate3_readBits,List.getD_eq_getElem _ _ hi,List.getElem_ofFn]

theorem functionOnBits_polytime {n : ℕ} (f : Qubits n → Str) :
    ∃ p : Str → Str, PolyTimeComputable p ∧ ∀ b : Qubits n, p (List.ofFn b) = f b := by
  obtain ⟨p,hp,hs⟩ := FiniteStateReadout.bounded_polytime n (f ∘ cvqcPrivate3_readBits)
  refine ⟨p,hp,fun b => ?_⟩
  rw [hs _ (by simp only [List.length_ofFn,le_refl]),Function.comp_apply,cvqcPrivate3_readBits_ofFn]

/-- Private finite input to a local horizontal command or reply update. -/
def mbqcHorizontalBits (mode : MBQCHorizontalMode) (left right : Key) (mask report : Bool) : Qubits 14 :=
  @Fin.addCases 4 10 (fun _ => Bool) mode.bits
    (@Fin.addCases 4 6 (fun _ => Bool) (keyBits left)
      (@Fin.addCases 4 2 (fun _ => Bool) (keyBits right) ![mask,report]))

theorem mbqcHorizontalBits_word (mode : MBQCHorizontalMode) (left right : Key) (mask report : Bool) :
    List.ofFn (mbqcHorizontalBits mode left right mask report) =
      List.ofFn mode.bits ++ word left ++ word right ++ [mask,report] := by
  simp only [mbqcHorizontalBits,word,List.ofFn_succ]
  rfl

private def cvqcPrivate3_runHorizontalBits (f : MBQCHorizontalMode → Key → Key → Bool → Bool → Str)
    (b : Qubits 14) : Str :=
  let afterMode (i : Fin 10) := b (Fin.natAdd 4 i)
  let afterLeft (i : Fin 6) := afterMode (Fin.natAdd 4 i)
  let flags (i : Fin 2) := afterLeft (Fin.natAdd 4 i)
  f (MBQCHorizontalMode.cvqcPrivate3_read (fun i => b (Fin.castAdd 10 i)))
    (readKey (fun i => afterMode (Fin.castAdd 6 i)))
    (readKey (fun i => afterLeft (Fin.castAdd 2 i))) (flags 0) (flags 1)

@[simp] private theorem cvqcPrivate3_runHorizontalBits_input
    (f : MBQCHorizontalMode → Key → Key → Bool → Bool → Str)
    (mode : MBQCHorizontalMode) (left right : Key) (mask report : Bool) :
    cvqcPrivate3_runHorizontalBits f (mbqcHorizontalBits mode left right mask report) = f mode left right mask report := by
  simp only [cvqcPrivate3_runHorizontalBits,mbqcHorizontalBits,Fin.addCases_left,Fin.addCases_right,readKey_bits,
    MBQCHorizontalMode.cvqcPrivate3_read_bits]
  rfl

/-- A fixed classical program emits the masked measurement exponent from
the two live pads and private coin before the prover reports an outcome. -/
theorem mbqcHorizontalCommand_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (mode : MBQCHorizontalMode) (left right : Key) (mask report : Bool),
      f (List.ofFn (mbqcHorizontalBits mode left right mask report)) =
        List.ofFn (phaseBits (mbqcHorizontalInstruction mode left right mask)) := by
  obtain ⟨f,hf,h⟩ := functionOnBits_polytime (cvqcPrivate3_runHorizontalBits (fun m l r mask _ =>
    List.ofFn (phaseBits (mbqcHorizontalInstruction m l r mask))))
  exact ⟨f,hf,fun m l r mask report => (h _).trans (cvqcPrivate3_runHorizontalBits_input _ m l r mask report)⟩

/-- A separate classical program writes the successor key and private check. -/
theorem mbqcHorizontalUpdate_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (mode : MBQCHorizontalMode) (left right : Key) (mask report : Bool),
      f (List.ofFn (mbqcHorizontalBits mode left right mask report)) =
        word (mbqcHorizontalResult mode left right mask report).1 ++
          [(mbqcHorizontalResult mode left right mask report).2] := by
  obtain ⟨f,hf,h⟩ := functionOnBits_polytime (cvqcPrivate3_runHorizontalBits (fun m l r mask report =>
    let result := mbqcHorizontalResult m l r mask report
    word result.1 ++ [result.2]))
  exact ⟨f,hf,fun m l r mask report => (h _).trans (cvqcPrivate3_runHorizontalBits_input _ m l r mask report)⟩

/-- A vertical edge consumes two keys and returns their CZ updates. -/
theorem mbqcVerticalUpdate_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (left right : Key),
      f (List.ofFn (Fin.addCases (keyBits left) (keyBits right))) =
        word (mbqcCZKeys left right).1 ++ word (mbqcCZKeys left right).2 := by
  let compute (b : Qubits 8) :=
    let k := mbqcCZKeys (readKey (fun i => b (Fin.castAdd 4 i))) (readKey (fun i => b (Fin.natAdd 4 i)))
    word k.1 ++ word k.2
  obtain ⟨f,hf,h⟩ := functionOnBits_polytime compute
  refine ⟨f,hf,fun left right => (h _).trans ?_⟩
  simp only [compute,Fin.addCases_left,Fin.addCases_right,readKey_bits]

/-- A uniform finite program emits the two-bit T correction and the two
remaining Pauli key bits for each unmeasured output. -/
theorem mbqcDowngrade_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ k : Key, f (word k) =
      List.ofFn ((bitsEquivFin 2).symm ((ZMod.finEquiv 4).symm (downgradeCommand k.1 k.2))) ++
        [decide (k.1 = 1),decide (downgradePhase k.1 k.2 = 1)] := by
  let compute (b : Qubits 4) :=
    let k := readKey b
    List.ofFn ((bitsEquivFin 2).symm ((ZMod.finEquiv 4).symm (downgradeCommand k.1 k.2))) ++
      [decide (k.1 = 1),decide (downgradePhase k.1 k.2 = 1)]
  obtain ⟨f,hf,h⟩ := functionOnBits_polytime compute
  refine ⟨f,hf,fun k => (h (keyBits k)).trans ?_⟩
  simp [compute]

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_MBQCHonestEdgeRound


set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeControlledGates MBQCPadWord
open BoundedStackExecution NativeRoundSerializer
open scoped Matrix

private theorem cvqcPrivate4_command_mask_ofFn {n k : ℕ} (wire : Fin (2*k) ↪ Fin n) (b : Qubits k) (j : Fin k) :
    xmask (List.ofFn wire) (padEnc (List.ofFn b)) (wire (payloadWire k j)) = b j := by
  rw [Padded.xmask_ofFn,Steane.replaceBits_inside]
  change paddedBank k (List.ofFn b) (payloadWire k j) = _
  rw [paddedBank_payload]
  have hj : j.val < (List.ofFn b).length := by simpa only [List.length_ofFn] using j.isLt
  rw [List.getD_eq_getElem _ _ hj,List.getElem_ofFn]

private theorem cvqcPrivate4_singletonWord_run {n : ℕ} (w : List (Instr n)) (ψ : QState n) :
    runLayered (singletonLayers [w]) ψ = runLayer w ψ := by
  rw [singletonLayers_run]
  rfl

/-- Honest horizontal round ports with their native presence/value encoding.
The input bank and the phase scratch wire are allocated separately from the
two data qubits. -/
structure MBQCHorizontalPorts (n : ℕ) where
  message : Fin 6 ↪ Fin n
  left : Fin n
  right : Fin n
  scratch : Fin n
  messageLeft : ∀ j, message j ≠ left
  messageRight : ∀ j, message j ≠ right
  messageScratch : ∀ j, message j ≠ scratch
  leftRight : left ≠ right
  leftScratch : left ≠ scratch
  rightScratch : right ≠ scratch

namespace MBQCHorizontalPorts

def angle {n : ℕ} (P : MBQCHorizontalPorts n) : AngleLayout n where
  command := (payloadWire 3).trans P.message
  target := P.left
  scratch := P.scratch
  commandTarget := fun j => P.messageLeft (payloadWire 3 j)
  commandScratch := fun j => P.messageScratch (payloadWire 3 j)
  targetScratch := P.leftScratch

def step {n : ℕ} (P : MBQCHorizontalPorts n) : RoundStep n where
  inW := List.ofFn P.message
  circ := singletonLayers [P.angle.horizontal P.right P.leftRight]
  outW := [P.left]

theorem step_valid {n : ℕ} (P : MBQCHorizontalPorts n) :
    P.step.inW.Nodup ∧ P.step.outW.Nodup ∧ ∀ l ∈ P.step.circ, LayerOk l :=
  ⟨List.nodup_ofFn_ofInjective P.message.injective,by simp [step],singletonLayers_layerOk _⟩

/-- The ordinary message loader writes the three prescribed exponent bits
to exactly the three controls of the physical edge. -/
theorem command_mask {n : ℕ} (P : MBQCHorizontalPorts n) (δ : ZMod 8) (j : Fin 3) :
    xmask P.step.inW (padEnc (List.ofFn (phaseBits δ))) (P.angle.command j) = phaseBits δ j := by
  change xmask (List.ofFn P.message) (padEnc (List.ofFn (phaseBits δ))) (P.message (payloadWire 3 j)) = _
  exact @cvqcPrivate4_command_mask_ofFn n 3 P.message (phaseBits δ) j

/-- Actual round semantics on the command fiber. The only measured data
wire is the consumed first endpoint. -/
theorem step_run {n : ℕ} (P : MBQCHorizontalPorts n) (δ : ZMod 8) (ψ : QState n) (x : Qubits n)
    (hCommand : ∀ j, x (P.angle.command j) = phaseBits δ j) (hScratch : x P.scratch = false) :
    let loaded := loadX P.step.inW (padEnc (List.ofFn (phaseBits δ))) ψ
    runLayered P.step.circ loaded x =
      apply1 (hadamard * gateT ^ δ.val) P.left (runLayer (controlledZ P.left P.right P.leftRight) loaded) x := by
  intro loaded
  let word := P.angle.horizontal P.right P.leftRight
  have hCirc : P.step.circ = singletonLayers [word] := rfl
  have hNorm := (congrArg (fun c => runLayered c loaded) hCirc).trans (cvqcPrivate4_singletonWord_run word loaded)
  have hδ : readPhase (fun j => x (P.angle.command j)) = δ :=
    (congrArg readPhase (funext hCommand)).trans (readPhase_bits δ)
  have hPhase := congrArg (fun a : ZMod 8 => apply1 (hadamard * gateT ^ a.val) P.left
    (runLayer (controlledZ P.left P.right P.leftRight) loaded) x) hδ
  exact (congrFun hNorm x).trans ((P.angle.run_horizontal P.right P.leftRight loaded x hScratch).trans hPhase)

end MBQCHorizontalPorts

/-- A public vertical edge requires no instruction or reply. -/
def mbqcVerticalRound {n : ℕ} (a b : Fin n) (h : a ≠ b) : RoundStep n where
  inW := []
  circ := singletonLayers [controlledZ a b h]
  outW := []

theorem mbqcVerticalRound_valid {n : ℕ} (a b : Fin n) (h : a ≠ b) :
    (mbqcVerticalRound a b h).inW.Nodup ∧ (mbqcVerticalRound a b h).outW.Nodup ∧
      ∀ l ∈ (mbqcVerticalRound a b h).circ, LayerOk l :=
  ⟨List.nodup_nil,List.nodup_nil,singletonLayers_layerOk _⟩

theorem mbqcVerticalRound_run {n : ℕ} (a b : Fin n) (h : a ≠ b) (ψ : QState n) (x : Qubits n) :
    runLayered (mbqcVerticalRound a b h).circ ψ x = if x a && x b then -ψ x else ψ x := by
  rw [mbqcVerticalRound,singletonLayers_run]
  exact run_controlledZ a b h ψ x

/-- Physical two-bit downgrade message. The high phase control is kept at
zero and consumes no verifier coin or message. -/
structure MBQCDowngradePorts (n : ℕ) where
  angle : AngleLayout n
  message : Fin 4 ↪ Fin n
  fits : ∀ j : Fin 2, angle.command j.succ = message (payloadWire 2 j)

namespace MBQCDowngradePorts

def correctionBits (τ : ZMod 4) : Qubits 2 := (bitsEquivFin 2).symm ((ZMod.finEquiv 4).symm τ)

private theorem cvqcPrivate4_decode_correctionBits (τ : ZMod 4) :
    (readPhase (Fin.cons false (correctionBits τ))).val = τ.val := by
  revert τ
  decide

def step {n : ℕ} (P : MBQCDowngradePorts n) : RoundStep n where
  inW := List.ofFn P.message
  circ := singletonLayers [P.angle.turn]
  outW := []

theorem step_valid {n : ℕ} (P : MBQCDowngradePorts n) :
    P.step.inW.Nodup ∧ P.step.outW.Nodup ∧ ∀ l ∈ P.step.circ, LayerOk l :=
  ⟨List.nodup_ofFn_ofInjective P.message.injective,List.nodup_nil,singletonLayers_layerOk _⟩

theorem command_mask {n : ℕ} (P : MBQCDowngradePorts n) (τ : ZMod 4) (j : Fin 2) :
    xmask P.step.inW (padEnc (List.ofFn (correctionBits τ))) (P.angle.command j.succ) = correctionBits τ j := by
  rw [P.fits]
  exact cvqcPrivate4_command_mask_ofFn P.message (correctionBits τ) j

theorem step_run {n : ℕ} (P : MBQCDowngradePorts n) (τ : ZMod 4) (ψ : QState n) (x : Qubits n)
    (hZero : x (P.angle.command 0) = false) (hCommand : ∀ j : Fin 2, x (P.angle.command j.succ) = correctionBits τ j)
    (hScratch : x P.angle.scratch = false) :
    let loaded := loadX P.step.inW (padEnc (List.ofFn (correctionBits τ))) ψ
    runLayered P.step.circ loaded x = apply1 (gateT ^ τ.val) P.angle.target loaded x := by
  intro loaded
  have hCmd : (fun j => x (P.angle.command j)) = Fin.cons false (correctionBits τ) := by
    funext j
    refine Fin.cases ?_ (fun i => ?_) j
    · exact hZero
    · exact hCommand i
  have hCirc : P.step.circ = singletonLayers [P.angle.turn] := rfl
  have hNorm := (congrArg (fun c => runLayered c loaded) hCirc).trans (cvqcPrivate4_singletonWord_run P.angle.turn loaded)
  have hVal : (readPhase (fun j => x (P.angle.command j))).val = τ.val :=
    (congrArg (fun b => (readPhase b).val) hCmd).trans (cvqcPrivate4_decode_correctionBits τ)
  have hPhase := congrArg (fun k : ℕ => apply1 (gateT ^ k) P.angle.target loaded x) hVal
  exact (congrFun hNorm x).trans ((P.angle.run_turn loaded x hScratch).trans hPhase)

end MBQCDowngradePorts

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_MBQCCopyReplay


set_option autoImplicit false

namespace QSampVerif

open MBQCPadWord

/-- Real angles and trap colors are private. Both choices use the same
public brickwork edge schedule. -/
inductive MBQCCopyChoice where
  | real (angle : ℕ → ℕ → ZMod 8)
  | trap (color : Bool)

def MBQCCopyChoice.mode (choice : MBQCCopyChoice) (row column : ℕ) : MBQCHorizontalMode :=
  match choice with
  | .real angle => .real (angle row column)
  | .trap color => .trap (decide ((row+column)%2 = 1) == color)

theorem MBQCCopyChoice.mode_trap {rows columns : ℕ} (color : Bool) (row : Fin rows)
    (column : Fin columns) :
    (MBQCCopyChoice.trap color).mode row.val column.val =
      .trap (TrapCopy.brickColor (row,column) == color) := rfl

/-- Private initial keys plus the indexed mask coins and ordered raw replies.
Keys at a vertex can depend only on horizontal reports in earlier columns. -/
structure MBQCCopyReplay where
  rows : ℕ
  choice : MBQCCopyChoice
  initial : ℕ → ℕ → Key
  mask : ℕ → ℕ → Bool
  report : ℕ → ℕ → Bool

namespace MBQCCopyReplay

def updatedBit (B : MBQCCopyReplay) (row : ℕ) : ℕ → ZMod 2
  | 0 => (B.initial row 0).1
  | column+1 =>
    let initial := (B.initial row (column+1)).1
    match B.choice with
    | .real _ => initial + decodedTeleportBit (B.report row column) ((B.mask row column).toNat : ZMod 2)
    | .trap _ => initial

/-- Direct replay of a key at the beginning of its column. A previous
horizontal edge contributes its left X key and its own report. -/
def enteringKey (B : MBQCCopyReplay) (row : ℕ) : ℕ → Key
  | 0 => B.initial row 0
  | column+1 => (mbqcHorizontalResult (B.choice.mode row column)
      (B.updatedBit row column,0) (B.initial row (column+1)) (B.mask row column) (B.report row column)).1

@[simp] theorem enteringKey_bit (B : MBQCCopyReplay) (row column : ℕ) :
    (B.enteringKey row column).1 = B.updatedBit row column := by
  cases column with
  | zero => rfl
  | succ c =>
    cases h : B.choice <;>
      simp only [enteringKey,updatedBit,MBQCCopyChoice.mode,mbqcHorizontalResult,
        mbqcCZKeys,updateCZ,teleportOutputKeyEquiv,h]
    all_goals rfl

private theorem cvqcPrivate5_vertical_adjacent (row column : ℕ) (h : brickworkVertical row column = true) :
    brickworkVertical (row+1) column = false := by
  have hParity : row % 2 = 0 ∨ row % 2 = 1 := by omega
  rcases hParity with hr | hr
  · have hs : (row+1)%2 = 1 := by omega
    rw [brickworkVertical,if_pos hr] at h
    have hColumn := of_decide_eq_true h
    rw [brickworkVertical,if_neg (show (row+1)%2 ≠ 0 by omega)]
    exact decide_eq_false (by omega)
  · have hs : (row+1)%2 = 0 := by omega
    rw [brickworkVertical,if_neg (show row%2 ≠ 0 by omega)] at h
    have hColumn := of_decide_eq_true h
    rw [brickworkVertical,if_pos hs]
    exact decide_eq_false (by omega)

def verticalMate (rows row column : ℕ) : Option ℕ :=
  if row+1 < rows && brickworkVertical row column then some (row+1)
  else if 0 < row && brickworkVertical (row-1) column then some (row-1)
  else none

theorem verticalMate_upper {rows row column : ℕ} (hRow : row+1 < rows)
    (hEdge : brickworkVertical row column = true) :
    verticalMate rows row column = some (row+1) := by
  simp [verticalMate,hRow,hEdge]

theorem verticalMate_lower {rows row column : ℕ} (hEdge : brickworkVertical row column = true) :
    verticalMate rows (row+1) column = some row := by
  simp [verticalMate,cvqcPrivate5_vertical_adjacent row column hEdge,hEdge]

/-- Vertical matching leaves X keys untouched and adjusts each T key once. -/
def horizontalKey (B : MBQCCopyReplay) (row column : ℕ) : Key :=
  match verticalMate B.rows row column with
  | none => B.enteringKey row column
  | some mate => (mbqcCZKeys (B.enteringKey row column) (B.enteringKey mate column)).1

@[simp] theorem horizontalKey_bit (B : MBQCCopyReplay) (row column : ℕ) :
    (B.horizontalKey row column).1 = B.updatedBit row column := by
  unfold horizontalKey
  split <;> simp [mbqcCZKeys,updateCZ]

/-- Both endpoints' replays give the same simultaneous vertical update. -/
theorem horizontalKey_pair (B : MBQCCopyReplay) {row column : ℕ} (hRow : row+1 < B.rows)
    (hEdge : brickworkVertical row column = true) :
    (B.horizontalKey row column,B.horizontalKey (row+1) column) =
      mbqcCZKeys (B.enteringKey row column) (B.enteringKey (row+1) column) := by
  simp only [horizontalKey,verticalMate_upper hRow hEdge,verticalMate_lower (rows := B.rows) hEdge]
  rfl

/-- After a horizontal report, direct replay agrees exactly with the
ordinary edge-by-edge verifier update. -/
theorem enteringKey_horizontal (B : MBQCCopyReplay) (row column : ℕ) :
    B.enteringKey row (column+1) =
      (mbqcHorizontalResult (B.choice.mode row column) (B.horizontalKey row column)
        (B.initial row (column+1)) (B.mask row column) (B.report row column)).1 := by
  rw [enteringKey]
  generalize B.choice.mode row column = choice
  cases choice <;> simp only [mbqcHorizontalResult,mbqcCZKeys,updateCZ,horizontalKey_bit]

/-- The actual horizontal message uses the key at that edge and the untouched
successor's initial key. The trap result is kept private through the sweep. -/
def horizontalMessage (B : MBQCCopyReplay) (row column : ℕ) : ZMod 8 :=
  mbqcHorizontalInstruction (B.choice.mode row column) (B.horizontalKey row column)
    (B.initial row (column+1)) (B.mask row column)

def accepts (B : MBQCCopyReplay) (columns : ℕ) : Bool :=
  ((List.range (columns-1)).flatMap fun column => (List.range B.rows).map fun row => (row,column)).all fun p =>
    (mbqcHorizontalResult (B.choice.mode p.1 p.2) (B.horizontalKey p.1 p.2)
      (B.initial p.1 (p.2+1)) (B.mask p.1 p.2) (B.report p.1 p.2)).2

/-- The terminal column also gets its public vertical matching before the
private verifier computes the Pauli downgrade. -/
def outputKey (B : MBQCCopyReplay) (columns row : ℕ) : Key := B.horizontalKey row (columns-1)

end MBQCCopyReplay

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_MBQCHonestCopySchedule


set_option autoImplicit false

namespace QSampVerif

open QAlgorithms.Complexity NativeRoundSerializer

/-- Each public vertex has its own graph wire and a fresh seven-wire
workspace for its outgoing horizontal edge. Unused workspaces are harmless. -/
structure MBQCQuantumGrid (rows columns n : ℕ) where
  data : (Fin rows × Fin columns) ↪ Fin n
  work : ((Fin rows × Fin columns) × Fin 7) ↪ Fin n
  separate : ∀ i j, data i ≠ work j

namespace MBQCQuantumGrid

/-- A concrete graph needs one data wire and seven scratch wires per vertex. -/
def width (rows cols : ℕ) : ℕ := cols*rows + (cols*rows)*7

def vertexEquiv (rows cols : ℕ) : Fin rows × Fin cols ≃ Fin (cols*rows) :=
  (Equiv.prodComm (Fin rows) (Fin cols)).trans finProdFinEquiv

def affine (rows cols : ℕ) : MBQCQuantumGrid rows cols (width rows cols) where
  data := (vertexEquiv rows cols).toEmbedding.trans (Fin.castLEEmb (Nat.le_add_right _ _))
  work := ((Equiv.prodCongr (vertexEquiv rows cols) (Equiv.refl (Fin 7))).trans finProdFinEquiv).toEmbedding.trans
    (wireOffset (cols*rows) (Nat.le_refl _))
  separate := by
    intro v w h
    have hA := (vertexEquiv rows cols v).isLt
    have hB := congrArg Fin.val h
    change (vertexEquiv rows cols v).val = cols*rows + (w.2.val + 7*(vertexEquiv rows cols w.1).val) at hB
    omega

@[simp] theorem affine_data (rows cols : ℕ) (r : Fin rows) (c : Fin cols) :
    ((affine rows cols).data (r,c)).val = r.val + rows*c.val := rfl

@[simp] theorem affine_work (rows cols : ℕ) (r : Fin rows) (c : Fin cols) (j : Fin 7) :
    ((affine rows cols).work ((r,c),j)).val = cols*rows + (j.val + 7*(r.val + rows*c.val)) := rfl

def horizontalPorts {rows cols n : ℕ} (L : MBQCQuantumGrid rows cols n)
    (row : Fin rows) (col next : Fin cols) (different : col ≠ next) : MBQCHorizontalPorts n where
  message := {
    toFun := fun j => L.work ((row,col),Fin.castLE (by decide : 6 ≤ 7) j)
    inj' := fun _ _ he => Fin.ext (congrArg (fun p => p.2.val) (L.work.injective he)) }
  left := L.data (row,col)
  right := L.data (row,next)
  scratch := L.work ((row,col),6)
  messageLeft := fun j => (L.separate _ _).symm
  messageRight := fun j => (L.separate _ _).symm
  messageScratch := by
    intro j he
    have h := congrArg (fun p => p.2.val) (L.work.injective he)
    change j.val = 6 at h
    exact (Nat.ne_of_lt j.isLt) h
  leftRight := fun h => different (congrArg Prod.snd (L.data.injective h))
  leftScratch := L.separate _ _
  rightScratch := L.separate _ _

def edgeStep {rows cols n : ℕ} (L : MBQCQuantumGrid rows cols n)
    (edge : BrickworkEdge) (fits : edge.inGrid rows cols) : RoundStep n :=
  match edge with
  | .vertical row col =>
    let upper : Fin rows × Fin cols := (⟨row,fits.1⟩,⟨col,fits.2.1⟩)
    let lower : Fin rows × Fin cols := (⟨row+1,fits.2.2.1⟩,⟨col,fits.2.2.2⟩)
    mbqcVerticalRound (L.data upper) (L.data lower) (by
      intro h
      have hRow := congrArg (fun p => p.1.val) (L.data.injective h)
      change row = row+1 at hRow
      omega)
  | .horizontal row col =>
    (L.horizontalPorts ⟨row,fits.1⟩ ⟨col,fits.2.1⟩ ⟨col+1,fits.2.2.2⟩ (by
      intro h
      have hCol := congrArg Fin.val h
      change col = col+1 at hCol
      omega)).step

theorem edgeStep_valid {rows cols n : ℕ} (L : MBQCQuantumGrid rows cols n) (edge : BrickworkEdge)
    (fits : edge.inGrid rows cols) :
    (L.edgeStep edge fits).inW.Nodup ∧ (L.edgeStep edge fits).outW.Nodup ∧
      ∀ l ∈ (L.edgeStep edge fits).circ, LayerOk l := by
  cases edge
  · exact mbqcVerticalRound_valid _ _ _
  · exact MBQCHorizontalPorts.step_valid _

/-- Real and trap copies run the same honest public schedule. Their private
roles affect the initial states and existing verifier messages. -/
def schedule {rows cols n : ℕ} (L : MBQCQuantumGrid rows cols n) : List (RoundStep n) :=
  (brickworkEdges rows cols).attach.map fun edge => L.edgeStep edge.val (brickworkEdges_inGrid rows cols edge.property)

theorem schedule_valid {rows cols n : ℕ} (L : MBQCQuantumGrid rows cols n) (s : RoundStep n)
    (hs : s ∈ L.schedule) : s.inW.Nodup ∧ s.outW.Nodup ∧ ∀ l ∈ s.circ, LayerOk l := by
  obtain ⟨edge,_,rfl⟩ := List.mem_map.mp hs
  exact L.edgeStep_valid edge.val _

@[simp] theorem schedule_length {rows cols n : ℕ} (L : MBQCQuantumGrid rows cols n) :
    L.schedule.length = (brickworkEdges rows cols).length := by simp [schedule]

end MBQCQuantumGrid

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_MBQCCopyInput


set_option autoImplicit false

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic MBQCPadWord

/-- Addresses of one copy in the original ordered source and MBQC stages.
The vertices and mask coins are stored in column-major order. -/
structure MBQCCopyLayout where
  rows : ℕ
  columns : ℕ
  firstVertex : ℕ
  firstMask : ℕ
  firstRound : ℕ

namespace MBQCCopyLayout

def vertexIndex (rows row col offset : ℕ) : ℕ := offset + col*rows + row

theorem vertexIndex_lt {rows columns row col offset : ℕ} (hr : row < rows) (hc : col < columns) :
    vertexIndex rows row col offset < offset + columns*rows := by
  have hCol := Nat.mul_le_mul_right rows (Nat.succ_le_of_lt hc)
  rw [Nat.succ_mul] at hCol
  unfold vertexIndex
  omega

theorem vertexIndex_program : HasProgram (fun a : Fin 4 → ℕ => vertexIndex (a 0) (a 1) (a 2) (a 3)) :=
  add (add (argument 3) (mul (argument 2) (argument 0))) (argument 1)

/-- Look up a vertex's field in a table ordered by copy, column and row. -/
theorem vertexFieldAt_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (table : List Str) (rows row col offset : ℕ) (h : vertexIndex rows row col offset < table.length),
      f (tup [input (![rows,row,col,offset] : Fin 4 → ℕ),tup table]) = table[vertexIndex rows row col offset] := by
  obtain ⟨index,hIndex,hi⟩ := vertexIndex_program
  obtain ⟨lookup,hLookup,hl⟩ := unaryTupleLookup_polytime
  choose field hField hF using (fun j : Fin 2 => tupField_polytime j)
  refine ⟨fun w => lookup (tup [index (field 0 w),field 1 w]),hLookup.comp ((hIndex.comp (hField 0)).tup2 (hField 1)),?_⟩
  intro table rows row col offset hFit
  let a : Fin 4 → ℕ := ![rows,row,col,offset]
  let fields : Fin 2 → Str := ![input a,tup table]
  let w := tup (List.ofFn fields)
  have h₀ : field 0 w = input a := hF 0 fields
  have h₁ : field 1 w = tup table := hF 1 fields
  change lookup (tup [index (field 0 w),field 1 w]) = _
  rw [h₀,h₁,hi]
  exact hl table _ hFit

/-- Access a four-bit initial X/T key in the previously generated source
key table, in the public order of the MBQC graph vertices. -/
theorem initialKeyAt_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (keys : List Key) (rows row col offset : ℕ) (h : vertexIndex rows row col offset < keys.length),
      f (tup [input (![rows,row,col,offset] : Fin 4 → ℕ),tup (keys.map word)]) =
        word keys[vertexIndex rows row col offset] := by
  obtain ⟨f,hf,h⟩ := vertexFieldAt_polytime
  refine ⟨f,hf,fun keys rows row col offset i => ?_⟩
  rw [h _ _ _ _ _ (by simpa only [List.length_map] using i),List.getElem_map]

/-- Read the independent horizontal mask coin at the copy's vertex address. -/
theorem maskAt_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (tape : Str) (rows row col offset : ℕ),
      f (tup [input (![rows,row,col,offset] : Fin 4 → ℕ),tape]) =
        [tape.getD (vertexIndex rows row col offset) false] := by
  obtain ⟨index,hIndex,hi⟩ := vertexIndex_program
  obtain ⟨read,hRead,hr⟩ := RSPTapeField.read_polytime
  choose field hField hF using (fun j : Fin 2 => tupField_polytime j)
  let frame := TicketWordAssembly.affineField 1 0
  let width := StringTransducers.rewriteBits (encNat 1) [] (fun b => [b])
  have hFrame : PolyTimeComputable frame := TicketWordAssembly.affineField_polytime ..
  have hWidth : PolyTimeComputable width := StringTransducers.rewriteBits_polytime ..
  refine ⟨fun w => read (frame (index (field 0 w)) ++ width (field 1 w)),
    hRead.comp ((hFrame.comp (hIndex.comp (hField 0))).append (hWidth.comp (hField 1))),?_⟩
  intro tape rows row col offset
  let a : Fin 4 → ℕ := ![rows,row,col,offset]
  let fields : Fin 2 → Str := ![input a,tape]
  let w := tup (List.ofFn fields)
  have h₀ : field 0 w = input a := hF 0 fields
  have h₁ : field 1 w = tape := hF 1 fields
  change read (frame (index (field 0 w)) ++ width (field 1 w)) = _
  rw [h₀,h₁,hi]
  let i := vertexIndex rows row col offset
  change read (TicketWordAssembly.affineField 1 0 (unary i) ++ width tape) = _
  have ht : width tape = encNat 1 ++ tape := by simp [width,StringTransducers.rewriteBits]
  rw [TicketWordAssembly.affineField_spec,Nat.one_mul,Nat.add_zero,ht,hr]
  rfl

/-- Instantiate the local replay with the original bounded verifier view.
Its initial keys come from the retained source rows. -/
def replay (layout : MBQCCopyLayout) (choice : MBQCCopyChoice) (keys : List Key)
    (maskTape : Str) (V : ClassicalVerifier) (x : Str) (tr : List (Str × Str)) : MBQCCopyReplay where
  rows := layout.rows
  choice := choice
  initial := fun row col => keys.getD (vertexIndex layout.rows row col layout.firstVertex) (0,0)
  mask := fun row col => maskTape.getD (vertexIndex layout.rows row col layout.firstMask) false
  report := fun row col =>
    let recorded := tr.getD (layout.firstRound + brickworkHorizontalRound layout.rows row col) ([],[])
    (recorded.2.take (V.msgBound x)).getD 0 false

end MBQCCopyLayout

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_MBQCLocalKeyReplay


set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity MBQCPadWord

def MBQCCopyChoice.isReal : MBQCCopyChoice → Bool
  | .real _ => true
  | .trap _ => false

/-- A live key is determined by the two local predecessor reports. The
earlier report contributes the previous vertex's X bit. -/
def mbqcEnteringKey (real hasPrevious hasEarlier : Bool) (current previous : Key)
    (mask report earlierMask earlierReport : Bool) : Key :=
  if hasPrevious then
    let carry := if real && hasEarlier then decodedTeleportBit earlierReport (earlierMask.toNat : ZMod 2) else 0
    let mode := if real then MBQCHorizontalMode.real 0 else .trap false
    (mbqcHorizontalResult mode (previous.1 + carry,0) current mask report).1
  else current

theorem MBQCCopyReplay.enteringKey_local (B : MBQCCopyReplay) (row column : ℕ) :
    B.enteringKey row column = mbqcEnteringKey B.choice.isReal (decide (0 < column)) (decide (1 < column))
      (B.initial row column) (B.initial row (column-1))
      (B.mask row (column-1)) (B.report row (column-1)) (B.mask row (column-2)) (B.report row (column-2)) := by
  cases column with
  | zero => rfl
  | succ prev =>
    cases prev <;> cases hChoice : B.choice <;>
      simp [enteringKey,updatedBit,mbqcEnteringKey,MBQCCopyChoice.isReal,MBQCCopyChoice.mode,mbqcHorizontalResult,
        hChoice,mbqcCZKeys,updateCZ]

def mbqcEnteringKeyBits (real hasPrevious hasEarlier : Bool) (current previous : Key)
    (mask report earlierMask earlierReport : Bool) : Qubits 15 :=
  @Fin.addCases 3 12 (fun _ => Bool) ![real,hasPrevious,hasEarlier]
    (@Fin.addCases 4 8 (fun _ => Bool) (keyBits current)
      (@Fin.addCases 4 4 (fun _ => Bool) (keyBits previous) ![mask,report,earlierMask,earlierReport]))

private def cvqcPrivate8_readEnteringKey (w : Qubits 15) : Str :=
  let keys (x : Fin 12) := w (Fin.natAdd 3 x)
  let previous (x : Fin 8) := keys (Fin.natAdd 4 x)
  let flags (x : Fin 4) := previous (Fin.natAdd 4 x)
  word (mbqcEnteringKey (w 0) (w 1) (w 2)
    (readKey fun j => keys (Fin.castAdd 8 j)) (readKey fun j => previous (Fin.castAdd 4 j))
    (flags 0) (flags 1) (flags 2) (flags 3))

/-- The local verifier replay has a polynomial-time finite program with the
same key representation as the initial source key table. -/
theorem mbqcEnteringKey_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (real hasPrevious hasEarlier : Bool) (current previous : Key) (mask report earlierMask earlierReport : Bool),
      f (List.ofFn (mbqcEnteringKeyBits real hasPrevious hasEarlier current previous mask report earlierMask earlierReport)) =
        word (mbqcEnteringKey real hasPrevious hasEarlier current previous mask report earlierMask earlierReport) := by
  obtain ⟨f,hf,h⟩ := functionOnBits_polytime cvqcPrivate8_readEnteringKey
  refine ⟨f,hf,fun real hasPrevious hasEarlier current previous mask report earlierMask earlierReport => (h _).trans ?_⟩
  simp only [cvqcPrivate8_readEnteringKey,mbqcEnteringKeyBits,Fin.addCases_left,Fin.addCases_right,readKey_bits]
  rfl

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_MBQCSplitBanks


set_option autoImplicit false

namespace QSampVerif

open QAlgorithms.Complexity UnaryTupleArithmetic NativeRoundSerializer

private def cvqcPrivate9_splitIndex (area data work i : ℕ) : ℕ := if i < area then data+i else work+(i-area)

/-- Place a compact copy inside separate shared data and scratch banks.
The data addresses are the original contiguous retained computation order. -/
def mbqcSplitPlacement {n : ℕ} (area data work : ℕ)
    (hData : data+area ≤ work) (hWork : work+area*7 ≤ n) : Fin (area+area*7) ↪ Fin n where
  toFun i := ⟨cvqcPrivate9_splitIndex area data work i.val,by
    have hi := i.isLt
    unfold cvqcPrivate9_splitIndex
    split <;> omega⟩
  inj' := by
    intro i j he
    have hEq := congrArg Fin.val he
    change cvqcPrivate9_splitIndex area data work i.val = cvqcPrivate9_splitIndex area data work j.val at hEq
    apply Fin.ext
    by_cases hi : i.val < area <;> by_cases hj : j.val < area <;> simp only [cvqcPrivate9_splitIndex,hi,hj,if_true,if_false] at hEq <;> omega

theorem mbqcSplitPlacement_data {n : ℕ} (rows cols data work : ℕ)
    (hData : data+cols*rows ≤ work) (hWork : work+(cols*rows)*7 ≤ n) (r : Fin rows) (c : Fin cols) :
    (mbqcSplitPlacement (cols*rows) data work hData hWork ((MBQCQuantumGrid.affine rows cols).data (r,c))).val =
      data + (r.val + rows*c.val) := by
  change cvqcPrivate9_splitIndex (cols*rows) data work ((MBQCQuantumGrid.affine rows cols).data (r,c)).val = _
  have hV := (MBQCQuantumGrid.vertexEquiv rows cols (r,c)).isLt
  change r.val + rows*c.val < cols*rows at hV
  rw [MBQCQuantumGrid.affine_data,cvqcPrivate9_splitIndex,if_pos hV]

theorem mbqcSplitPlacement_work {n : ℕ} (rows cols data work : ℕ)
    (hData : data+cols*rows ≤ work) (hWork : work+(cols*rows)*7 ≤ n) (r : Fin rows) (c : Fin cols) (j : Fin 7) :
    (mbqcSplitPlacement (cols*rows) data work hData hWork ((MBQCQuantumGrid.affine rows cols).work ((r,c),j))).val =
      work + (j.val + 7*(r.val+rows*c.val)) := by
  change cvqcPrivate9_splitIndex (cols*rows) data work ((MBQCQuantumGrid.affine rows cols).work ((r,c),j)).val = _
  rw [MBQCQuantumGrid.affine_work,cvqcPrivate9_splitIndex,if_neg (by omega),Nat.add_sub_cancel_left]

private def cvqcPrivate9_SplitSpec := { p : ℕ × ℕ × ℕ × ℕ // p.2.1+p.1 ≤ p.2.2.1 ∧ p.2.2.1+p.1*7 ≤ p.2.2.2 }

/-- Emit the exact wire map used to connect a native MBQC round to the
public output block of the source prover. -/
theorem mbqcSplitPlacement_word_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (area data work n : ℕ) (hData : data+area ≤ work) (hWork : work+area*7 ≤ n),
      f (input (![area,data,work] : Fin 3 → ℕ)) =
        wireList (List.ofFn (mbqcSplitPlacement area data work hData hWork)) := by
  let args (d : cvqcPrivate9_SplitSpec) : Fin 3 → ℕ := ![d.val.1,d.val.2.1,d.val.2.2.1]
  let e (d : cvqcPrivate9_SplitSpec) := mbqcSplitPlacement d.val.1 d.val.2.1 d.val.2.2.1 d.property.1 d.property.2
  let width (a : Fin 3 → ℕ) := a 0 + a 0*7
  let value (a : Fin 4 → ℕ) := cvqcPrivate9_splitIndex (a 0) (a 1) (a 2) (a 3)
  have hWidth : HasProgram width := add (argument 0) (mul (argument 0) (constant 7))
  have hVal : HasProgram value := ifLt (argument 3) (argument 0) (add (argument 1) (argument 3))
    (add (argument 2) (sub (argument 3) (argument 0)))
  have hAt (d : cvqcPrivate9_SplitSpec) (i : Fin (width (args d))) : value (Fin.snoc (args d) i.val) = (e d i).val := by
    rfl
  obtain ⟨f,hf,hs⟩ := NativeDynamicWireList.wireList_polytime args hWidth e value hVal hAt
  exact ⟨f,hf,fun area data work n hData hWork => hs ⟨(area,data,work,n),hData,hWork⟩⟩

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_MBQCLiveKeyRuntime


set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic MBQCPadWord

private def cvqcPrivate10_earlierColumns (w : Str) : Str :=
  let s := w.foldl (fun (s : Bool × Bool) _ => (true,s.1)) (false,false)
  [s.1,s.2]

private theorem cvqcPrivate10_earlierColumns_spec (n : ℕ) : cvqcPrivate10_earlierColumns (unary n) = [decide (0 < n),decide (1 < n)] := by
  have stay (w : Str) : w.foldl (fun (s : Bool × Bool) _ => (true,s.1)) (true,true) = (true,true) := by
    induction w with
    | nil => rfl
    | cons _ _ ih => exact ih
  cases n with
  | zero => rfl
  | succ n =>
    cases n with
    | zero => rfl
    | succ n =>
      simp only [cvqcPrivate10_earlierColumns,unary,List.replicate_succ,List.foldl_cons,stay]
      rfl

private theorem cvqcPrivate10_enteringBits_eq (real previous earlier : Bool) (a b : Key) (m r m' r' : Bool) :
    List.ofFn (mbqcEnteringKeyBits real previous earlier a b m r m' r') =
      [real,previous,earlier] ++ word a ++ word b ++ [m,r,m',r'] := by
  simp only [mbqcEnteringKeyBits,word,List.ofFn_succ]
  rfl

private theorem cvqcPrivate10_enteringKey_ignores_missing (B : MBQCCopyReplay) (row col : ℕ) (r₁ r₂ : Bool)
    (h₁ : 0 < col → r₁ = B.report row (col-1)) (h₂ : 1 < col → r₂ = B.report row (col-2)) :
    mbqcEnteringKey B.choice.isReal (decide (0 < col)) (decide (1 < col))
      (B.initial row col) (B.initial row (col-1)) (B.mask row (col-1)) r₁ (B.mask row (col-2)) r₂ =
        B.enteringKey row col := by
  rw [MBQCCopyReplay.enteringKey_local]
  by_cases hPrev : 0 < col
  · rw [h₁ hPrev]
    by_cases hOld : 1 < col
    · rw [h₂ hOld]
    · simp [mbqcEnteringKey,hOld]
  · simp [mbqcEnteringKey,hPrev]

/-- The original clipped transcript and private tapes compute a column's
live key. Only completed reports in predecessor columns are accessed. -/
theorem mbqcEnteringKeyView_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (layout : MBQCCopyLayout) (choice : MBQCCopyChoice) (keys : List Key) (maskTape : Str)
      (V : ClassicalVerifier) (x tape : Str) (tr : List (Str × Str)) (row col : ℕ),
      MBQCCopyLayout.vertexIndex layout.rows row col layout.firstVertex < keys.length →
      (∀ before < col, layout.firstRound + brickworkHorizontalRound layout.rows row before < tr.length) →
      f (tup [input (![layout.rows,row,col,layout.firstVertex,layout.firstMask,layout.firstRound] : Fin 6 → ℕ),
        tup (keys.map word),maskTape,V.view x tape tr,[choice.isReal]]) =
        word ((layout.replay choice keys maskTape V x tr).enteringKey row col) := by
  obtain ⟨initial,hInitial,hi⟩ := MBQCCopyLayout.initialKeyAt_polytime
  obtain ⟨mask,hMask,hm⟩ := MBQCCopyLayout.maskAt_polytime
  obtain ⟨reply,hReply,hReplyBit,hr⟩ := brickworkReportBit_polytime
  obtain ⟨replay,hReplay,hRun⟩ := mbqcEnteringKey_polytime
  obtain ⟨subtract,hSubtract,hs⟩ := sub (argument (0 : Fin 2)) (argument 1)
  choose field hField hF using (fun j : Fin 5 => tupField_polytime j)
  choose param hParam hP using (fun j : Fin 6 => tupField_polytime j)
  let number (j : Fin 6) := param j ∘ field 0
  have hNumber (j : Fin 6) : PolyTimeComputable (number j) := (hParam j).comp (hField 0)
  let constant (n : ℕ) := StringTransducers.rewriteBits (unary n) [] (fun _ => [])
  have hConstant (n : ℕ) : PolyTimeComputable (constant n) := StringTransducers.rewriteBits_polytime ..
  let pred (n : ℕ) (w : Str) := subtract (tup [number 2 w,constant n w])
  have hPred (n : ℕ) : PolyTimeComputable (pred n) := hSubtract.comp ((hNumber 2).tup2 (hConstant n))
  let address (n : ℕ) (offset : Fin 6) (w : Str) := tup [number 0 w,number 1 w,pred n w,number offset w]
  have hAddress (n : ℕ) (offset : Fin 6) : PolyTimeComputable (address n offset) := by
    apply tuple_polytime [number 0,number 1,pred n,number offset]
    intro g hg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl
    · exact hNumber 0
    · exact hNumber 1
    · exact hPred n
    · exact hNumber offset
  let readKey (n : ℕ) (w : Str) := initial (tup [address n 3 w,field 1 w])
  let readMask (n : ℕ) (w : Str) := mask (tup [address n 4 w,field 2 w])
  let readReply (n : ℕ) (w : Str) := reply (tup [tup [number 0 w,number 1 w,pred n w],number 5 w,field 3 w])
  have hKey (n : ℕ) : PolyTimeComputable (readKey n) := hInitial.comp ((hAddress n 3).tup2 (hField 1))
  have hReadMask (n : ℕ) : PolyTimeComputable (readMask n) := hMask.comp ((hAddress n 4).tup2 (hField 2))
  have hReadReply (n : ℕ) : PolyTimeComputable (readReply n) := by
    apply hReply.comp
    let site (w : Str) := tup [number 0 w,number 1 w,pred n w]
    have hSite : PolyTimeComputable site := by
      apply tuple_polytime [number 0,number 1,pred n]
      intro g hg
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
      rcases hg with rfl | rfl | rfl
      · exact hNumber 0
      · exact hNumber 1
      · exact hPred n
    apply tuple_polytime [site,number 5,field 3]
    intro g hg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl
    · exact hSite
    · exact hNumber 5
    · exact hField 3
  have hEarly : PolyTimeComputable cvqcPrivate10_earlierColumns :=
    FiniteStateReadout.polytime (fun (s : Bool × Bool) _ => (true,s.1)) (fun s => [s.1,s.2]) (false,false)
  let bits (w : Str) := field 4 w ++ cvqcPrivate10_earlierColumns (number 2 w) ++ readKey 0 w ++ readKey 1 w ++
    readMask 1 w ++ readReply 1 w ++ readMask 2 w ++ readReply 2 w
  have hBits : PolyTimeComputable bits := (((((((hField 4).append (hEarly.comp (hNumber 2))).append (hKey 0)).append
    (hKey 1)).append (hReadMask 1)).append (hReadReply 1)).append (hReadMask 2)).append (hReadReply 2)
  refine ⟨replay ∘ bits,hReplay.comp hBits,?_⟩
  intro L choice keys maskTape V x tape tr row col hFit hPast
  let B := L.replay choice keys maskTape V x tr
  let a : Fin 6 → ℕ := ![L.rows,row,col,L.firstVertex,L.firstMask,L.firstRound]
  let fields : Fin 5 → Str := ![input a,tup (keys.map word),maskTape,V.view x tape tr,[choice.isReal]]
  let w := tup (List.ofFn fields)
  have hF' (j : Fin 5) : field j w = fields j := hF j fields
  have hN (j : Fin 6) : number j w = unary (a j) := by
    change param j (field 0 w) = _
    rw [show field 0 w = input a from hF' 0]
    exact hP j (fun j => unary (a j))
  have hPred' (n : ℕ) : pred n w = unary (col-n) := by
    change subtract (tup [number 2 w,constant n w]) = _
    rw [show number 2 w = unary col from hN 2,show constant n w = unary n by simp [constant,StringTransducers.rewriteBits]]
    exact hs ![col,n]
  have hAddr (n : ℕ) (offset : Fin 6) : address n offset w = input (![L.rows,row,col-n,a offset] : Fin 4 → ℕ) := by
    dsimp only [address]
    rw [hN 0,hN 1,hPred' n,hN offset]
    rfl
  have hKey' (n : ℕ) : readKey n w = word (B.initial row (col-n)) := by
    let j := MBQCCopyLayout.vertexIndex L.rows row (col-n) L.firstVertex
    have hj : j < keys.length := by
      have hLe := Nat.mul_le_mul_right L.rows (Nat.sub_le col n)
      dsimp only [j,MBQCCopyLayout.vertexIndex] at hFit ⊢
      omega
    change initial (tup [address n 3 w,field 1 w]) = _
    rw [hAddr,show field 1 w = tup (keys.map word) from hF' 1]
    change initial (tup [input (![L.rows,row,col-n,L.firstVertex] : Fin 4 → ℕ),tup (keys.map word)]) = _
    rw [hi _ _ _ _ _ hj]
    change word keys[j] = word (keys.getD j (0,0))
    rw [List.getD_eq_getElem _ _ hj]
  have hMask' (n : ℕ) : readMask n w = [B.mask row (col-n)] := by
    change mask (tup [address n 4 w,field 2 w]) = _
    rw [hAddr,show field 2 w = maskTape from hF' 2,hm]
    rfl
  have hReply' (n : ℕ) : ∃ b : Bool, readReply n w = [b] ∧ (col-n < col → b = B.report row (col-n)) := by
    change ∃ b, reply (tup [tup [number 0 w,number 1 w,pred n w],number 5 w,field 3 w]) = [b] ∧ _
    rw [hN 0,hN 1,hPred' n,hN 5,show field 3 w = V.view x tape tr from hF' 3]
    obtain ⟨b,hb⟩ := hReplyBit (tup [input (![L.rows,row,col-n] : Fin 3 → ℕ),unary L.firstRound,V.view x tape tr])
    refine ⟨b,hb,fun hBefore => ?_⟩
    have hI := hPast (col-n) hBefore
    have he := hr V x tape tr L.rows row (col-n) L.firstRound hI
    rw [hb] at he
    change b = (((tr.getD (L.firstRound+brickworkHorizontalRound L.rows row (col-n)) ([],[])).2).take (V.msgBound x)).getD 0 false
    rw [List.getD_eq_getElem _ _ hI]
    injection he
  obtain ⟨r₁,hR₁,h₁⟩ := hReply' 1
  obtain ⟨r₂,hR₂,h₂⟩ := hReply' 2
  change replay (bits w) = _
  simp only [bits,show field 4 w = [choice.isReal] from hF' 4,show number 2 w = unary col from hN 2,
    cvqcPrivate10_earlierColumns_spec,hKey',Nat.sub_zero,hMask',hR₁,hR₂,List.append_assoc]
  have hPacked := cvqcPrivate10_enteringBits_eq choice.isReal (decide (0 < col)) (decide (1 < col))
    (B.initial row col) (B.initial row (col-1)) (B.mask row (col-1)) r₁ (B.mask row (col-2)) r₂
  simp only [List.append_assoc,List.cons_append,List.nil_append] at hPacked ⊢
  rw [← hPacked,hRun]
  exact congrArg word (cvqcPrivate10_enteringKey_ignores_missing B row col r₁ r₂ (fun _ => h₁ (by omega)) (fun _ => h₂ (by omega)))

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_MBQCMateRuntime


set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic MBQCPadWord

def mbqcHasNextRow (rows row col : ℕ) : Bool := decide (row+1 < rows) && brickworkVertical row col

def mbqcHasPreviousRow (row col : ℕ) : Bool := decide (0 < row) && brickworkVertical (row-1) col

/-- The two local matching flags are generated from the public graph
dimensions and coordinates, using exactly the graph's vertical predicate. -/
theorem mbqcMateFlags_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ rows row col : ℕ, f (input (![rows,row,col] : Fin 3 → ℕ)) =
      [mbqcHasNextRow rows row col,mbqcHasPreviousRow row col] := by
  obtain ⟨test,hTest,ht⟩ := brickworkVertical_polytime
  obtain ⟨down,hDown,hd⟩ := ifLt (add (argument (1 : Fin 3)) (constant 1)) (argument 0) (constant 1) (constant 0)
  obtain ⟨up,hUp,hu⟩ := ifLt (constant 0) (argument (1 : Fin 3)) (constant 1) (constant 0)
  obtain ⟨previous,hPrevious,hp⟩ := sub (argument (1 : Fin 3)) (constant 1)
  choose field hField hF using (fun j : Fin 3 => tupField_polytime j)
  let downTest (w : Str) := test (tup [field 1 w,field 2 w])
  let upTest (w : Str) := test (tup [previous w,field 2 w])
  let conjunct (w : Str) := [decide (w.length = 2)]
  obtain ⟨flag,hFlag,hf⟩ := FiniteStateReadout.bounded_polytime 2 conjunct
  have hBool (a b : Bool) : flag (unary a.toNat ++ unary b.toNat) = [a && b] := by
    rw [hf _ (by cases a <;> cases b <;> decide)]
    cases a <;> cases b <;> rfl
  let withDown (w : Str) := flag (down w ++ downTest w)
  let withUp (w : Str) := flag (up w ++ upTest w)
  have hWithDown : PolyTimeComputable withDown := hFlag.comp (hDown.append (hTest.comp ((hField 1).tup2 (hField 2))))
  have hWithUp : PolyTimeComputable withUp := hFlag.comp (hUp.append (hTest.comp (hPrevious.tup2 (hField 2))))
  refine ⟨fun w => withDown w ++ withUp w,hWithDown.append hWithUp,?_⟩
  intro rows row col
  let a : Fin 3 → ℕ := ![rows,row,col]
  let w := input a
  have h₁ : field 1 w = unary row := hF 1 (fun j => unary (a j))
  have h₂ : field 2 w = unary col := hF 2 (fun j => unary (a j))
  have hd' : down w = unary (decide (row+1 < rows)).toNat := by
    rw [show down w = unary (if row+1 < rows then 1 else 0) from hd a]
    by_cases h : row+1<rows <;> simp [h]
  have hu' : up w = unary (decide (0 < row)).toNat := by
    rw [show up w = unary (if 0 < row then 1 else 0) from hu a]
    by_cases h : 0<row <;> simp [h]
  change withDown w ++ withUp w = _
  dsimp only [withDown,withUp,upTest,downTest]
  rw [hd',hu',h₁,h₂,show previous w = unary (row-1) from hp a,ht,ht,hBool,hBool]
  rfl

def mbqcMateKey (next previous : Bool) (self nextKey prevKey : Key) : Key :=
  if next then (mbqcCZKeys self nextKey).1
  else if previous then (mbqcCZKeys self prevKey).1
  else self

/-- The two adjacent rows suffice to compute the pad after the vertical
matching in this column. The row after the boundary can be replaced by
the last row because that candidate is unused. -/
theorem MBQCCopyReplay.horizontalKey_local (B : MBQCCopyReplay) (row col : ℕ) :
    B.horizontalKey row col = mbqcMateKey (mbqcHasNextRow B.rows row col) (mbqcHasPreviousRow row col)
      (B.enteringKey row col) (B.enteringKey (min (row+1) (B.rows-1)) col) (B.enteringKey (row-1) col) := by
  by_cases next : row+1 < B.rows ∧ brickworkVertical row col = true
  · have hm : min (row+1) (B.rows-1) = row+1 := min_eq_left (by have h := next.1; omega)
    simp [MBQCCopyReplay.horizontalKey,MBQCCopyReplay.verticalMate,mbqcHasNextRow,mbqcMateKey,next,hm]
  · by_cases previous : 0 < row ∧ brickworkVertical (row-1) col = true <;>
      simp [MBQCCopyReplay.horizontalKey,MBQCCopyReplay.verticalMate,mbqcHasNextRow,mbqcHasPreviousRow,mbqcMateKey,next,previous]

def mbqcMateKeyBits (next previous : Bool) (current nextKey previousKey : Key) : Qubits 14 :=
  @Fin.addCases 2 12 (fun _ => Bool) ![next,previous]
    (@Fin.addCases 4 8 (fun _ => Bool) (keyBits current)
      (@Fin.addCases 4 4 (fun _ => Bool) (keyBits nextKey) (keyBits previousKey)))

theorem mbqcMateKeyBits_word (next previous : Bool) (current nextKey previousKey : Key) :
    List.ofFn (mbqcMateKeyBits next previous current nextKey previousKey) =
      [next,previous] ++ word current ++ word nextKey ++ word previousKey := by
  simp only [mbqcMateKeyBits,word,List.ofFn_succ]
  rfl

/-- Update the command key for one row after the public vertical matching. -/
theorem mbqcMateKey_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (next previous : Bool) (self nextKey prevKey : Key),
      f (List.ofFn (mbqcMateKeyBits next previous self nextKey prevKey)) = word (mbqcMateKey next previous self nextKey prevKey) := by
  let decode (b : Qubits 14) :=
    let keys (j : Fin 12) := b (Fin.natAdd 2 j)
    let tail (j : Fin 8) := keys (Fin.natAdd 4 j)
    word (mbqcMateKey (b 0) (b 1) (readKey fun j => keys (Fin.castAdd 8 j))
      (readKey fun j => tail (Fin.castAdd 4 j)) (readKey fun j => tail (Fin.natAdd 4 j)))
  obtain ⟨f,hf,h⟩ := functionOnBits_polytime decode
  refine ⟨f,hf,fun next prev a b c => (h _).trans ?_⟩
  simp only [decode,mbqcMateKeyBits,Fin.addCases_left,Fin.addCases_right,readKey_bits]
  rfl

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_MBQCHorizontalKeyRuntime


set_option autoImplicit false

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic MBQCPadWord

/-- Replay the left key after the column's vertical matching. The normalized
input is the same as for the entering-key program. All three candidate rows
are inside the original graph. -/
theorem mbqcHorizontalKeyView_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (layout : MBQCCopyLayout) (choice : MBQCCopyChoice) (keys : List Key) (maskTape : Str)
      (V : ClassicalVerifier) (x tape : Str) (tr : List (Str × Str)) (row col : ℕ),
      row < layout.rows → col < layout.columns →
      layout.firstVertex + layout.columns * layout.rows ≤ keys.length →
      (∀ r < layout.rows, ∀ before < col, layout.firstRound + brickworkHorizontalRound layout.rows r before < tr.length) →
      f (tup [input (![layout.rows,row,col,layout.firstVertex,layout.firstMask,layout.firstRound] : Fin 6 → ℕ),
        tup (keys.map word),maskTape,V.view x tape tr,[choice.isReal]]) =
        word ((layout.replay choice keys maskTape V x tr).horizontalKey row col) := by
  obtain ⟨enter,hEnter,he⟩ := mbqcEnteringKeyView_polytime
  obtain ⟨flags,hFlags,hf⟩ := mbqcMateFlags_polytime
  obtain ⟨update,hUpdate,hu⟩ := mbqcMateKey_polytime
  obtain ⟨after,hAfter,ha⟩ := min (add (argument (1 : Fin 6)) (constant 1)) (sub (argument 0) (constant 1))
  obtain ⟨before,hBefore,hb⟩ := sub (argument (1 : Fin 6)) (constant 1)
  choose field hField hF using (fun j : Fin 5 => tupField_polytime j)
  choose param hParam hP using (fun j : Fin 6 => tupField_polytime j)
  let number (j : Fin 6) := param j ∘ field 0
  have hNumber (j : Fin 6) : PolyTimeComputable (number j) := (hParam j).comp (hField 0)
  let flagInput (w : Str) := tup [number 0 w,number 1 w,number 2 w]
  have hFlagInput : PolyTimeComputable flagInput := by
    apply tuple_polytime [number 0,number 1,number 2]
    intro g hg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl <;> apply hNumber
  let repack (select : Str → Str) (w : Str) := tup
    [tup [number 0 w,select (field 0 w),number 2 w,number 3 w,number 4 w,number 5 w],field 1 w,field 2 w,field 3 w,field 4 w]
  have hRepack (select : Str → Str) (hSelect : PolyTimeComputable select) : PolyTimeComputable (repack select) := by
    let first (w : Str) := tup [number 0 w,select (field 0 w),number 2 w,number 3 w,number 4 w,number 5 w]
    have hFirst : PolyTimeComputable first := by
      apply tuple_polytime [number 0,select ∘ field 0,number 2,number 3,number 4,number 5]
      intro g hg
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hNumber 0
      · exact hSelect.comp (hField 0)
      · exact hNumber 2
      · exact hNumber 3
      · exact hNumber 4
      · exact hNumber 5
    apply tuple_polytime [first,field 1,field 2,field 3,field 4]
    intro g hg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl
    · exact hFirst
    · exact hField 1
    · exact hField 2
    · exact hField 3
    · exact hField 4
  let bits (w : Str) := flags (flagInput w) ++ enter w ++ enter (repack after w) ++ enter (repack before w)
  refine ⟨update ∘ bits,hUpdate.comp ((((hFlags.comp hFlagInput).append hEnter).append
    (hEnter.comp (hRepack _ hAfter))).append (hEnter.comp (hRepack _ hBefore))),?_⟩
  intro L choice keys maskTape V x tape tr row col hRow hCol hK hReports
  let B := L.replay choice keys maskTape V x tr
  let params (r : ℕ) : Fin 6 → ℕ := ![L.rows,r,col,L.firstVertex,L.firstMask,L.firstRound]
  let fields (r : ℕ) : Fin 5 → Str := ![input (params r),tup (keys.map word),maskTape,V.view x tape tr,[choice.isReal]]
  let view (r : ℕ) := tup (List.ofFn (fields r))
  let w := view row
  have hF' (j : Fin 5) : field j w = fields row j := hF j (fields row)
  have hN (j : Fin 6) : number j w = unary (params row j) := by
    change param j (field 0 w) = _
    rw [show field 0 w = input (params row) from hF' 0]
    exact hP j (fun j => unary (params row j))
  have hFlags' : flags (flagInput w) = [mbqcHasNextRow L.rows row col,mbqcHasPreviousRow row col] := by
    change flags (tup [number 0 w,number 1 w,number 2 w]) = _
    rw [hN 0,hN 1,hN 2]
    exact hf L.rows row col
  have hEnter' (r : ℕ) (hR : r < L.rows) : enter (view r) = word (B.enteringKey r col) :=
    he L choice keys maskTape V x tape tr r col
      ((MBQCCopyLayout.vertexIndex_lt hR hCol).trans_le hK) (hReports r hR)
  have hRepack' (select : Str → Str) (r : ℕ) (hR : select (input (params row)) = unary r) :
      repack select w = view r := by
    dsimp only [repack]
    rw [hN 0,hN 2,hN 3,hN 4,hN 5,hF' 0,hF' 1,hF' 2,hF' 3,hF' 4]
    change tup [tup [unary L.rows,select (input (params row)),unary col,unary L.firstVertex,
      unary L.firstMask,unary L.firstRound],tup (keys.map word),maskTape,V.view x tape tr,[choice.isReal]] = _
    rw [hR]
    rfl
  let next := min (row+1) (L.rows-1)
  have hNext : next < L.rows := by
    have hBound : next ≤ L.rows-1 := min_le_right _ _
    omega
  have hPrev : row-1 < L.rows := (Nat.sub_le _ _).trans_lt hRow
  have hDown : repack after w = view next := hRepack' after next (ha (params row))
  have hUp : repack before w = view (row-1) := hRepack' before (row-1) (hb (params row))
  change update (bits w) = _
  rw [show bits w = flags (flagInput w) ++ enter (view row) ++ enter (repack after w) ++
    enter (repack before w) from rfl,hFlags',hDown,hUp,hEnter' row hRow,hEnter' next hNext,hEnter' _ hPrev,
    ← mbqcMateKeyBits_word,hu,MBQCCopyReplay.horizontalKey_local]
  rfl

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_MBQCTerminalSchedule


set_option autoImplicit false

namespace QSampVerif

open QAlgorithms.Complexity NativeRoundSerializer BoundedStackExecution

namespace MBQCQuantumGrid

/-- The terminal column never uses its outgoing-edge workspace. Four of
these wires receive the padded downgrade message, and two start at zero. -/
def downgradePorts {rows cols n : ℕ} (L : MBQCQuantumGrid rows cols n) (row : Fin rows) (out : Fin cols) :
    MBQCDowngradePorts n where
  message := {
    toFun := fun j => L.work ((row,out),Fin.castLE (by decide : 4 ≤ 7) j)
    inj' := fun _ _ he => Fin.ext (congrArg (fun p => p.2.val) (L.work.injective he)) }
  angle := {
    command := {
      toFun := fun j => L.work ((row,out),(![4,1,3] : Fin 3 → Fin 7) j)
      inj' := by
        intro a b h
        have he := congrArg Prod.snd (L.work.injective h)
        fin_cases a <;> fin_cases b <;> simp_all }
    target := L.data (row,out)
    scratch := L.work ((row,out),6)
    commandTarget := fun j => (L.separate _ _).symm
    commandScratch := by
      intro j he
      have h := congrArg Prod.snd (L.work.injective he)
      fin_cases j <;> simp_all
    targetScratch := L.separate _ _ }
  fits := by
    intro j
    fin_cases j <;> rfl

/-- All unmeasured outputs are downgraded in row order, including outputs
from a private trap copy. An empty graph has no terminal rounds. -/
def downgradeSchedule {rows cols n : ℕ} (L : MBQCQuantumGrid rows cols n) : List (RoundStep n) :=
  if h : 0 < cols then
    List.ofFn fun row : Fin rows => (L.downgradePorts row ⟨cols-1,by omega⟩).step
  else []

theorem downgradeSchedule_valid {rows cols n : ℕ} (L : MBQCQuantumGrid rows cols n) (step : RoundStep n)
    (hs : step ∈ L.downgradeSchedule) : step.inW.Nodup ∧ step.outW.Nodup ∧ ∀ l ∈ step.circ, LayerOk l := by
  by_cases h : 0 < cols
  · rw [downgradeSchedule,dif_pos h,List.mem_ofFn] at hs
    obtain ⟨j,rfl⟩ := hs
    exact MBQCDowngradePorts.step_valid _
  · simp [downgradeSchedule,h] at hs

theorem downgradeSchedule_count {rows cols n : ℕ} (L : MBQCQuantumGrid rows cols n) :
    L.downgradeSchedule.length = if 0 < cols then rows else 0 := by
  by_cases h : 0 < cols <;> simp [downgradeSchedule,h]

end MBQCQuantumGrid

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_MBQCHonestRoundTemplate


set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeRoundSerializer NativeControlledGates MBQCPadWord

private theorem cvqcPrivate14_map_controlledPhase {n m : ℕ} (e : Fin n ↪ Fin m) (b : Bool) (c t a : Fin n)
    (hct : c ≠ t) (hca : c ≠ a) (hta : t ≠ a) :
    (controlledPhase b c t a hct hca hta).map (Steane.embedInstr e) =
      controlledPhase b (e c) (e t) (e a) (fun h => hct (e.injective h))
        (fun h => hca (e.injective h)) (fun h => hta (e.injective h)) := by
  cases b <;> rfl

private theorem cvqcPrivate14_map_angle_turn {n m : ℕ} (e : Fin n ↪ Fin m) (L : AngleLayout n) (P : AngleLayout m)
    (hT : e L.target = P.target) (hS : e L.scratch = P.scratch)
    (hC : ∀ j, e (L.command j) = P.command j) :
    L.turn.map (Steane.embedInstr e) = P.turn := by
  simp only [AngleLayout.turn,List.map_append,cvqcPrivate14_map_controlledPhase,controlledZ]
  simp [Steane.embedInstr,hT,hS,hC]

private theorem cvqcPrivate14_map_angle_horizontal {n m : ℕ} (e : Fin n ↪ Fin m) (L : AngleLayout n) (P : AngleLayout m)
    (s : Fin n) (t : Fin m) (hs : L.target ≠ s) (ht : P.target ≠ t)
    (hT : e L.target = P.target) (hS : e L.scratch = P.scratch) (hRight : e s = t)
    (hC : ∀ j, e (L.command j) = P.command j) :
    (L.horizontal s hs).map (Steane.embedInstr e) = P.horizontal t ht := by
  simp only [AngleLayout.horizontal,AngleLayout.turn,List.map_append,cvqcPrivate14_map_controlledPhase,controlledZ]
  congr 1 <;> simp [Steane.embedInstr,hT,hS,hRight,hC]

private theorem cvqcPrivate14_remap_singleton_word {n m : ℕ} (e : Fin n ↪ Fin m) (word : List (Instr n)) :
    singletonLayers (Steane.embedCircuit e (singletonLayers [word])) = singletonLayers [word.map (Steane.embedInstr e)] := by
  simp [singletonLayers,Steane.embedCircuit,List.map_map,Function.comp_def]
  induction word with
  | nil => rfl
  | cons _ _ ih => simp [ih]

namespace MBQCHorizontalPorts

/-- A nine-wire horizontal template is placed by the public vertex and
scratch addresses, with no dependence on the private mode or command. -/
def standard : MBQCHorizontalPorts 9 where
  message := wireOffset 3 (by decide)
  left := 0
  right := 1
  scratch := 2
  messageLeft := by intro j h; have h' := congrArg Fin.val h; change 3+j.val = 0 at h'; omega
  messageRight := by intro j h; have h' := congrArg Fin.val h; change 3+j.val = 1 at h'; omega
  messageScratch := by intro j h; have h' := congrArg Fin.val h; change 3+j.val = 2 at h'; omega
  leftRight := by decide
  leftScratch := by decide
  rightScratch := by decide

private def cvqcPrivate14_orderedWires {n : ℕ} (P : MBQCHorizontalPorts n) : List (Fin n) :=
  [P.left,P.right,P.scratch] ++ List.ofFn P.message

private theorem cvqcPrivate14_orderedWires_len {n : ℕ} (P : MBQCHorizontalPorts n) : P.cvqcPrivate14_orderedWires.length = 9 := by
  simp [cvqcPrivate14_orderedWires]

private theorem cvqcPrivate14_orderedWires_nodup {n : ℕ} (P : MBQCHorizontalPorts n) : P.cvqcPrivate14_orderedWires.Nodup := by
  have hm : (List.ofFn P.message).Nodup := List.nodup_ofFn_ofInjective P.message.injective
  have ha : P.left ∉ List.ofFn P.message := by
    simp only [List.mem_ofFn]
    rintro ⟨j,h⟩
    exact P.messageLeft j h
  have hb : P.right ∉ List.ofFn P.message := by
    simp only [List.mem_ofFn]
    rintro ⟨j,h⟩
    exact P.messageRight j h
  have hc : P.scratch ∉ List.ofFn P.message := by
    simp only [List.mem_ofFn]
    rintro ⟨j,h⟩
    exact P.messageScratch j h
  simp only [cvqcPrivate14_orderedWires,List.cons_append,List.nil_append,List.nodup_cons,List.mem_cons,ha,hb,hc,hm,
    P.leftRight,P.leftScratch,P.rightScratch,false_or,not_false_eq_true,true_and]

def placement {n : ℕ} (P : MBQCHorizontalPorts n) : Fin 9 ↪ Fin n :=
  (finCongr P.cvqcPrivate14_orderedWires_len.symm).toEmbedding.trans
    ⟨P.cvqcPrivate14_orderedWires.get,List.nodup_iff_injective_get.mp P.cvqcPrivate14_orderedWires_nodup⟩

@[simp] theorem placement_left {n : ℕ} (P : MBQCHorizontalPorts n) : P.placement 0 = P.left := rfl

@[simp] theorem placement_right {n : ℕ} (P : MBQCHorizontalPorts n) : P.placement 1 = P.right := rfl

@[simp] theorem placement_scratch {n : ℕ} (P : MBQCHorizontalPorts n) : P.placement 2 = P.scratch := rfl

@[simp] theorem placement_message {n : ℕ} (P : MBQCHorizontalPorts n) (j : Fin 6) :
    P.placement (standard.message j) = P.message j := by
  fin_cases j <;> rfl

theorem placement_step {n : ℕ} (P : MBQCHorizontalPorts n) : remapStep P.placement standard.step = P.step := by
  have hCommand (j : Fin 3) : P.placement (standard.angle.command j) = P.angle.command j :=
    P.placement_message (BoundedStackExecution.payloadWire 3 j)
  have hWord := cvqcPrivate14_map_angle_horizontal P.placement standard.angle P.angle standard.right P.right standard.leftRight
    P.leftRight (P.placement_left) (P.placement_scratch) (P.placement_right) hCommand
  have hInput : (List.ofFn standard.message).map P.placement = List.ofFn P.message := by
    rw [List.map_ofFn]
    exact congrArg List.ofFn (funext P.placement_message)
  simp only [remapStep,step,RoundStep.mk.injEq,hInput,cvqcPrivate14_remap_singleton_word,hWord]
  change True ∧ True ∧ [P.placement 0] = [P.left]
  simp only [placement_left,and_self]

end MBQCHorizontalPorts

def mbqcVerticalPlacement {n : ℕ} (a b : Fin n) (h : a ≠ b) : Fin 2 ↪ Fin n :=
  ⟨![a,b],by intro i j he; fin_cases i <;> fin_cases j <;> simp_all⟩

theorem mbqcVerticalRound_placement {n : ℕ} (a b : Fin n) (h : a ≠ b) :
    remapStep (mbqcVerticalPlacement a b h) (mbqcVerticalRound 0 1 (by decide : (0 : Fin 2) ≠ 1)) = mbqcVerticalRound a b h := by
  simp only [remapStep,mbqcVerticalRound,List.map_nil,cvqcPrivate14_remap_singleton_word]
  rfl

namespace MBQCDowngradePorts

/-- Seven-wire local template for the two-bit terminal pad conversion. -/
def standard : MBQCDowngradePorts 7 where
  angle := {
    command := ⟨![2,4,6],by intro a b h; fin_cases a <;> fin_cases b <;> simp_all⟩
    target := 0
    scratch := 1
    commandTarget := by intro j; fin_cases j <;> decide
    commandScratch := by intro j; fin_cases j <;> decide
    targetScratch := by decide }
  message := wireOffset 3 (by decide)
  fits := by intro j; fin_cases j <;> rfl

end MBQCDowngradePorts

namespace MBQCQuantumGrid

def downgradePlacement {rows cols n : ℕ} (L : MBQCQuantumGrid rows cols n) (r : Fin rows) (c : Fin cols) : Fin 7 ↪ Fin n where
  toFun := ![L.data (r,c),L.work ((r,c),6),L.work ((r,c),4),L.work ((r,c),0),L.work ((r,c),1),L.work ((r,c),2),L.work ((r,c),3)]
  inj' := by
    intro a b h
    fin_cases a <;> fin_cases b <;> try rfl
    all_goals first | exact False.elim (L.separate _ _ h) | exact False.elim (L.separate _ _ h.symm) | skip
    all_goals
      have he := congrArg Prod.snd (L.work.injective h)
      simp at he

theorem downgradePlacement_step {rows cols n : ℕ} (L : MBQCQuantumGrid rows cols n) (r : Fin rows) (c : Fin cols) :
    remapStep (L.downgradePlacement r c) MBQCDowngradePorts.standard.step = (L.downgradePorts r c).step := by
  let P := L.downgradePorts r c
  let e := L.downgradePlacement r c
  let S := MBQCDowngradePorts.standard
  have hCommand (j : Fin 3) : e (S.angle.command j) = P.angle.command j := by fin_cases j <;> rfl
  have hWord := cvqcPrivate14_map_angle_turn e S.angle P.angle rfl rfl hCommand
  have hInput : (List.ofFn S.message).map e = List.ofFn P.message := by
    rw [List.map_ofFn]
    exact congrArg List.ofFn (funext (fun j : Fin 4 => by fin_cases j <;> rfl))
  change remapStep e S.step = P.step
  simp only [remapStep,MBQCDowngradePorts.step,hInput,cvqcPrivate14_remap_singleton_word,hWord,List.map_nil]

end MBQCQuantumGrid

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_MBQCVerifierCommands


set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic MBQCPadWord

namespace MBQCCopyLayout

def runtimeInput (L : MBQCCopyLayout) (choice : MBQCCopyChoice) (keys : List Key)
    (maskTape view : Str) (row col : ℕ) : Str :=
  tup [input (![L.rows,row,col,L.firstVertex,L.firstMask,L.firstRound] : Fin 6 → ℕ),
    tup (keys.map word),maskTape,view,[choice.isReal]]

end MBQCCopyLayout

/-- Emit the actual horizontal measurement instruction from the verifier's
transcript, private MBQC keys and the compiled mode of this vertex. -/
theorem mbqcHorizontalMessageView_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (L : MBQCCopyLayout) (choice : MBQCCopyChoice) (keys : List Key) (maskTape : Str)
      (V : ClassicalVerifier) (x tape : Str) (tr : List (Str × Str)) (row col : ℕ)
      (modes : List Str) (hModeIndex : MBQCCopyLayout.vertexIndex L.rows row col L.firstVertex < modes.length),
      modes[MBQCCopyLayout.vertexIndex L.rows row col L.firstVertex] = List.ofFn (choice.mode row col).bits →
      row < L.rows → col+1 < L.columns →
      L.firstVertex + L.columns * L.rows ≤ keys.length →
      (∀ r < L.rows, ∀ before < col, L.firstRound + brickworkHorizontalRound L.rows r before < tr.length) →
      f (tup [L.runtimeInput choice keys maskTape (V.view x tape tr) row col,tup modes]) =
        List.ofFn (phaseBits ((L.replay choice keys maskTape V x tr).horizontalMessage row col)) := by
  obtain ⟨working,hWorking,hw⟩ := mbqcHorizontalKeyView_polytime
  obtain ⟨initial,hInitial,hi⟩ := MBQCCopyLayout.initialKeyAt_polytime
  obtain ⟨mode,hMode,hm⟩ := MBQCCopyLayout.vertexFieldAt_polytime
  obtain ⟨mask,hMask,hr⟩ := MBQCCopyLayout.maskAt_polytime
  obtain ⟨command,hCommand,hc⟩ := mbqcHorizontalCommand_polytime
  choose outer hOuter hO using (fun j : Fin 2 => tupField_polytime j)
  choose field hField hF using (fun j : Fin 5 => tupField_polytime j)
  choose param hParam hP using (fun j : Fin 6 => tupField_polytime j)
  let live := outer 0
  let data (j : Fin 5) := field j ∘ live
  let number (j : Fin 6) := param j ∘ data 0
  have hData (j : Fin 5) : PolyTimeComputable (data j) := (hField j).comp (hOuter 0)
  have hNumber (j : Fin 6) : PolyTimeComputable (number j) := (hParam j).comp (hData 0)
  let succ := StringTransducers.rewriteBits [true] [] (fun b => [b])
  have hSucc : PolyTimeComputable succ := StringTransducers.rewriteBits_polytime ..
  let coordinate (col : Str → Str) (off : Fin 6) (w : Str) := tup [number 0 w,number 1 w,col w,number off w]
  have hCoordinate (col : Str → Str) (hCol : PolyTimeComputable col) (off : Fin 6) :
      PolyTimeComputable (coordinate col off) := by
    apply tuple_polytime [number 0,number 1,col,number off]
    intro g hg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl
    · exact hNumber 0
    · exact hNumber 1
    · exact hCol
    · exact hNumber off
  let ownMode (w : Str) := mode (tup [coordinate (number 2) 3 w,outer 1 w])
  let fresh (w : Str) := initial (tup [coordinate (succ ∘ number 2) 3 w,data 1 w])
  let coin (w : Str) := mask (tup [coordinate (number 2) 4 w,data 2 w])
  have hOwnMode : PolyTimeComputable ownMode := hMode.comp ((hCoordinate _ (hNumber 2) 3).tup2 (hOuter 1))
  have hFresh : PolyTimeComputable fresh := hInitial.comp ((hCoordinate _ (hSucc.comp (hNumber 2)) 3).tup2 (hData 1))
  have hCoin : PolyTimeComputable coin := hMask.comp ((hCoordinate _ (hNumber 2) 4).tup2 (hData 2))
  let close := StringTransducers.rewriteBits [] [false] (fun b => [b])
  have hClose : PolyTimeComputable close := StringTransducers.rewriteBits_polytime ..
  let packet (w : Str) := close (ownMode w ++ working (live w) ++ fresh w ++ coin w)
  have hPacket : PolyTimeComputable packet := hClose.comp
    (((hOwnMode.append (hWorking.comp (hOuter 0))).append hFresh).append hCoin)
  refine ⟨command ∘ packet,hCommand.comp hPacket,?_⟩
  intro L choice keys maskTape V x tape tr row col modes hModeIndex hModeEq hRow hCol hK hPast
  let B := L.replay choice keys maskTape V x tr
  let params : Fin 6 → ℕ := ![L.rows,row,col,L.firstVertex,L.firstMask,L.firstRound]
  let fields : Fin 5 → Str := ![input params,tup (keys.map word),maskTape,V.view x tape tr,[choice.isReal]]
  let v := L.runtimeInput choice keys maskTape (V.view x tape tr) row col
  let w := tup [v,tup modes]
  have hv : live w = v := hO 0 ![v,tup modes]
  have hModes : outer 1 w = tup modes := hO 1 ![v,tup modes]
  have hD (j : Fin 5) : data j w = fields j := by
    change field j (live w) = _
    rw [hv]
    exact hF j fields
  have hN (j : Fin 6) : number j w = unary (params j) := by
    change param j (data 0 w) = _
    rw [show data 0 w = input params from hD 0]
    exact hP j (fun i => unary (params i))
  have hn : coordinate (number 2) 3 w = input (![L.rows,row,col,L.firstVertex] : Fin 4 → ℕ) := by
    dsimp only [coordinate]
    rw [hN 0,hN 1,hN 2,hN 3]
    rfl
  have hm' : ownMode w = List.ofFn (choice.mode row col).bits := by
    change mode (tup [coordinate (number 2) 3 w,outer 1 w]) = _
    rw [hn,hModes,hm modes L.rows row col L.firstVertex hModeIndex,hModeEq]
  have hFresh' : fresh w = word (B.initial row (col+1)) := by
    have hs : (succ ∘ number 2) w = unary (col+1) := by
      change succ (number 2 w) = _
      rw [show number 2 w = unary col from hN 2]
      simp [succ,StringTransducers.rewriteBits,unary,List.replicate_succ]
    have hNew : coordinate (succ ∘ number 2) 3 w = input (![L.rows,row,col+1,L.firstVertex] : Fin 4 → ℕ) := by
      dsimp only [coordinate]
      rw [hN 0,hN 1,hs,hN 3]
      rfl
    have hI : MBQCCopyLayout.vertexIndex L.rows row (col+1) L.firstVertex < keys.length :=
      (MBQCCopyLayout.vertexIndex_lt hRow hCol).trans_le hK
    change initial (tup [coordinate (succ ∘ number 2) 3 w,data 1 w]) = _
    rw [hNew,show data 1 w = tup (keys.map word) from hD 1,hi _ _ _ _ _ hI]
    change word keys[_] = word (keys.getD _ (0,0))
    rw [List.getD_eq_getElem _ _ hI]
  have hCoin' : coin w = [B.mask row col] := by
    have hAt : coordinate (number 2) 4 w = input (![L.rows,row,col,L.firstMask] : Fin 4 → ℕ) := by
      dsimp only [coordinate]
      rw [hN 0,hN 1,hN 2,hN 4]
      rfl
    change mask (tup [coordinate (number 2) 4 w,data 2 w]) = _
    rw [hAt,show data 2 w = maskTape from hD 2,hr]
    rfl
  have hLeft : working v = word (B.horizontalKey row col) :=
    hw L choice keys maskTape V x tape tr row col hRow (by omega) hK hPast
  change command (packet w) = _
  dsimp only [packet]
  rw [hv,hLeft,hm',hFresh',hCoin']
  have hWord := mbqcHorizontalBits_word (choice.mode row col) (B.horizontalKey row col)
    (B.initial row (col+1)) (B.mask row col) false
  have hCloseEq (s : Str) : close s = s ++ [false] := by simp [close,StringTransducers.rewriteBits]
  rw [hCloseEq]
  change command (List.ofFn (choice.mode row col).bits ++ word (B.horizontalKey row col) ++
    word (B.initial row (col+1)) ++ [B.mask row col] ++ [false]) = _
  rw [List.append_assoc _ [B.mask row col] [false]]
  simp only [List.cons_append,List.nil_append]
  rw [← hWord,hc]
  rfl

/-- Compute the terminal two-bit downgrade command along with the retained
Pauli key, from the same view used for the horizontal instructions. -/
theorem mbqcDowngradeView_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (L : MBQCCopyLayout) (choice : MBQCCopyChoice) (keys : List Key) (maskTape : Str)
      (V : ClassicalVerifier) (x tape : Str) (tr : List (Str × Str)) (row : ℕ),
      0 < L.columns → row < L.rows → L.firstVertex + L.columns * L.rows ≤ keys.length →
      (∀ r < L.rows, ∀ past < L.columns-1, L.firstRound + brickworkHorizontalRound L.rows r past < tr.length) →
      let k := (L.replay choice keys maskTape V x tr).outputKey L.columns row
      f (L.runtimeInput choice keys maskTape (V.view x tape tr) row (L.columns-1)) =
        List.ofFn ((bitsEquivFin 2).symm ((ZMod.finEquiv 4).symm (downgradeCommand k.1 k.2))) ++
          [decide (k.1 = 1),decide (downgradePhase k.1 k.2 = 1)] := by
  obtain ⟨working,hWorking,hw⟩ := mbqcHorizontalKeyView_polytime
  obtain ⟨downgrade,hDowngrade,hd⟩ := mbqcDowngrade_polytime
  refine ⟨downgrade ∘ working,hDowngrade.comp hWorking,?_⟩
  intro L choice keys maskTape V x tape tr row hCols hRow hK hPast
  let B := L.replay choice keys maskTape V x tr
  let v := L.runtimeInput choice keys maskTape (V.view x tape tr) row (L.columns-1)
  change downgrade (working v) = _
  have hWork : working v = word (B.outputKey L.columns row) :=
    hw L choice keys maskTape V x tape tr row (L.columns-1) hRow (by omega) hK hPast
  rw [hWork,hd]

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_MBQCCopyDispatch


set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic MBQCPadWord

def MBQCCopyLayout.dispatchInput (L : MBQCCopyLayout) (choice : MBQCCopyChoice) (keys : List Key)
    (maskTape view : Str) (modes : List Str) : Str :=
  tup [input (![L.rows,L.columns,L.firstVertex,L.firstMask,L.firstRound] : Fin 5 → ℕ),
    tup (keys.map word),maskTape,view,[choice.isReal],tup modes]

def MBQCCopyReplay.edgeMessage (B : MBQCCopyReplay) : BrickworkEdge → Str
  | .vertical .. => []
  | .horizontal row col => List.ofFn (phaseBits (B.horizontalMessage row col))

/-- Dispatch the actual next message of a copy from the public round count
and the original verifier view. Its exact earlier-report bounds follow
from the ordered graph schedule. -/
theorem mbqcCopyNext_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (L : MBQCCopyLayout) (choice : MBQCCopyChoice) (keys : List Key) (maskTape : Str)
      (V : ClassicalVerifier) (x tape : Str) (tr : List (Str × Str)) (modes : List Str) (e : BrickworkEdge),
      L.firstRound ≤ tr.length →
      (brickworkEdges L.rows L.columns)[tr.length-L.firstRound]? = some e →
      L.firstVertex + L.columns*L.rows ≤ keys.length →
      (∀ r < L.rows, ∀ c : ℕ, c+1 < L.columns →
        ∃ h : MBQCCopyLayout.vertexIndex L.rows r c L.firstVertex < modes.length,
          modes[MBQCCopyLayout.vertexIndex L.rows r c L.firstVertex] = List.ofFn (choice.mode r c).bits) →
      f (L.dispatchInput choice keys maskTape (V.view x tape tr) modes) =
        (L.replay choice keys maskTape V x tr).edgeMessage e := by
  obtain ⟨count,hCount,hct⟩ := verifierTranscriptLength_polytime
  obtain ⟨sub,hSub,hs⟩ := UnaryTupleArithmetic.sub (argument (0 : Fin 2)) (argument 1)
  obtain ⟨edge,hEdge,he⟩ := brickworkEdgeAt_polytime
  obtain ⟨emit,hEmit,hv⟩ := mbqcHorizontalMessageView_polytime
  obtain ⟨lookup,hLookup,hl⟩ := unaryTupleLookup_polytime
  choose field hField hF using (fun j : Fin 6 => tupField_polytime j)
  choose config hConfig hC using (fun j : Fin 5 => tupField_polytime j)
  choose site hSite hS using (fun j : Fin 3 => tupField_polytime j)
  let number (j : Fin 5) := config j ∘ field 0
  have hNumber (j : Fin 5) : PolyTimeComputable (number j) := (hConfig j).comp (hField 0)
  let round (w : Str) := sub (tup [count (field 3 w),number 4 w])
  have hRound : PolyTimeComputable round := hSub.comp ((hCount.comp (hField 3)).tup2 (hNumber 4))
  let params (w : Str) := tup [number 0 w,number 1 w,round w]
  have hParams : PolyTimeComputable params := by
    apply tuple_polytime [number 0,number 1,round]
    intro g hg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl
    · exact hNumber 0
    · exact hNumber 1
    · exact hRound
  let piece (j : Fin 3) := site j ∘ edge ∘ params
  have hPiece (j : Fin 3) : PolyTimeComputable (piece j) := (hSite j).comp (hEdge.comp hParams)
  let coordinate (w : Str) := tup [number 0 w,piece 1 w,piece 2 w,number 2 w,number 3 w,number 4 w]
  have hCoordinate : PolyTimeComputable coordinate := by
    apply tuple_polytime [number 0,piece 1,piece 2,number 2,number 3,number 4]
    intro g hg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hNumber 0
    · exact hPiece 1
    · exact hPiece 2
    · exact hNumber 2
    · exact hNumber 3
    · exact hNumber 4
  let live (w : Str) := tup [coordinate w,field 1 w,field 2 w,field 3 w,field 4 w]
  have hLive : PolyTimeComputable live := by
    apply tuple_polytime [coordinate,field 1,field 2,field 3,field 4]
    intro g hg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl
    · exact hCoordinate
    · exact hField 1
    · exact hField 2
    · exact hField 3
    · exact hField 4
  let command (w : Str) := emit (tup [live w,field 5 w])
  have hCommand : PolyTimeComputable command := hEmit.comp (hLive.tup2 (hField 5))
  let options (w : Str) := selfDelim [] ++ selfDelim (command w)
  have hOptions : PolyTimeComputable options := (StringTransducers.prepend_polytime _).comp
    (StringTransducers.selfDelim_polytime.comp hCommand)
  let chooseEdge := StringTransducers.rewriteBits [] [] (fun b => if b then [true] else [])
  have hChooseEdge : PolyTimeComputable chooseEdge := StringTransducers.rewriteBits_polytime ..
  refine ⟨fun w => lookup (tup [chooseEdge (piece 0 w),options w]),
    hLookup.comp ((hChooseEdge.comp (hPiece 0)).tup2 hOptions),?_⟩
  intro L choice keys maskTape V x tape tr modes e hStart hAt hK hModes
  let B := L.replay choice keys maskTape V x tr
  let a : Fin 5 → ℕ := ![L.rows,L.columns,L.firstVertex,L.firstMask,L.firstRound]
  let f : Fin 6 → Str := ![input a,tup (keys.map word),maskTape,V.view x tape tr,[choice.isReal],tup modes]
  let w := tup (List.ofFn f)
  let i := tr.length-L.firstRound
  have hF' (j : Fin 6) : field j w = f j := hF j f
  have hN (j : Fin 5) : number j w = unary (a j) := by
    change config j (field 0 w) = _
    rw [show field 0 w = input a from hF' 0]
    exact hC j (fun k => unary (a k))
  have hRoundEq : round w = unary i := by
    change sub (tup [count (field 3 w),number 4 w]) = _
    rw [show field 3 w = V.view x tape tr from hF' 3,hct V x tape tr,hN 4]
    exact hs ![tr.length,L.firstRound]
  have hParamsEq : params w = tup [unary L.rows,unary L.columns,unary i] := by
    dsimp only [params]
    rw [hN 0,hN 1,hRoundEq]
    rfl
  obtain ⟨hi,hiEq⟩ := List.getElem?_eq_some_iff.mp hAt
  have hEdgeEq : edge (params w) = e.encode := by
    rw [hParamsEq,he _ _ _ hi,hiEq]
  have hPieceEq (j : Fin 3) : piece j w = site j e.encode := by
    change site j (edge (params w)) = _
    rw [hEdgeEq]
  have hFits : e.inGrid L.rows L.columns := by
    apply brickworkEdges_inGrid
    rw [← hiEq]
    exact List.getElem_mem hi
  have hOptionsEq : options w = tup [[],command w] := by simp [options,tup]
  change lookup (tup [chooseEdge (piece 0 w),options w]) = B.edgeMessage e
  rw [hOptionsEq,hPieceEq]
  cases e with
  | vertical r c =>
    rw [show site 0 (BrickworkEdge.vertical r c).encode = [false] from hS 0 ![[false],unary r,unary c]]
    change lookup (tup [unary 0,tup [[],command w]]) = []
    exact hl _ 0 (by change 0 < 2; decide)
  | horizontal r c =>
    rw [show site 0 (BrickworkEdge.horizontal r c).encode = [true] from hS 0 ![[true],unary r,unary c]]
    change lookup (tup [unary 1,tup [[],command w]]) = _
    rw [hl _ 1 (by change 1 < 2; decide)]
    have hCoord : coordinate w = input (![L.rows,r,c,L.firstVertex,L.firstMask,L.firstRound] : Fin 6 → ℕ) := by
      dsimp only [coordinate]
      rw [hN 0,hN 2,hN 3,hN 4,hPieceEq 1,hPieceEq 2]
      rw [show site 1 (BrickworkEdge.horizontal r c).encode = unary r from hS 1 ![[true],unary r,unary c],
        show site 2 (BrickworkEdge.horizontal r c).encode = unary c from hS 2 ![[true],unary r,unary c]]
      rfl
    have hLiveEq : live w = L.runtimeInput choice keys maskTape (V.view x tape tr) r c := by
      dsimp only [live]
      rw [hCoord,hF' 1,hF' 2,hF' 3,hF' 4]
      rfl
    have hPast (j : ℕ) (hj : j < L.rows) (p : ℕ) (hp : p < c) :
        L.firstRound + brickworkHorizontalRound L.rows j p < tr.length := by
      have hPrev := brickworkHorizontalRound_before hj hp
      have hHere : i = brickworkHorizontalRound L.rows r c := brickworkHorizontalRound_of_index hFits.1 hFits.2.2.2 hAt
      unfold brickworkHorizontalRound at hHere
      dsimp only [i] at hHere
      omega
    obtain ⟨hI,hModeEq⟩ := hModes r hFits.1 c hFits.2.2.2
    change emit (tup [live w,field 5 w]) = _
    rw [hLiveEq,show field 5 w = tup modes from hF' 5,hv L choice keys maskTape V x tape tr r c modes hI
      hModeEq hFits.1 hFits.2.2.2 hK hPast]
    rfl

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_MBQCCopyRoundIndex


set_option autoImplicit false

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic

/-- Locate a round in a sequence of public copy lengths. Zero-round
copies are skipped. The index past all copies is their number. -/
def mbqcCopyAtRound : List ℕ → ℕ → ℕ × ℕ
  | [],round => (0,round)
  | size :: rest,round =>
    if round < size then (0,round)
    else let p := mbqcCopyAtRound rest (round-size); (p.1+1,p.2)

private theorem cvqcPrivate17_mbqcCopyAtRound_first (sizes : List ℕ) (r : ℕ) :
    (mbqcCopyAtRound sizes r).1 =
      ((List.range sizes.length).filter (fun j => decide ((sizes.take (j+1)).sum ≤ r))).length := by
  induction sizes generalizing r with
  | nil => rfl
  | cons n ns ih =>
    by_cases h : r < n
    · rw [mbqcCopyAtRound,if_pos h]
      have hEmpty : ((List.range (n::ns).length).filter (fun j => decide (((n::ns).take (j+1)).sum ≤ r))) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro j _ hVote
        have hLe := of_decide_eq_true hVote
        change n+(ns.take j).sum ≤ r at hLe
        omega
      rw [hEmpty]
      rfl
    · rw [mbqcCopyAtRound,if_neg h]
      rw [List.length_cons,List.range_succ_eq_map]
      have hZero : decide (((n::ns).take (0+1)).sum ≤ r) = true := decide_eq_true (Nat.le_of_not_gt h)
      simp only [List.filter_cons,hZero,if_true,List.length_cons,List.filter_map,List.length_map]
      rw [ih]
      apply congrArg (fun l : List ℕ => l.length+1)
      apply List.filter_congr
      intro j _
      change decide ((ns.take (j+1)).sum ≤ r-n) = decide (n+(ns.take (j+1)).sum ≤ r)
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      omega

theorem mbqcCopyAtRound_offset (sizes : List ℕ) (r : ℕ) :
    (mbqcCopyAtRound sizes r).2 = r-(sizes.take (mbqcCopyAtRound sizes r).1).sum := by
  induction sizes generalizing r with
  | nil => simp [mbqcCopyAtRound]
  | cons n ns ih =>
    by_cases h : r < n
    · simp [mbqcCopyAtRound,h]
    · simp only [mbqcCopyAtRound,if_neg h,List.take_succ_cons,List.sum_cons,ih]
      omega

theorem mbqcCopyAtRound_prefix_le (sizes : List ℕ) (r : ℕ) :
    (sizes.take (mbqcCopyAtRound sizes r).1).sum ≤ r := by
  induction sizes generalizing r with
  | nil => simp [mbqcCopyAtRound]
  | cons n ns ih =>
    by_cases h : r < n
    · simp [mbqcCopyAtRound,h]
    · simp only [mbqcCopyAtRound,if_neg h,List.take_succ_cons,List.sum_cons]
      have hb := ih (r-n)
      omega

theorem mbqcCopyAtRound_within {sizes : List ℕ} {r : ℕ} (h : r < sizes.sum) :
    ∃ i : Fin sizes.length, (mbqcCopyAtRound sizes r).1 = i.val ∧ (mbqcCopyAtRound sizes r).2 < sizes[i] := by
  induction sizes generalizing r with
  | nil => simp at h
  | cons n ns ih =>
    by_cases hn : r < n
    · exact ⟨0,by simp [mbqcCopyAtRound,hn],by simp [mbqcCopyAtRound,hn]⟩
    · have hr : r-n < ns.sum := by simp only [List.sum_cons] at h; omega
      obtain ⟨i,hi,hl⟩ := ih hr
      refine ⟨i.succ,?_⟩
      simp only [mbqcCopyAtRound,if_neg hn,Fin.val_succ,hi]
      exact ⟨trivial,hl⟩

private theorem cvqcPrivate17_countCopyFields_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ xs : List Str, f (tup xs) = unary xs.length := by
  let one := StringTransducers.rewriteBits [true] [] (fun _ => [])
  have hOne : PolyTimeComputable one := StringTransducers.rewriteBits_polytime ..
  obtain ⟨f,hf,h⟩ := StackMachineComposition.TupleMap.map_polytime hOne
  refine ⟨f,hf,?_⟩
  intro xs
  rw [h]
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [one,StringTransducers.rewriteBits,ih,unary,List.replicate_succ]

private theorem cvqcPrivate17_completedCopies_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (sizes : List ℕ) (r : ℕ), f (tup [tup (sizes.map unary),unary r]) = unary (mbqcCopyAtRound sizes r).1 := by
  obtain ⟨take,hTake,ht⟩ := tuplePrefix_polytime
  obtain ⟨count,hCount,hc⟩ := cvqcPrivate17_countCopyFields_polytime
  obtain ⟨test,hTest,hs⟩ := ifLt (argument (0 : Fin 2)) (argument 1) (constant 0) (constant 1)
  choose field hField hF using (fun j : Fin 2 => tupField_polytime j)
  let sizes := field 0 ∘ field 0
  let elapsed := field 1 ∘ field 0
  let succ := StringTransducers.rewriteBits [true] [] (fun b => [b])
  have hSucc : PolyTimeComputable succ := StringTransducers.rewriteBits_polytime ..
  let subtotal (w : Str) := StringTransducers.unpackTuple (take (tup [sizes w,succ (field 1 w)]))
  have hSubtotal : PolyTimeComputable subtotal := StringTransducers.unpackTuple_polytime.comp
    (hTake.comp (((hField 0).comp (hField 0)).tup2 (hSucc.comp (hField 1))))
  let finished (w : Str) := test (tup [elapsed w,subtotal w])
  have hDone : PolyTimeComputable finished := hTest.comp (((hField 1).comp (hField 0)).tup2 hSubtotal)
  obtain ⟨emit,hEmit,he⟩ := NativeTemplateStream.indexedRows_polytime hDone
  have hId : PolyTimeComputable (id : Str → Str) := by
    have heq : StringTransducers.rewriteBits [] [] (fun b => [b]) = id := by
      funext w
      simp [StringTransducers.rewriteBits]
    exact heq ▸ StringTransducers.rewriteBits_polytime ..
  refine ⟨fun w => emit (tup [w,count (field 0 w)]),hEmit.comp (hId.tup2 (hCount.comp (hField 0))),?_⟩
  intro ns r
  let words := ns.map unary
  let header := tup [tup words,unary r]
  have hSum (ns : List ℕ) : StringTransducers.unpackTuple (tup (ns.map unary)) = unary ns.sum := by
    rw [StringTransducers.unpackTuple_tup]
    induction ns with
    | nil => rfl
    | cons n ns ih =>
      rw [List.map_cons,List.flatten_cons,List.sum_cons,ih]
      exact (List.replicate_add n ns.sum true).symm
  have hRow (i : ℕ) (hi : i < ns.length) : finished (tup [header,unary i]) =
      if (ns.take (i+1)).sum ≤ r then [true] else [] := by
    let w := tup [header,unary i]
    have hHd : field 0 w = header := hF 0 ![header,unary i]
    have hI : field 1 w = unary i := hF 1 ![header,unary i]
    have hR : elapsed w = unary r := by
      change field 1 (field 0 w) = _
      rw [hHd]
      exact hF 1 ![tup words,unary r]
    have hSizes : sizes w = tup words := by
      change field 0 (field 0 w) = _
      rw [hHd]
      exact hF 0 ![tup words,unary r]
    have hNext : succ (field 1 w) = unary (i+1) := by rw [hI]; simp [succ,StringTransducers.rewriteBits,unary,List.replicate_succ]
    have hSub : subtotal w = unary (ns.take (i+1)).sum := by
      dsimp only [subtotal]
      rw [hSizes,hNext,ht _ _ (by simpa only [words,List.length_map] using Nat.succ_le_of_lt hi)]
      change StringTransducers.unpackTuple (tup ((ns.map unary).take (i+1))) = _
      rw [← List.map_take,hSum]
    change test (tup [elapsed w,subtotal w]) = _
    rw [hR,hSub,show test (tup [unary r,unary (ns.take (i+1)).sum]) =
      unary (if r < (ns.take (i+1)).sum then 0 else 1) from hs ![r,(ns.take (i+1)).sum]]
    by_cases h : (ns.take (i+1)).sum ≤ r <;> simp [h,unary,show r < (ns.take (i+1)).sum ↔ ¬ (ns.take (i+1)).sum ≤ r by omega]
  change emit (tup [header,count (field 0 header)]) = _
  rw [show field 0 header = tup words from hF 0 ![tup words,unary r],hc,show words.length = ns.length by simp [words],he,
    cvqcPrivate17_mbqcCopyAtRound_first]
  rw [List.flatMap_congr (fun i hi => hRow i (List.mem_range.mp hi))]
  induction List.range ns.length with
  | nil => rfl
  | cons i is ih => by_cases h : (ns.take (i+1)).sum ≤ r <;> simp [unary,List.replicate_succ,h,ih]

/-- Read the active copy and its local offset from the absolute round. -/
theorem mbqcCopyAtRound_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (sizes : List ℕ) (r : ℕ), f (tup [tup (sizes.map unary),unary r]) =
      tup [unary (mbqcCopyAtRound sizes r).1,unary (mbqcCopyAtRound sizes r).2] := by
  obtain ⟨completed,hCompleted,hc⟩ := cvqcPrivate17_completedCopies_polytime
  obtain ⟨take,hTake,ht⟩ := tuplePrefix_polytime
  obtain ⟨subtract,hSubtract,hs⟩ := sub (argument (0 : Fin 2)) (argument 1)
  choose field hField hF using (fun j : Fin 2 => tupField_polytime j)
  let sum (w : Str) := StringTransducers.unpackTuple (take (tup [field 0 w,completed w]))
  have hSum : PolyTimeComputable sum := StringTransducers.unpackTuple_polytime.comp
    (hTake.comp ((hField 0).tup2 hCompleted))
  let localRound (w : Str) := subtract (tup [field 1 w,sum w])
  have hLocal : PolyTimeComputable localRound := hSubtract.comp ((hField 1).tup2 hSum)
  refine ⟨fun w => tup [completed w,localRound w],hCompleted.tup2 hLocal,?_⟩
  intro sizes r
  let w := tup [tup (sizes.map unary),unary r]
  let i := (mbqcCopyAtRound sizes r).1
  have h₀ : field 0 w = tup (sizes.map unary) := hF 0 ![tup (sizes.map unary),unary r]
  have h₁ : field 1 w = unary r := hF 1 ![tup (sizes.map unary),unary r]
  have hI : completed w = unary i := hc sizes r
  have hi : i ≤ (sizes.map unary).length := by
    rw [List.length_map,show i = _ from cvqcPrivate17_mbqcCopyAtRound_first sizes r]
    simpa only [List.length_range] using (List.length_filter_le (fun j => decide ((sizes.take (j+1)).sum ≤ r))
      (List.range sizes.length))
  have hUnary (xs : List ℕ) : StringTransducers.unpackTuple (tup (xs.map unary)) = unary xs.sum := by
    rw [StringTransducers.unpackTuple_tup]
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      rw [List.map_cons,List.flatten_cons,List.sum_cons,ih]
      exact (List.replicate_add x xs.sum true).symm
  have hSumEq : sum w = unary (sizes.take i).sum := by
    dsimp only [sum]
    rw [h₀,hI,ht _ _ hi,← List.map_take,hUnary]
  have hLocalEq : localRound w = unary (mbqcCopyAtRound sizes r).2 := by
    dsimp only [localRound]
    rw [h₁,hSumEq,mbqcCopyAtRound_offset]
    exact hs ![r,(sizes.take i).sum]
  change tup [completed w,localRound w] = _
  rw [hI,hLocalEq]

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_MBQCNativeScheduleEncoding


set_option autoImplicit false

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval NativeRoundSerializer UnaryTupleArithmetic

private def cvqcPrivate18_args (rows cols : ℕ) (edge : BrickworkEdge) : Fin 4 → ℕ :=
  ![rows,cols,edge.left.1,edge.left.2]

private def cvqcPrivate18_current (a : Fin 4 → ℕ) : ℕ := a 2 + a 0*a 3

private def cvqcPrivate18_right (a : Fin 4 → ℕ) : ℕ := a 2 + a 0*(a 3+1)

private def cvqcPrivate18_work (j : ℕ) (a : Fin 4 → ℕ) : ℕ := a 1*a 0 + (j+7*cvqcPrivate18_current a)

private theorem cvqcPrivate18_current_program : HasProgram cvqcPrivate18_current := add (argument 2) (mul (argument 0) (argument 3))

private theorem cvqcPrivate18_right_program : HasProgram cvqcPrivate18_right := add (argument 2) (mul (argument 0) (add (argument 3) (constant 1)))

private theorem cvqcPrivate18_work_program (j : ℕ) : HasProgram (cvqcPrivate18_work j) :=
  add (mul (argument 1) (argument 0)) (add (constant j) (mul (constant 7) cvqcPrivate18_current_program))

private def cvqcPrivate18_dataKind (e : BrickworkEdge) : Bool :=
  match e with
  | .vertical .. => false
  | .horizontal .. => true

private def cvqcPrivate18_VSpec := { p : ℕ × ℕ × ℕ × ℕ // (BrickworkEdge.vertical p.2.2.1 p.2.2.2).inGrid p.1 p.2.1 }

private def cvqcPrivate18_HSpec := { p : ℕ × ℕ × ℕ × ℕ // (BrickworkEdge.horizontal p.2.2.1 p.2.2.2).inGrid p.1 p.2.1 }

private def cvqcPrivate18_vPlace (d : cvqcPrivate18_VSpec) : Fin 2 ↪ Fin (MBQCQuantumGrid.width d.val.1 d.val.2.1) :=
  let grid := MBQCQuantumGrid.affine d.val.1 d.val.2.1
  let hr : d.val.2.2.1 < d.val.1 := d.property.1
  let hc : d.val.2.2.2 < d.val.2.1 := d.property.2.1
  let hb : d.val.2.2.1+1 < d.val.1 := d.property.2.2.1
  mbqcVerticalPlacement (grid.data (⟨d.val.2.2.1,hr⟩,⟨d.val.2.2.2,hc⟩))
    (grid.data (⟨d.val.2.2.1+1,hb⟩,⟨d.val.2.2.2,hc⟩)) (by
      intro h
      have h' := congrArg (fun q => q.1.val) (grid.data.injective h)
      change d.val.2.2.1 = d.val.2.2.1+1 at h'
      omega)

private def cvqcPrivate18_hPorts (d : cvqcPrivate18_HSpec) : MBQCHorizontalPorts (MBQCQuantumGrid.width d.val.1 d.val.2.1) :=
  let grid := MBQCQuantumGrid.affine d.val.1 d.val.2.1
  grid.horizontalPorts ⟨d.val.2.2.1,d.property.1⟩ ⟨d.val.2.2.2,d.property.2.1⟩
    ⟨d.val.2.2.2+1,d.property.2.2.2⟩ (by
      intro h
      have h' := congrArg Fin.val h
      change d.val.2.2.2 = d.val.2.2.2+1 at h'
      omega)

private theorem cvqcPrivate18_affineVerticalWires_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (d : cvqcPrivate18_VSpec), f (input (cvqcPrivate18_args d.val.1 d.val.2.1 (.vertical d.val.2.2.1 d.val.2.2.2))) =
      wireList (List.ofFn (cvqcPrivate18_vPlace d)) := by
  let spec (d : cvqcPrivate18_VSpec) := cvqcPrivate18_args d.val.1 d.val.2.1 (.vertical d.val.2.2.1 d.val.2.2.2)
  let value : Fin 2 → (Fin 4 → ℕ) → ℕ := ![cvqcPrivate18_current,fun a => cvqcPrivate18_current a + 1]
  have hP (j : Fin 2) : HasProgram (value j) := by
    fin_cases j
    · exact cvqcPrivate18_current_program
    · exact add cvqcPrivate18_current_program (constant 1)
  have hAt (d : cvqcPrivate18_VSpec) (j : Fin 2) : value j (spec d) = (cvqcPrivate18_vPlace d j).val := by
    fin_cases j
    · rfl
    · change d.val.2.2.1+d.val.1*d.val.2.2.2+1 = d.val.2.2.1+1+d.val.1*d.val.2.2.2
      omega
  exact NativeTemplateStream.wireList_polytime spec cvqcPrivate18_vPlace value hP hAt

private theorem cvqcPrivate18_affineHorizontalWires_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (d : cvqcPrivate18_HSpec), f (input (cvqcPrivate18_args d.val.1 d.val.2.1 (.horizontal d.val.2.2.1 d.val.2.2.2))) =
      wireList (List.ofFn (cvqcPrivate18_hPorts d).placement) := by
  let spec (d : cvqcPrivate18_HSpec) := cvqcPrivate18_args d.val.1 d.val.2.1 (.horizontal d.val.2.2.1 d.val.2.2.2)
  let value : Fin 9 → (Fin 4 → ℕ) → ℕ := ![cvqcPrivate18_current,cvqcPrivate18_right,cvqcPrivate18_work 6,cvqcPrivate18_work 0,cvqcPrivate18_work 1,cvqcPrivate18_work 2,cvqcPrivate18_work 3,cvqcPrivate18_work 4,cvqcPrivate18_work 5]
  have hP (j : Fin 9) : HasProgram (value j) := by
    fin_cases j
    · exact cvqcPrivate18_current_program
    · exact cvqcPrivate18_right_program
    all_goals apply cvqcPrivate18_work_program
  have hAt (d : cvqcPrivate18_HSpec) (j : Fin 9) : value j (spec d) = ((cvqcPrivate18_hPorts d).placement j).val := by
    fin_cases j <;> rfl
  exact NativeTemplateStream.wireList_polytime spec (fun d => (cvqcPrivate18_hPorts d).placement) value hP hAt

private theorem cvqcPrivate18_constant_word (w : Str) : PolyTimeComputable (fun _ : Str => w) := by
  have hEq : StringTransducers.rewriteBits w [] (fun _ => []) = (fun _ : Str => w) := by
    funext s
    simp [StringTransducers.rewriteBits]
  exact hEq ▸ StringTransducers.rewriteBits_polytime ..

/-- Generate one exact honest round from its public coordinates and kind. -/
theorem affineMBQCEdgeStep_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (rows cols : ℕ) (edge : BrickworkEdge) (h : edge.inGrid rows cols),
      f (tup [input (cvqcPrivate18_args rows cols edge),unary (cvqcPrivate18_dataKind edge).toNat]) =
        roundCode ((MBQCQuantumGrid.affine rows cols).edgeStep edge h) := by
  obtain ⟨mapV,hV,hv⟩ := cvqcPrivate18_affineVerticalWires_polytime
  obtain ⟨mapH,hH,hh⟩ := cvqcPrivate18_affineHorizontalWires_polytime
  obtain ⟨remap,hRemap,hr⟩ := remapRoundCode_polytime
  obtain ⟨lookup,hLookup,hl⟩ := unaryTupleLookup_polytime
  choose field hField hf using (fun j : Fin 2 => tupField_polytime j)
  let vCode := roundCode (mbqcVerticalRound 0 1 (by decide : (0 : Fin 2) ≠ 1))
  let hCode := roundCode MBQCHorizontalPorts.standard.step
  let vert (w : Str) := remap (tup [mapV (field 0 w),vCode])
  let horiz (w : Str) := remap (tup [mapH (field 0 w),hCode])
  have hVert : PolyTimeComputable vert := hRemap.comp ((hV.comp (hField 0)).tup2 (cvqcPrivate18_constant_word vCode))
  have hHoriz : PolyTimeComputable horiz := hRemap.comp ((hH.comp (hField 0)).tup2 (cvqcPrivate18_constant_word hCode))
  refine ⟨fun w => lookup (tup [field 1 w,tup [vert w,horiz w]]),
    hLookup.comp ((hField 1).tup2 (hVert.tup2 hHoriz)),?_⟩
  intro rows cols edge hFits
  let a := input (cvqcPrivate18_args rows cols edge)
  let k := unary (cvqcPrivate18_dataKind edge).toNat
  let w := tup [a,k]
  have h₀ : field 0 w = a := hf 0 ![a,k]
  have h₁ : field 1 w = k := hf 1 ![a,k]
  change lookup (tup [field 1 w,tup [vert w,horiz w]]) = _
  rw [h₁]
  cases edge with
  | vertical r c =>
    let d : cvqcPrivate18_VSpec := ⟨(rows,cols,r,c),hFits⟩
    rw [show k = unary 0 from rfl,hl _ 0 (by change 0 < 2; decide)]
    change remap (tup [mapV (field 0 w),vCode]) = _
    rw [h₀,show mapV a = wireList (List.ofFn (cvqcPrivate18_vPlace d)) from hv d,hr]
    unfold cvqcPrivate18_vPlace
    rw [mbqcVerticalRound_placement]
    rfl
  | horizontal r c =>
    let d : cvqcPrivate18_HSpec := ⟨(rows,cols,r,c),hFits⟩
    rw [show k = unary 1 from rfl,hl _ 1 (by change 1 < 2; decide)]
    change remap (tup [mapH (field 0 w),hCode]) = _
    rw [h₀,show mapH a = wireList (List.ofFn (cvqcPrivate18_hPorts d).placement) from hh d,hr,MBQCHorizontalPorts.placement_step]
    rfl

theorem affineMBQCWidth_program : HasProgram (fun a : Fin 2 → ℕ => MBQCQuantumGrid.width (a 0) (a 1)) :=
  let area := mul (argument (1 : Fin 2)) (argument 0)
  add area (mul area (constant 7))

/-- Emit the entire native edge sweep from the public dimensions alone.
The same program and physical schedule handle real and trap copies. -/
theorem affineMBQCSchedule_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (rows cols : ℕ), f (tup [unary rows,unary cols]) =
      tup ((MBQCQuantumGrid.affine rows cols).schedule.map roundCode) := by
  obtain ⟨edgeList,hEdgeList,he⟩ := brickworkEdgesWord_polytime
  obtain ⟨compile,hCompile,hc⟩ := affineMBQCEdgeStep_polytime
  obtain ⟨share,hShare,hs⟩ := TupleSharedHeader.prependHeader_polytime
  choose outer hOuter hO using (fun j : Fin 2 => tupField_polytime j)
  choose field hField hF using (fun j : Fin 3 => tupField_polytime j)
  let dims (j : Fin 2) := outer j ∘ outer 0
  let record (j : Fin 3) := field j ∘ outer 1
  have hDims (j : Fin 2) : PolyTimeComputable (dims j) := (hOuter j).comp (hOuter 0)
  have hRecord (j : Fin 3) : PolyTimeComputable (record j) := (hField j).comp (hOuter 1)
  let kind := StringTransducers.rewriteBits [] [] (fun b => if b then [true] else [])
  have hKind : PolyTimeComputable kind := StringTransducers.rewriteBits_polytime ..
  let address (w : Str) := tup [dims 0 w,dims 1 w,record 1 w,record 2 w]
  have hAddress : PolyTimeComputable address := by
    apply tuple_polytime [dims 0,dims 1,record 1,record 2]
    intro g hg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl
    · exact hDims 0
    · exact hDims 1
    · exact hRecord 1
    · exact hRecord 2
  let job (w : Str) := selfDelim (compile (tup [address w,kind (record 0 w)]))
  have hJob : PolyTimeComputable job := StringTransducers.selfDelim_polytime.comp
    (hCompile.comp (hAddress.tup2 (hKind.comp (hRecord 0))))
  obtain ⟨run,hRun,hr⟩ := StackMachineComposition.TupleMap.map_polytime hJob
  let prepare (w : Str) := selfDelim w ++ edgeList w
  have hPrepare : PolyTimeComputable prepare := StringTransducers.selfDelim_polytime.append hEdgeList
  refine ⟨run ∘ share ∘ prepare,hRun.comp (hShare.comp hPrepare),?_⟩
  intro rows cols
  let header := tup [unary rows,unary cols]
  let edges := brickworkEdges rows cols
  have hStep (e : BrickworkEdge) (hFit : e.inGrid rows cols) : job (tup [header,e.encode]) =
      selfDelim (roundCode ((MBQCQuantumGrid.affine rows cols).edgeStep e hFit)) := by
    let w := tup [header,e.encode]
    have hHead : outer 0 w = header := hO 0 ![header,e.encode]
    have hEdge : outer 1 w = e.encode := hO 1 ![header,e.encode]
    have hRows : dims 0 w = unary rows := by
      change outer 0 (outer 0 w) = _
      rw [hHead]
      exact hO 0 ![unary rows,unary cols]
    have hCols : dims 1 w = unary cols := by
      change outer 1 (outer 0 w) = _
      rw [hHead]
      exact hO 1 ![unary rows,unary cols]
    have hRecordEq (j : Fin 3) : record j w = (![[(cvqcPrivate18_dataKind e)],unary e.left.1,unary e.left.2] : Fin 3 → Str) j := by
      change field j (outer 1 w) = _
      rw [hEdge]
      cases e with
      | vertical r c => exact hF j ![[false],unary r,unary c]
      | horizontal r c => exact hF j ![[true],unary r,unary c]
    have hKindEq : kind [cvqcPrivate18_dataKind e] = unary (cvqcPrivate18_dataKind e).toNat := by
      cases e <;> rfl
    change selfDelim (compile (tup [tup [dims 0 w,dims 1 w,record 1 w,record 2 w],kind (record 0 w)])) = _
    rw [hRows,hCols,hRecordEq 0,hRecordEq 1,hRecordEq 2]
    change selfDelim (compile (tup [input (cvqcPrivate18_args rows cols e),kind [cvqcPrivate18_dataKind e]])) = _
    rw [hKindEq,hc _ _ _ hFit]
  change run (share (selfDelim header ++ edgeList header)) = _
  rw [show edgeList header = tup (edges.map BrickworkEdge.encode) from he rows cols,hs,hr]
  simp only [List.flatMap_map,List.map_map,Function.comp_def]
  change (edges.flatMap fun e => job (tup [header,e.encode])) = _
  calc
    _ = edges.attach.flatMap (fun e => job (tup [header,e.val.encode])) := by
      conv_lhs => rw [← List.attach_map_subtype_val edges,List.flatMap_map]
    _ = _ := by
      simp only [MBQCQuantumGrid.schedule,tup,List.map_map,List.flatMap_map]
      exact List.flatMap_congr (fun e _ => hStep e.val (brickworkEdges_inGrid rows cols e.property))

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_MBQCSweepDispatch


set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic MBQCPadWord

structure MBQCVerifierCopy where
  layout : MBQCCopyLayout
  choice : MBQCCopyChoice

namespace MBQCVerifierCopy

def parameters (c : MBQCVerifierCopy) : Str := input
  (![c.layout.rows,c.layout.columns,c.layout.firstVertex,c.layout.firstMask,c.layout.firstRound] : Fin 5 → ℕ)

def code (c : MBQCVerifierCopy) : Str := tup [c.parameters,[c.choice.isReal]]

def rounds (c : MBQCVerifierCopy) : ℕ := (brickworkEdges c.layout.rows c.layout.columns).length

theorem orderedRounds_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ plans : List MBQCVerifierCopy, f (tup (plans.map code)) = tup ((plans.map rounds).map unary) := by
  obtain ⟨count,hCount,hc⟩ := brickworkEdgeCount_program
  obtain ⟨config,hConfig,hc₀⟩ := tupField_polytime (0 : Fin 2)
  choose field hField hF using (fun j : Fin 5 => tupField_polytime j)
  let dims (w : Str) := tup [field 0 (config w),field 1 (config w)]
  have hDims : PolyTimeComputable dims := ((hField 0).comp hConfig).tup2 ((hField 1).comp hConfig)
  let row := selfDelim ∘ count ∘ dims
  have hRow : PolyTimeComputable row := StringTransducers.selfDelim_polytime.comp (hCount.comp hDims)
  obtain ⟨f,hf,hs⟩ := StackMachineComposition.TupleMap.map_polytime hRow
  refine ⟨f,hf,fun plans => ?_⟩
  rw [hs,List.flatMap_map]
  have hCode (p : MBQCVerifierCopy) : row p.code = selfDelim (unary p.rounds) := by
    let a : Fin 5 → ℕ := ![p.layout.rows,p.layout.columns,p.layout.firstVertex,p.layout.firstMask,p.layout.firstRound]
    have hP : config p.code = input a := hc₀ ![p.parameters,[p.choice.isReal]]
    have hA (i : Fin 5) : field i (input a) = unary (a i) := hF i (fun j => unary (a j))
    change selfDelim (count (tup [field 0 (config p.code),field 1 (config p.code)])) = _
    rw [hP,hA 0,hA 1]
    exact congrArg selfDelim (hc ![p.layout.rows,p.layout.columns])
  simp only [hCode]
  simp only [tup,List.map_map,List.flatMap_map,Function.comp_def]

end MBQCVerifierCopy

def mbqcSweepInput (first : ℕ) (copies : List MBQCVerifierCopy) (keys : List Key) (maskTape view : Str)
    (modes : List Str) : Str :=
  tup [unary first,tup (copies.map MBQCVerifierCopy.code),tup (keys.map word),maskTape,view,tup modes]

/-- Dispatch the original full-view message to the active copy of the
shared edge sweep. Empty copies consume no physical round. -/
theorem mbqcSweepNext_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (first : ℕ) (copies : List MBQCVerifierCopy) (keys : List Key) (maskTape : Str)
       (V : ClassicalVerifier) (x tape : Str) (tr : List (Str × Str)) (modes : List Str)
       (i : Fin copies.length) (edge : BrickworkEdge),
       let sizes := copies.map MBQCVerifierCopy.rounds
       let L := copies[i].layout
       let choice := copies[i].choice
       first ≤ tr.length →
       (mbqcCopyAtRound sizes (tr.length-first)).1 = i.val →
       L.firstRound = first + (sizes.take i.val).sum →
       (brickworkEdges L.rows L.columns)[(mbqcCopyAtRound sizes (tr.length-first)).2]? = some edge →
       L.firstVertex+L.columns*L.rows ≤ keys.length →
       (∀ r < L.rows, ∀ c : ℕ, c+1 < L.columns →
          ∃ h : MBQCCopyLayout.vertexIndex L.rows r c L.firstVertex < modes.length,
            modes[MBQCCopyLayout.vertexIndex L.rows r c L.firstVertex] = List.ofFn (choice.mode r c).bits) →
       f (mbqcSweepInput first copies keys maskTape (V.view x tape tr) modes) =
         (L.replay choice keys maskTape V x tr).edgeMessage edge := by
  obtain ⟨counts,hCounts,hc⟩ := MBQCVerifierCopy.orderedRounds_polytime
  obtain ⟨count,hCount,hct⟩ := verifierTranscriptLength_polytime
  obtain ⟨subtract,hSubtract,hs⟩ := sub (argument (0 : Fin 2)) (argument 1)
  obtain ⟨which,hWhich,hw⟩ := mbqcCopyAtRound_polytime
  obtain ⟨lookup,hLookup,hl⟩ := unaryTupleLookup_polytime
  obtain ⟨emit,hEmit,he⟩ := mbqcCopyNext_polytime
  choose field hField hF using (fun j : Fin 6 => tupField_polytime j)
  choose pair hPair hP using (fun j : Fin 2 => tupField_polytime j)
  let elapsed (w : Str) := subtract (tup [count (field 4 w),field 0 w])
  have hElapsed : PolyTimeComputable elapsed := hSubtract.comp ((hCount.comp (hField 4)).tup2 (hField 0))
  let index (w : Str) := pair 0 (which (tup [counts (field 1 w),elapsed w]))
  have hIndex : PolyTimeComputable index := (hPair 0).comp (hWhich.comp ((hCounts.comp (hField 1)).tup2 hElapsed))
  let row (w : Str) := lookup (tup [index w,field 1 w])
  have hRow : PolyTimeComputable row := hLookup.comp (hIndex.tup2 (hField 1))
  let column (j : Fin 2) := pair j ∘ row
  have hColumn (j : Fin 2) : PolyTimeComputable (column j) := (hPair j).comp hRow
  let packet (w : Str) := tup [column 0 w,field 2 w,field 3 w,field 4 w,column 1 w,field 5 w]
  have hPacket : PolyTimeComputable packet := by
    apply tuple_polytime [column 0,field 2,field 3,field 4,column 1,field 5]
    intro g hg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hColumn 0
    · exact hField 2
    · exact hField 3
    · exact hField 4
    · exact hColumn 1
    · exact hField 5
  refine ⟨emit ∘ packet,hEmit.comp hPacket,?_⟩
  intro first copies keys maskTape V x tape tr modes i e
  dsimp only
  intro hFirst hIndex' hStart hEdge hKeys hModes
  let sizes := copies.map MBQCVerifierCopy.rounds
  let p := copies[i]
  let L := p.layout
  let view := V.view x tape tr
  let params : Fin 6 → Str := ![unary first,tup (copies.map MBQCVerifierCopy.code),tup (keys.map word),maskTape,view,tup modes]
  let w := tup (List.ofFn params)
  have hF' (j : Fin 6) : field j w = params j := hF j params
  have hElapsedEq : elapsed w = unary (tr.length-first) := by
    dsimp only [elapsed]
    rw [show field 4 w = view from hF' 4,hct V x tape tr,show field 0 w = unary first from hF' 0]
    exact hs ![tr.length,first]
  have hCountsEq : counts (field 1 w) = tup (sizes.map unary) := by
    rw [show field 1 w = tup (copies.map MBQCVerifierCopy.code) from hF' 1,hc]
  have hIndexEq : index w = unary i.val := by
    let j := mbqcCopyAtRound sizes (tr.length-first)
    dsimp only [index]
    rw [hCountsEq,hElapsedEq,hw sizes (tr.length-first)]
    change pair 0 (tup [unary j.1,unary j.2]) = _
    rw [show pair 0 (tup [unary j.1,unary j.2]) = unary j.1 from hP 0 ![unary j.1,unary j.2]]
    exact congrArg unary hIndex'
  have hRowEq : row w = p.code := by
    have hm : i.val < (copies.map MBQCVerifierCopy.code).length := by simpa only [List.length_map] using i.isLt
    dsimp only [row]
    rw [hIndexEq,show field 1 w = tup (copies.map MBQCVerifierCopy.code) from hF' 1,hl _ _ hm,List.getElem_map]
    rfl
  have hCol (j : Fin 2) : column j w = (![p.parameters,[p.choice.isReal]] : Fin 2 → Str) j := by
    change pair j (row w) = _
    rw [hRowEq]
    exact hP j ![p.parameters,[p.choice.isReal]]
  let earlier := (sizes.take i.val).sum
  have hIdx : (mbqcCopyAtRound sizes (tr.length-first)).1 = i.val := hIndex'
  have hOffset : (mbqcCopyAtRound sizes (tr.length-first)).2 = tr.length-first-earlier := by
    simpa only [hIdx,earlier] using mbqcCopyAtRound_offset sizes (tr.length-first)
  have hLe : earlier ≤ tr.length-first := by
    simpa only [hIdx,earlier] using mbqcCopyAtRound_prefix_le sizes (tr.length-first)
  have hStarts : L.firstRound = first + earlier := hStart
  have hBegin : L.firstRound ≤ tr.length := by rw [hStarts]; omega
  have hRelative : (mbqcCopyAtRound sizes (tr.length-first)).2 = tr.length-L.firstRound := by
    rw [hOffset,hStarts,Nat.sub_sub]
  change emit (packet w) = _
  have hp : packet w = L.dispatchInput p.choice keys maskTape view modes := by
    dsimp only [packet]
    rw [hCol 0,hCol 1,hF' 2,hF' 3,hF' 4,hF' 5]
    rfl
  rw [hp]
  exact he L p.choice keys maskTape V x tape tr modes e hBegin (hRelative ▸ hEdge) hKeys hModes

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_MBQCTerminalDispatch


set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic MBQCPadWord

namespace MBQCVerifierCopy

def terminalRounds (p : MBQCVerifierCopy) : ℕ := if 0 < p.layout.columns then p.layout.rows else 0

theorem orderedTerminalRounds_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ plans : List MBQCVerifierCopy, f (tup (plans.map code)) = tup ((plans.map terminalRounds).map unary) := by
  obtain ⟨count,hCount,hc⟩ := ifLt (constant 0) (argument (1 : Fin 2)) (argument 0) (constant 0)
  obtain ⟨config,hConfig,hc₀⟩ := tupField_polytime (0 : Fin 2)
  choose field hField hF using (fun j : Fin 5 => tupField_polytime j)
  let dims (w : Str) := tup [field 0 (config w),field 1 (config w)]
  have hDims : PolyTimeComputable dims := ((hField 0).comp hConfig).tup2 ((hField 1).comp hConfig)
  let row := selfDelim ∘ count ∘ dims
  have hRow : PolyTimeComputable row := StringTransducers.selfDelim_polytime.comp (hCount.comp hDims)
  obtain ⟨f,hf,hs⟩ := StackMachineComposition.TupleMap.map_polytime hRow
  refine ⟨f,hf,fun plans => ?_⟩
  rw [hs,List.flatMap_map]
  have hCode (p : MBQCVerifierCopy) : row p.code = selfDelim (unary p.terminalRounds) := by
    let a : Fin 5 → ℕ := ![p.layout.rows,p.layout.columns,p.layout.firstVertex,p.layout.firstMask,p.layout.firstRound]
    have hP : config p.code = input a := hc₀ ![p.parameters,[p.choice.isReal]]
    have hA (i : Fin 5) : field i (input a) = unary (a i) := hF i (fun j => unary (a j))
    change selfDelim (count (tup [field 0 (config p.code),field 1 (config p.code)])) = _
    rw [hP,hA 0,hA 1]
    exact congrArg selfDelim (hc ![p.layout.rows,p.layout.columns])
  simp only [hCode]
  simp only [tup,List.map_map,List.flatMap_map,Function.comp_def]

end MBQCVerifierCopy

private theorem cvqcPrivate20_chooseFramedCopy_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (words : List Str) (sizes : List ℕ) (r : ℕ) (i : Fin words.length),
      (mbqcCopyAtRound sizes r).1 = i.val →
        f (tup [tup words,tup (sizes.map unary),unary r]) =
          tup [words[i],unary (mbqcCopyAtRound sizes r).2] := by
  obtain ⟨which,hWhich,hw⟩ := mbqcCopyAtRound_polytime
  obtain ⟨lookup,hLookup,hl⟩ := unaryTupleLookup_polytime
  choose field hField hF using (fun j : Fin 3 => tupField_polytime j)
  choose pair hPair hP using (fun j : Fin 2 => tupField_polytime j)
  let location (w : Str) := which (tup [field 1 w,field 2 w])
  have hLocation : PolyTimeComputable location := hWhich.comp ((hField 1).tup2 (hField 2))
  let info (j : Fin 2) := pair j ∘ location
  have hInfo (j : Fin 2) : PolyTimeComputable (info j) := (hPair j).comp hLocation
  let active (w : Str) := lookup (tup [info 0 w,field 0 w])
  have hActive : PolyTimeComputable active := hLookup.comp ((hInfo 0).tup2 (hField 0))
  refine ⟨fun w => tup [active w,info 1 w],hActive.tup2 (hInfo 1),?_⟩
  intro words sizes r i hi
  let a : Fin 3 → Str := ![tup words,tup (sizes.map unary),unary r]
  let w := tup (List.ofFn a)
  let q := mbqcCopyAtRound sizes r
  have hF' (j : Fin 3) : field j w = a j := hF j a
  have hLoc : location w = tup [unary q.1,unary q.2] := by
    change which (tup [field 1 w,field 2 w]) = _
    rw [hF' 1,hF' 2]
    exact hw sizes r
  have hI (j : Fin 2) : info j w = (![unary q.1,unary q.2] : Fin 2 → Str) j := by
    change pair j (location w) = _
    rw [hLoc]
    exact hP j ![unary q.1,unary q.2]
  have hRow : active w = words[i] := by
    dsimp only [active]
    rw [show info 0 w = unary q.1 from hI 0,show field 0 w = tup words from hF' 0,show q.1 = i.val from hi,hl _ _ i.isLt]
    rfl
  change tup [active w,info 1 w] = _
  rw [hRow,show info 1 w = unary q.2 from hI 1]

/-- The private replay returns the two-bit public correction followed by
the updated Pauli key, at the correct terminal slot of the common sweep. -/
theorem mbqcTerminalRecord_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (first : ℕ) (copies : List MBQCVerifierCopy) (keys : List Key) (maskTape : Str)
      (V : ClassicalVerifier) (x tape : Str) (tr : List (Str × Str)) (modes : List Str)
      (i : Fin copies.length) (row : ℕ),
      let sizes := copies.map MBQCVerifierCopy.terminalRounds
      let p := copies[i]
      let L := p.layout
      first ≤ tr.length → mbqcCopyAtRound sizes (tr.length-first) = (i.val,row) →
      0 < L.columns → row < L.rows → L.firstRound + p.rounds ≤ first →
      L.firstVertex + L.columns*L.rows ≤ keys.length →
      let k := (L.replay p.choice keys maskTape V x tr).outputKey L.columns row
      f (mbqcSweepInput first copies keys maskTape (V.view x tape tr) modes) =
        List.ofFn ((bitsEquivFin 2).symm ((ZMod.finEquiv 4).symm (downgradeCommand k.1 k.2))) ++
          [decide (k.1 = 1),decide (downgradePhase k.1 k.2 = 1)] := by
  obtain ⟨counts,hCounts,hc⟩ := MBQCVerifierCopy.orderedTerminalRounds_polytime
  obtain ⟨clock,hClock,hct⟩ := verifierTranscriptLength_polytime
  obtain ⟨subtract,hSubtract,hs⟩ := sub (argument (0 : Fin 2)) (argument 1)
  obtain ⟨takeOne,hTakeOne,hd⟩ := sub (argument (0 : Fin 1)) (constant 1)
  obtain ⟨select,hSelect,hsel⟩ := cvqcPrivate20_chooseFramedCopy_polytime
  obtain ⟨finish,hFinish,hf⟩ := mbqcDowngradeView_polytime
  choose field hField hF using (fun j : Fin 6 => tupField_polytime j)
  choose pair hPair hP using (fun j : Fin 2 => tupField_polytime j)
  choose config hConfig hC using (fun j : Fin 5 => tupField_polytime j)
  let passed (w : Str) := subtract (tup [clock (field 4 w),field 0 w])
  have hPassed : PolyTimeComputable passed := hSubtract.comp ((hClock.comp (hField 4)).tup2 (hField 0))
  let address (w : Str) := tup [field 1 w,counts (field 1 w),passed w]
  have hAddress : PolyTimeComputable address := by
    apply tuple_polytime [field 1,counts ∘ field 1,passed]
    intro g hg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl
    · exact hField 1
    · exact hCounts.comp (hField 1)
    · exact hPassed
  let active := select ∘ address
  have hActive : PolyTimeComputable active := hSelect.comp hAddress
  let copy := pair 0 ∘ active
  let row := pair 1 ∘ active
  have hCopy : PolyTimeComputable copy := (hPair 0).comp hActive
  have hRow : PolyTimeComputable row := (hPair 1).comp hActive
  let number (j : Fin 5) := config j ∘ pair 0 ∘ copy
  have hNumber (j : Fin 5) : PolyTimeComputable (number j) := (hConfig j).comp ((hPair 0).comp hCopy)
  let last := takeOne ∘ selfDelim ∘ number 1
  have hLast : PolyTimeComputable last := hTakeOne.comp (StringTransducers.selfDelim_polytime.comp (hNumber 1))
  let coordinates (w : Str) := tup [number 0 w,row w,last w,number 2 w,number 3 w,number 4 w]
  have hCoordinates : PolyTimeComputable coordinates := by
    apply tuple_polytime [number 0,row,last,number 2,number 3,number 4]
    intro g hg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hNumber 0
    · exact hRow
    · exact hLast
    · exact hNumber 2
    · exact hNumber 3
    · exact hNumber 4
  let packet (w : Str) := tup [coordinates w,field 2 w,field 3 w,field 4 w,pair 1 (copy w)]
  have hPacket : PolyTimeComputable packet := by
    apply tuple_polytime [coordinates,field 2,field 3,field 4,pair 1 ∘ copy]
    intro g hg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl
    · exact hCoordinates
    · exact hField 2
    · exact hField 3
    · exact hField 4
    · exact (hPair 1).comp hCopy
  refine ⟨finish ∘ packet,hFinish.comp hPacket,?_⟩
  intro first copies keys maskTape V x tape tr modes i r sizes p L hFirst hWhere hCols hR hDone hKeys k
  let view := V.view x tape tr
  let a : Fin 6 → Str := ![unary first,tup (copies.map MBQCVerifierCopy.code),tup (keys.map word),maskTape,view,tup modes]
  let w := tup (List.ofFn a)
  have hF' (j : Fin 6) : field j w = a j := hF j a
  have hPass : passed w = unary (tr.length-first) := by
    change subtract (tup [clock (field 4 w),field 0 w]) = _
    rw [show field 4 w = view from hF' 4,hct V x tape tr,hF' 0]
    exact hs ![tr.length,first]
  have hActiveEq : active w = tup [p.code,unary r] := by
    let words := copies.map MBQCVerifierCopy.code
    have hI : i.val < words.length := by simpa only [words,List.length_map] using i.isLt
    have hIdx : (mbqcCopyAtRound sizes (tr.length-first)).1 = (⟨i.val,hI⟩ : Fin words.length).val := congrArg Prod.fst hWhere
    change select (tup [field 1 w,counts (field 1 w),passed w]) = _
    rw [show field 1 w = tup words from hF' 1,hc copies,hPass,hsel words sizes (tr.length-first) ⟨i.val,hI⟩ hIdx]
    rw [congrArg Prod.snd hWhere]
    change tup [words[i.val],unary r] = tup [p.code,unary r]
    unfold words
    rw [List.getElem_map]
    rfl
  have hCopyEq : copy w = p.code := by
    change pair 0 (active w) = _
    rw [hActiveEq]
    exact hP 0 ![p.code,unary r]
  have hRowEq : row w = unary r := by
    change pair 1 (active w) = _
    rw [hActiveEq]
    exact hP 1 ![p.code,unary r]
  have hChoice : pair 1 (copy w) = [p.choice.isReal] := by
    rw [hCopyEq]
    exact hP 1 ![p.parameters,[p.choice.isReal]]
  let params : Fin 5 → ℕ := ![L.rows,L.columns,L.firstVertex,L.firstMask,L.firstRound]
  have hNum (j : Fin 5) : number j w = unary (params j) := by
    change config j (pair 0 (copy w)) = _
    rw [hCopyEq,show pair 0 p.code = p.parameters from hP 0 ![p.parameters,[p.choice.isReal]]]
    exact hC j (fun i => unary (params i))
  have hLastEq : last w = unary (L.columns-1) := by
    change takeOne (selfDelim (number 1 w)) = _
    rw [show number 1 w = unary L.columns from hNum 1]
    simpa only [input,List.ofFn_succ,List.ofFn_zero,tup,List.flatMap_cons,List.flatMap_nil,List.append_nil] using
      hd (fun _ : Fin 1 => L.columns)
  have hCoord : coordinates w = input (![L.rows,r,L.columns-1,L.firstVertex,L.firstMask,L.firstRound] : Fin 6 → ℕ) := by
    dsimp only [coordinates]
    rw [hNum 0,hRowEq,hLastEq,hNum 2,hNum 3,hNum 4]
    rfl
  have hPast (j : ℕ) (hj : j < L.rows) (b : ℕ) (hb : b < L.columns-1) :
      L.firstRound + brickworkHorizontalRound L.rows j b < tr.length := by
    have hFit := brickworkHorizontalRound_getElem? hj (show b+1 < L.columns by omega)
    obtain ⟨hBefore,_⟩ := List.getElem?_eq_some_iff.mp hFit
    change L.firstRound + (brickworkEdges L.rows L.columns).length ≤ first at hDone
    omega
  change finish (packet w) = _
  have hPacketEq : packet w = L.runtimeInput p.choice keys maskTape view r (L.columns-1) := by
    dsimp only [packet]
    rw [hCoord,hF' 2,hF' 3,hF' 4,hChoice]
    rfl
  rw [hPacketEq]
  exact hf L p.choice keys maskTape V x tape tr r hCols hR hKeys hPast

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_MBQCTerminalKeyBank


set_option autoImplicit false

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic MBQCPadWord

/-- The chronological private key record of a terminal slot, computed
from the same transcript prefix that was available when it was sent. -/
def mbqcTerminalKeyAt (first : ℕ) (copies : List MBQCVerifierCopy) (keys : List Key) (maskTape : Str)
    (V : ClassicalVerifier) (x : Str) (tr : List (Str × Str)) (slot : ℕ) : Str :=
  let address := mbqcCopyAtRound (copies.map MBQCVerifierCopy.terminalRounds) slot
  let c := copies.getD address.1 ⟨⟨0,0,0,0,0⟩,.trap false⟩
  let old := (c.layout.replay c.choice keys maskTape V x (tr.take (first+slot))).outputKey c.layout.columns address.2
  [decide (old.1 = 1),decide (downgradePhase old.1 old.2 = 1)]

/-- Replay all terminal rounds and extract only the private Pauli keys.
The records are in the chronological output order used for the next stage. -/
theorem mbqcTerminalKeyBank_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (first : ℕ) (copies : List MBQCVerifierCopy) (keys : List Key) (maskTape : Str)
      (V : ClassicalVerifier) (x tape : Str) (tr : List (Str × Str)) (modes : List Str),
      let sizes := copies.map MBQCVerifierCopy.terminalRounds
      (∀ c ∈ copies, c.layout.firstRound+c.rounds ≤ first ∧ c.layout.firstVertex+c.layout.columns*c.layout.rows ≤ keys.length) →
      first+sizes.sum ≤ tr.length →
      f (tup [mbqcSweepInput first copies keys maskTape (V.view x tape tr) modes,unary sizes.sum]) =
        tup ((List.range sizes.sum).map (mbqcTerminalKeyAt first copies keys maskTape V x tr)) := by
  obtain ⟨record,hRecord,hr⟩ := mbqcTerminalRecord_polytime
  obtain ⟨shorten,hShorten,hs⟩ := verifierPrefixView_polytime
  obtain ⟨extract,hExtract,he⟩ := FiniteStateReadout.bounded_polytime 4 (fun w => [w.getD 2 false,w.getD 3 false])
  choose pair hPair hP using (fun j : Fin 2 => tupField_polytime j)
  choose field hField hF using (fun j : Fin 6 => tupField_polytime j)
  let header (j : Fin 6) := field j ∘ pair 0
  have hHeader (j : Fin 6) : PolyTimeComputable (header j) := (hField j).comp (hPair 0)
  let view (w : Str) := shorten (tup [header 0 w ++ pair 1 w,header 4 w])
  have hView : PolyTimeComputable view := hShorten.comp (((hHeader 0).append (hPair 1)).tup2 (hHeader 4))
  let packet (w : Str) := tup [header 0 w,header 1 w,header 2 w,header 3 w,view w,header 5 w]
  have hPacket : PolyTimeComputable packet := by
    apply tuple_polytime [header 0,header 1,header 2,header 3,view,header 5]
    intro g hg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hHeader 0
    · exact hHeader 1
    · exact hHeader 2
    · exact hHeader 3
    · exact hView
    · exact hHeader 5
  let cell := selfDelim ∘ extract ∘ record ∘ packet
  have hCell : PolyTimeComputable cell := StringTransducers.selfDelim_polytime.comp (hExtract.comp (hRecord.comp hPacket))
  obtain ⟨f,hf,h⟩ := NativeTemplateStream.indexedRows_polytime hCell
  refine ⟨f,hf,?_⟩
  intro first copies keys maskTape V x tape tr modes sizes hCopies hFull
  let encoded := mbqcSweepInput first copies keys maskTape (V.view x tape tr) modes
  have hRow (slot : ℕ) (hSlot : slot < sizes.sum) :
      cell (tup [encoded,unary slot]) = selfDelim (mbqcTerminalKeyAt first copies keys maskTape V x tr slot) := by
    let w := tup [encoded,unary slot]
    let past := tr.take (first+slot)
    let a : Fin 6 → Str := ![unary first,tup (copies.map MBQCVerifierCopy.code),tup (keys.map word),
      maskTape,V.view x tape tr,tup modes]
    have hA (j : Fin 6) : header j w = a j := by
      change field j (pair 0 w) = _
      rw [show pair 0 w = encoded from hP 0 ![encoded,unary slot]]
      exact hF j a
    have hClock : pair 1 w = unary slot := hP 1 ![encoded,unary slot]
    have hViewEq : view w = V.view x tape past := by
      change shorten (tup [header 0 w ++ pair 1 w,header 4 w]) = _
      rw [show header 0 w = unary first from hA 0,show header 4 w = V.view x tape tr from hA 4,hClock,
        show unary first ++ unary slot = unary (first+slot) from (List.replicate_add first slot true).symm,hs]
    have hPacketEq : packet w = mbqcSweepInput first copies keys maskTape (V.view x tape past) modes := by
      dsimp only [packet]
      rw [hA 0,hA 1,hA 2,hA 3,hViewEq,hA 5]
      rfl
    obtain ⟨j,hIdx,hRow⟩ := mbqcCopyAtRound_within hSlot
    let i : Fin copies.length := ⟨j.val,by simpa only [sizes,List.length_map] using j.isLt⟩
    let row := (mbqcCopyAtRound sizes slot).2
    let p := copies[i]
    have hRowSize : row < p.terminalRounds := by
      change (mbqcCopyAtRound sizes slot).2 < (copies.map MBQCVerifierCopy.terminalRounds)[j.val]'j.isLt at hRow
      rwa [List.getElem_map] at hRow
    have hCols : 0 < p.layout.columns := by
      by_contra! hf
      simp [MBQCVerifierCopy.terminalRounds,show p.layout.columns = 0 by omega] at hRowSize
    have hR : row < p.layout.rows := by simpa only [MBQCVerifierCopy.terminalRounds,if_pos hCols] using hRowSize
    have hp : p ∈ copies := List.getElem_mem i.isLt
    have hPast : past.length = first+slot := by
      simp only [past,List.length_take]
      exact Nat.min_eq_left (by omega)
    have hAddress : mbqcCopyAtRound sizes (past.length-first) = (i.val,row) := by
      rw [hPast,Nat.add_sub_cancel_left]
      exact Prod.ext hIdx rfl
    have hRead := hr first copies keys maskTape V x tape past modes i row (by omega) hAddress hCols hR
      (hCopies p hp).1 (hCopies p hp).2
    change selfDelim (extract (record (packet w))) = _
    rw [hPacketEq,hRead]
    let k := (p.layout.replay p.choice keys maskTape V x past).outputKey p.layout.columns row
    let command := List.ofFn ((QAlgorithms.bitsEquivFin 2).symm ((ZMod.finEquiv 4).symm (downgradeCommand k.1 k.2)))
    let keyBits := [decide (k.1 = 1),decide (downgradePhase k.1 k.2 = 1)]
    change selfDelim (extract (command ++ keyBits)) = _
    have hLen : command.length = 2 := List.length_ofFn
    rw [he _ (by simp [hLen,keyBits]),show (command ++ keyBits).getD 2 false = keyBits.getD 0 false by
      rw [List.getD_eq_getElem?_getD,List.getElem?_append_right (by omega),hLen,List.getD_eq_getElem?_getD],
      show (command ++ keyBits).getD 3 false = keyBits.getD 1 false by
        rw [List.getD_eq_getElem?_getD,List.getElem?_append_right (by omega),hLen,List.getD_eq_getElem?_getD]]
    have hGet : copies.getD (mbqcCopyAtRound sizes slot).1 ⟨⟨0,0,0,0,0⟩,.trap false⟩ = p := by
      rw [hIdx,List.getD_eq_getElem _ _ i.isLt]
      rfl
    have hBank : mbqcTerminalKeyAt first copies keys maskTape V x tr slot = keyBits := by
      simp only [mbqcTerminalKeyAt]
      rw [show copies.getD (mbqcCopyAtRound (copies.map MBQCVerifierCopy.terminalRounds) slot).1
        ⟨⟨0,0,0,0,0⟩,.trap false⟩ = p from hGet]
    rw [hBank]
    rfl
  rw [h,List.flatMap_congr (fun slot hm => hRow slot (List.mem_range.mp hm))]
  simp only [tup,List.flatMap_map]

private theorem cvqcPrivate21_mbqcCopyAtRound_at {sizes : List ℕ} (i : ℕ) (hi : i < sizes.length) (r : ℕ) (hR : r < sizes[i]) :
    mbqcCopyAtRound sizes ((sizes.take i).sum+r) = (i,r) := by
  induction sizes generalizing i with
  | nil => simp at hi
  | cons n ns ih =>
    cases i with
    | zero =>
      change r < n at hR
      simp only [List.take_zero,List.sum_nil,zero_add]
      rw [mbqcCopyAtRound,if_pos hR]
    | succ i =>
      have hi' : i < ns.length := by simpa using hi
      have hR' : r < ns[i] := hR
      change mbqcCopyAtRound (n::ns) (n+(ns.take i).sum+r) = (i+1,r)
      have hN : ¬ n+(ns.take i).sum+r < n := by omega
      rw [mbqcCopyAtRound,if_neg hN,show n+(ns.take i).sum+r-n = (ns.take i).sum+r by omega,ih i hi' hR']

/-- Translate a copy and terminal row into its index in the chronological
Pauli bank. The same row is used by the output-wire placement. -/
def mbqcTerminalKeyIndex (copies : List MBQCVerifierCopy) (i r : ℕ) : ℕ :=
  (((copies.map MBQCVerifierCopy.terminalRounds).take i).sum)+r

theorem mbqcTerminalKeyAt_copy (first : ℕ) (copies : List MBQCVerifierCopy) (keys : List Key) (maskTape : Str)
    (V : ClassicalVerifier) (x : Str) (tr : List (Str × Str)) (i : Fin copies.length) (row : ℕ) (hRow : row < copies[i].terminalRounds) :
    let j := mbqcTerminalKeyIndex copies i.val row
    let p := copies[i]
    let k := (p.layout.replay p.choice keys maskTape V x (tr.take (first+j))).outputKey p.layout.columns row
    mbqcTerminalKeyAt first copies keys maskTape V x tr j = [decide (k.1 = 1),decide (downgradePhase k.1 k.2 = 1)] := by
  intro j p k
  let sizes := copies.map MBQCVerifierCopy.terminalRounds
  have hi : i.val < sizes.length := by simpa only [sizes,List.length_map] using i.isLt
  have hFit : row < sizes[i.val] := by
    change row < (copies.map MBQCVerifierCopy.terminalRounds)[i.val]
    rw [List.getElem_map]
    exact hRow
  have hAt : mbqcCopyAtRound sizes j = (i.val,row) := cvqcPrivate21_mbqcCopyAtRound_at i.val hi row hFit
  change mbqcTerminalKeyAt first copies keys maskTape V x tr j = _
  unfold mbqcTerminalKeyAt
  rw [show mbqcCopyAtRound (copies.map MBQCVerifierCopy.terminalRounds) j = (i.val,row) from hAt]
  simp only [List.getD_eq_getElem _ _ i.isLt]
  rfl

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_MBQCTrapChecks


set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic

private theorem cvqcPrivate22_localTrapCheck_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (mode : MBQCHorizontalMode) (mask report : Bool) (left right : MBQCPadWord.Key),
      f (List.ofFn mode.bits ++ [mask,report]) = [(mbqcHorizontalResult mode left right mask report).2] := by
  let check (w : Str) := [!(w.getD 0 false && w.getD 1 false) || (w.getD 4 false == w.getD 5 false)]
  obtain ⟨f,hf,hs⟩ := FiniteStateReadout.bounded_polytime 6 check
  refine ⟨f,hf,?_⟩
  intro mode mask report left right
  rw [hs _ (by simp only [List.length_append,List.length_ofFn,List.length_cons,List.length_nil,le_refl])]
  cases mode with
  | real _ => rfl
  | trap checked => cases checked <;> cases mask <;> cases report <;> rfl

private theorem cvqcPrivate22_mbqcGridRows_polytime {f : Str → Str} (hf : PolyTimeComputable f) :
    ∃ stream : Str → Str, PolyTimeComputable stream ∧
      ∀ (header : Str) (rows cols : ℕ), stream (tup [tup [header,unary rows],unary cols]) =
        (List.range cols).flatMap (fun col => (List.range rows).flatMap fun row =>
          f (tup [tup [header,unary col],unary row])) := by
  obtain ⟨rows,hRows,hr⟩ := NativeTemplateStream.indexedRows_polytime hf
  choose field hField hF using (fun j : Fin 2 => tupField_polytime j)
  let header := field 0 ∘ field 0
  let count := field 1 ∘ field 0
  let slice (w : Str) := tup [tup [header w,field 1 w],count w]
  have hSlice : PolyTimeComputable slice :=
    (((hField 0).comp (hField 0)).tup2 (hField 1)).tup2 ((hField 1).comp (hField 0))
  obtain ⟨stream,hStream,hs⟩ := NativeTemplateStream.indexedRows_polytime (hRows.comp hSlice)
  refine ⟨stream,hStream,fun h r c => ?_⟩
  rw [hs]
  apply List.flatMap_congr
  intro j _
  let inner := tup [h,unary r]
  let w := tup [inner,unary j]
  have h₀ : field 0 w = inner := hF 0 ![inner,unary j]
  have h₁ : field 1 w = unary j := hF 1 ![inner,unary j]
  change rows (tup [tup [field 0 (field 0 w),field 1 w],field 1 (field 0 w)]) = _
  rw [h₀,h₁,show field 0 inner = h from hF 0 ![h,unary r],show field 1 inner = unary r from hF 1 ![h,unary r],hr]

/-- Evaluate the original private trap flags on every horizontal report.
The program reads the entire sweep and preserves the public schedule. -/
theorem mbqcTrapChecksView_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (L : MBQCCopyLayout) (choice : MBQCCopyChoice) (keys : List MBQCPadWord.Key) (maskTape : Str)
      (V : ClassicalVerifier) (x tape : Str) (tr : List (Str × Str)) (modes : List Str),
      (∀ r < L.rows, ∀ c < L.columns-1,
        ∃ h : MBQCCopyLayout.vertexIndex L.rows r c L.firstVertex < modes.length,
          modes[MBQCCopyLayout.vertexIndex L.rows r c L.firstVertex] = List.ofFn (choice.mode r c).bits) →
      (∀ r < L.rows, ∀ c < L.columns-1, L.firstRound + brickworkHorizontalRound L.rows r c < tr.length) →
      f (tup [tup [unary L.rows,unary L.columns,unary L.firstVertex,unary L.firstMask,unary L.firstRound,
        maskTape,V.view x tape tr,tup modes],unary L.rows]) = [(L.replay choice keys maskTape V x tr).accepts L.columns] := by
  obtain ⟨mode,hMode,hm⟩ := MBQCCopyLayout.vertexFieldAt_polytime
  obtain ⟨mask,hMask,ha⟩ := MBQCCopyLayout.maskAt_polytime
  obtain ⟨reply,hReply,_,hr⟩ := brickworkReportBit_polytime
  obtain ⟨check,hCheck,hc⟩ := cvqcPrivate22_localTrapCheck_polytime
  obtain ⟨cols,hCols,hN⟩ := sub (argument (0 : Fin 1)) (constant 1)
  choose field hField hF using (fun j : Fin 2 => tupField_polytime j)
  choose header hHeader hH using (fun j : Fin 8 => tupField_polytime j)
  let base := field 0 ∘ field 0
  let data (j : Fin 8) := header j ∘ base
  let row := field 1
  let col := field 1 ∘ field 0
  have hData (j : Fin 8) : PolyTimeComputable (data j) := (hHeader j).comp ((hField 0).comp (hField 0))
  have hCol : PolyTimeComputable col := (hField 1).comp (hField 0)
  let address (off : Fin 8) (w : Str) := tup [data 0 w,row w,col w,data off w]
  have hAddress (off : Fin 8) : PolyTimeComputable (address off) := by
    apply tuple_polytime [data 0,row,col,data off]
    intro g hg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl
    · exact hData 0
    · exact hField 1
    · exact hCol
    · exact hData off
  let modeField (w : Str) := mode (tup [address 2 w,data 7 w])
  let maskField (w : Str) := mask (tup [address 3 w,data 5 w])
  let site (w : Str) := tup [data 0 w,row w,col w]
  have hSite : PolyTimeComputable site := by
    apply tuple_polytime [data 0,row,col]
    intro g hg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl
    · exact hData 0
    · exact hField 1
    · exact hCol
  let reportField (w : Str) := reply (tup [site w,data 4 w,data 6 w])
  have hReport : PolyTimeComputable reportField := by
    apply hReply.comp
    apply tuple_polytime [site,data 4,data 6]
    intro g hg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl
    · exact hSite
    · exact hData 4
    · exact hData 6
  let cell (w : Str) := check (modeField w ++ maskField w ++ reportField w)
  have hCell : PolyTimeComputable cell := hCheck.comp
    (((hMode.comp ((hAddress 2).tup2 (hData 7))).append (hMask.comp ((hAddress 3).tup2 (hData 5)))).append hReport)
  obtain ⟨grid,hGrid,hg⟩ := cvqcPrivate22_mbqcGridRows_polytime hCell
  let takeColumns (w : Str) := cols (selfDelim (header 1 (field 0 w)))
  let setup (w : Str) := tup [w,takeColumns w]
  have hId : PolyTimeComputable (id : Str → Str) := by
    have hEq : StringTransducers.rewriteBits [] [] (fun b => [b]) = (id : Str → Str) := by
      funext s
      simp [StringTransducers.rewriteBits]
    exact hEq ▸ StringTransducers.rewriteBits_polytime ..
  have hSetup : PolyTimeComputable setup := hId.tup2
    (hCols.comp (StringTransducers.selfDelim_polytime.comp ((hHeader 1).comp (hField 0))))
  let all (w : Str) := [w.all id]
  have hAll : PolyTimeComputable all := by
    have hEq : (fun w : Str => [w.foldl (fun a b => a && b) true]) = all := by
      funext w
      have hFold (s : Str) (b : Bool) : s.foldl (fun a b => a && b) b = (b && s.all id) := by
        induction s generalizing b with
        | nil => simp
        | cons c s ih => simp [ih,Bool.and_assoc]
      simp [all,hFold]
    exact hEq ▸ FiniteStateReadout.polytime (fun (a b : Bool) => a && b) (fun b => [b]) true
  refine ⟨all ∘ grid ∘ setup,hAll.comp (hGrid.comp hSetup),?_⟩
  intro L choice keys maskTape V x tape tr modes hModes hReports
  let B := L.replay choice keys maskTape V x tr
  let fields : Fin 8 → Str := ![unary L.rows,unary L.columns,unary L.firstVertex,unary L.firstMask,unary L.firstRound,
    maskTape,V.view x tape tr,tup modes]
  let context := tup (List.ofFn fields)
  let supplied := tup [context,unary L.rows]
  have hCount : takeColumns supplied = unary (L.columns-1) := by
    change cols (selfDelim (header 1 (field 0 supplied))) = _
    rw [show field 0 supplied = context from hF 0 ![context,unary L.rows],show header 1 context = unary L.columns from hH 1 fields]
    simpa only [input,List.ofFn_succ,List.ofFn_zero,tup,List.flatMap_cons,List.flatMap_nil,List.append_nil] using
      hN (fun _ : Fin 1 => L.columns)
  let tested (p : ℕ × ℕ) := (mbqcHorizontalResult (B.choice.mode p.1 p.2) (B.horizontalKey p.1 p.2)
    (B.initial p.1 (p.2+1)) (B.mask p.1 p.2) (B.report p.1 p.2)).2
  have hCellEq (r c : ℕ) (hR : r < L.rows) (hC : c < L.columns-1) :
      cell (tup [tup [context,unary c],unary r]) = [tested (r,c)] := by
    let inner := tup [context,unary c]
    let w := tup [inner,unary r]
    have h₀ : field 0 w = inner := hF 0 ![inner,unary r]
    have h₁ : row w = unary r := hF 1 ![inner,unary r]
    have hColEq : col w = unary c := by
      change field 1 (field 0 w) = _
      rw [h₀]
      exact hF 1 ![context,unary c]
    have hBase : base w = context := by
      change field 0 (field 0 w) = _
      rw [h₀]
      exact hF 0 ![context,unary c]
    have hDataEq (j : Fin 8) : data j w = fields j := by
      change header j (base w) = _
      rw [hBase]
      exact hH j fields
    have hAddressEq (j : Fin 8) : address j w = tup [unary L.rows,unary r,unary c,fields j] := by
      dsimp only [address]
      rw [hDataEq 0,h₁,hColEq,hDataEq j]
      rfl
    obtain ⟨hI,hModeEq⟩ := hModes r hR c hC
    have hMode' : modeField w = List.ofFn (choice.mode r c).bits := by
      change mode (tup [address 2 w,data 7 w]) = _
      rw [hAddressEq,show data 7 w = tup modes from hDataEq 7]
      change mode (tup [input (![L.rows,r,c,L.firstVertex] : Fin 4 → ℕ),tup modes]) = _
      rw [hm _ _ _ _ _ hI,hModeEq]
    have hMask' : maskField w = [B.mask r c] := by
      change mask (tup [address 3 w,data 5 w]) = _
      rw [hAddressEq,show data 5 w = maskTape from hDataEq 5]
      exact ha maskTape L.rows r c L.firstMask
    have hReport' : reportField w = [B.report r c] := by
      have hJ := hReports r hR c hC
      change reply (tup [tup [data 0 w,row w,col w],data 4 w,data 6 w]) = _
      rw [hDataEq 0,h₁,hColEq,show data 4 w = unary L.firstRound from hDataEq 4,
        show data 6 w = V.view x tape tr from hDataEq 6]
      change reply (tup [input (![L.rows,r,c] : Fin 3 → ℕ),unary L.firstRound,V.view x tape tr]) = _
      rw [hr V x tape tr L.rows r c L.firstRound hJ]
      change _ = [(((tr.getD (L.firstRound+brickworkHorizontalRound L.rows r c) ([],[])).2).take (V.msgBound x)).getD 0 false]
      rw [List.getD_eq_getElem _ _ hJ]
    change check (modeField w ++ maskField w ++ reportField w) = _
    rw [hMode',hMask',hReport',List.append_assoc]
    change check (List.ofFn (choice.mode r c).bits ++ [B.mask r c,B.report r c]) = _
    exact hc _ _ _ (B.horizontalKey r c) (B.initial r (c+1))
  let pairs := (List.range (L.columns-1)).flatMap fun c => (List.range L.rows).map fun r => (r,c)
  have hRows : ((List.range (L.columns-1)).flatMap (fun c => (List.range L.rows).flatMap
      (fun r => cell (tup [tup [context,unary c],unary r])))) = pairs.map tested := by
    simp only [pairs,List.map_flatMap,List.map_map,Function.comp_def]
    apply List.flatMap_congr
    intro c hC
    rw [List.flatMap_congr (fun r hR => hCellEq r c (List.mem_range.mp hR) (List.mem_range.mp hC))]
    induction List.range L.rows with
    | nil => rfl
    | cons _ _ ih => simp [ih]
  change all (grid (tup [supplied,takeColumns supplied])) = _
  rw [hCount,hg context L.rows (L.columns-1),hRows]
  simp [all,MBQCCopyReplay.accepts,pairs,tested,Function.comp_def]
  rfl

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_MBQCPrivateTape


set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic

def mbqcKeyTape (tape : Str) (sourceBits vertices : ℕ) : Str :=
  List.ofFn fun i : Fin (4*vertices) => tape.getD (sourceBits+i.val) false

def mbqcMaskTape (tape : Str) (sourceBits vertices : ℕ) : Str :=
  List.ofFn fun i : Fin vertices => tape.getD (sourceBits+4*vertices+i.val) false

/-- The source retains its original tape prefix. The next four bits per
vertex give the initial pad seeds, and the following bits give the sweep masks. -/
theorem mbqcPrivateTape_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (sourceBits vertices : ℕ) (tape : Str),
      f (tup [unary sourceBits,unary vertices,tape]) =
        tup [mbqcKeyTape tape sourceBits vertices,mbqcMaskTape tape sourceBits vertices] := by
  obtain ⟨read,hRead,hr⟩ := RSPTapeField.read_polytime
  obtain ⟨four,hFour,hf⟩ := mul (constant 4) (argument (0 : Fin 1))
  choose field hField hF using (fun j : Fin 3 => tupField_polytime j)
  let close := StringTransducers.rewriteBits [] [false] (fun b => [b])
  have hClose : PolyTimeComputable close := StringTransducers.rewriteBits_polytime ..
  let keyLen := four ∘ selfDelim ∘ field 1
  have hKeyLen : PolyTimeComputable keyLen := hFour.comp (StringTransducers.selfDelim_polytime.comp (hField 1))
  let keyData (w : Str) := read (close (field 0 w) ++ (close (keyLen w) ++ field 2 w))
  have hKeyData : PolyTimeComputable keyData := hRead.comp
    ((hClose.comp (hField 0)).append ((hClose.comp hKeyLen).append (hField 2)))
  let maskData (w : Str) := read (close (field 0 w ++ keyLen w) ++ (close (field 1 w) ++ field 2 w))
  have hMaskData : PolyTimeComputable maskData := hRead.comp
    ((hClose.comp ((hField 0).append hKeyLen)).append ((hClose.comp (hField 1)).append (hField 2)))
  refine ⟨fun w => tup [keyData w,maskData w],hKeyData.tup2 hMaskData,?_⟩
  intro sourceBits vertices tape
  let a : Fin 3 → Str := ![unary sourceBits,unary vertices,tape]
  let w := tup (List.ofFn a)
  have hA (j : Fin 3) : field j w = a j := hF j a
  have hKey : keyLen w = unary (4*vertices) := by
    change four (selfDelim (field 1 w)) = _
    rw [show field 1 w = unary vertices from hA 1]
    simpa only [input,List.ofFn_succ,List.ofFn_zero,tup,List.flatMap_cons,List.flatMap_nil,List.append_nil] using
      hf (fun _ : Fin 1 => vertices)
  have hCloseEq (i : ℕ) : close (unary i) = encNat i := by simp [close,StringTransducers.rewriteBits,unary,encNat]
  have hJoin (a b : ℕ) : unary a ++ unary b = unary (a+b) := (List.replicate_add a b true).symm
  change tup [keyData w,maskData w] = _
  dsimp only [keyData,maskData]
  rw [show field 0 w = unary sourceBits from hA 0,show field 1 w = unary vertices from hA 1,
    show field 2 w = tape from hA 2,hKey,hJoin,hCloseEq,hCloseEq,hCloseEq,hCloseEq,hr,hr]
  rfl

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_MBQCTrapSweep


set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic MBQCPadWord

set_option maxHeartbeats 500000 in
/-- Read every copy's original trap flags using the complete clipped transcript.
The replay can be run after the terminal sweep since it reads only edge reports. -/
theorem mbqcTrapSweepChecks_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (first : ℕ) (copies : List MBQCVerifierCopy) (keys : List Key) (maskTape : Str)
      (V : ClassicalVerifier) (x tape : Str) (tr : List (Str × Str)) (modes : List Str),
      (∀ p ∈ copies, ∀ r < p.layout.rows, ∀ c < p.layout.columns-1,
        ∃ h : MBQCCopyLayout.vertexIndex p.layout.rows r c p.layout.firstVertex < modes.length,
          modes[MBQCCopyLayout.vertexIndex p.layout.rows r c p.layout.firstVertex] = List.ofFn (p.choice.mode r c).bits) →
      (∀ p ∈ copies, p.layout.firstRound+p.rounds ≤ tr.length) →
      f (mbqcSweepInput first copies keys maskTape (V.view x tape tr) modes) =
        copies.map (fun p => (p.layout.replay p.choice keys maskTape V x tr).accepts p.layout.columns) := by
  obtain ⟨check,hCheck,hc⟩ := mbqcTrapChecksView_polytime
  obtain ⟨lookup,hLookup,hl⟩ := unaryTupleLookup_polytime
  choose part hPart hP using (fun j : Fin 2 => tupField_polytime j)
  choose data hData hD using (fun j : Fin 6 => tupField_polytime j)
  obtain ⟨rowCount,hRowCount,hr⟩ := tupField_polytime (0 : Fin 5)
  let context (j : Fin 6) := data j ∘ part 0
  have hContext (j : Fin 6) : PolyTimeComputable (context j) := (hData j).comp (hPart 0)
  let current (w : Str) := lookup (tup [part 1 w,context 1 w])
  have hCurrent : PolyTimeComputable current := hLookup.comp ((hPart 1).tup2 (hContext 1))
  let coordinates := part 0 ∘ current
  have hCoordinates : PolyTimeComputable coordinates := (hPart 0).comp hCurrent
  let header (w : Str) := coordinates w ++ tup [context 3 w,context 4 w,context 5 w]
  have hHeader : PolyTimeComputable header := hCoordinates.append (by
    apply tuple_polytime [context 3,context 4,context 5]
    intro g hg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl <;> apply hContext)
  let cellPacket (w : Str) := tup [header w,rowCount (coordinates w)]
  have hCellPacket : PolyTimeComputable cellPacket := hHeader.tup2 (hRowCount.comp hCoordinates)
  obtain ⟨stream,hStream,hs⟩ := NativeTemplateStream.indexedRows_polytime (hCheck.comp hCellPacket)
  let one := StringTransducers.rewriteBits [true] [] (fun _ => [])
  have hOne : PolyTimeComputable one := StringTransducers.rewriteBits_polytime ..
  obtain ⟨card,hCard,hn⟩ := StackMachineComposition.TupleMap.map_polytime hOne
  let identity := StringTransducers.rewriteBits [] [] (fun b => [b])
  have hIdentity : PolyTimeComputable identity := StringTransducers.rewriteBits_polytime ..
  refine ⟨fun w => stream (tup [identity w,card (data 1 w)]),hStream.comp (hIdentity.tup2 (hCard.comp (hData 1))),?_⟩
  intro first copies keys maskTape V x tape tr modes hModes hFinish
  let view := V.view x tape tr
  let a : Fin 6 → Str := ![unary first,tup (copies.map MBQCVerifierCopy.code),tup (keys.map word),maskTape,view,tup modes]
  let w := tup (List.ofFn a)
  have hA (j : Fin 6) : data j w = a j := hD j a
  have hCardEq (xs : List Str) : card (tup xs) = unary xs.length := by
    rw [hn]
    induction xs with
    | nil => rfl
    | cons s xs ih => simp [one,StringTransducers.rewriteBits,unary,List.replicate_succ,ih]
  have hCount : card (data 1 w) = unary copies.length := by
    rw [hA 1]
    change card (tup (copies.map MBQCVerifierCopy.code)) = _
    rw [hCardEq,List.length_map]
  let result (p : MBQCVerifierCopy) := (p.layout.replay p.choice keys maskTape V x tr).accepts p.layout.columns
  let fallback : MBQCVerifierCopy := ⟨⟨0,0,0,0,0⟩,.trap false⟩
  have hCell (i : ℕ) (hi : i < copies.length) : check (cellPacket (tup [w,unary i])) = [result (copies.getD i fallback)] := by
    rw [List.getD_eq_getElem _ _ hi]
    let u := tup [w,unary i]
    let p := copies[i]
    let L := p.layout
    have hU (j : Fin 6) : context j u = a j := by
      change data j (part 0 u) = _
      rw [show part 0 u = w from hP 0 ![w,unary i]]
      exact hA j
    have hCur : current u = p.code := by
      change lookup (tup [part 1 u,context 1 u]) = _
      rw [show part 1 u = unary i from hP 1 ![w,unary i],show context 1 u = tup (copies.map MBQCVerifierCopy.code) from hU 1,
        hl _ _ (by simpa only [List.length_map] using hi),List.getElem_map]
    let coords : Fin 5 → ℕ := ![L.rows,L.columns,L.firstVertex,L.firstMask,L.firstRound]
    have hCoords : coordinates u = input coords := by
      change part 0 (current u) = _
      rw [hCur]
      exact hP 0 ![p.parameters,[p.choice.isReal]]
    have hRows : rowCount (coordinates u) = unary L.rows := by
      rw [hCoords]
      exact hr (fun j => unary (coords j))
    have hPacket : cellPacket u = tup [tup [unary L.rows,unary L.columns,unary L.firstVertex,unary L.firstMask,
        unary L.firstRound,maskTape,view,tup modes],unary L.rows] := by
      dsimp only [cellPacket,header]
      rw [hRows,hCoords,hU 3,hU 4,hU 5]
      change tup [tup [unary L.rows,unary L.columns,unary L.firstVertex,unary L.firstMask,unary L.firstRound] ++
        tup [maskTape,view,tup modes],unary L.rows] = _
      simp only [tup,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.append_assoc]
    have hp : p ∈ copies := List.getElem_mem hi
    have hPast (r : ℕ) (hR : r < L.rows) (c : ℕ) (hC : c < L.columns-1) :
        L.firstRound+brickworkHorizontalRound L.rows r c < tr.length := by
      have hEdge := brickworkHorizontalRound_getElem? hR (show c+1 < L.columns by omega)
      have hSlot := (List.getElem?_eq_some_iff.mp hEdge).1
      have hBound := hFinish p hp
      change L.firstRound + (brickworkEdges L.rows L.columns).length ≤ tr.length at hBound
      omega
    rw [show cellPacket (tup [w,unary i]) = _ from hPacket]
    exact hc L p.choice keys maskTape V x tape tr modes (hModes p hp) hPast
  have hId : identity w = w := by simp [identity,StringTransducers.rewriteBits]
  change stream (tup [identity w,card (data 1 w)]) = copies.map result
  rw [hId,hCount,hs]
  change ((List.range copies.length).flatMap fun i => check (cellPacket (tup [w,unary i]))) = _
  rw [List.flatMap_congr (fun i hi => hCell i (List.mem_range.mp hi))]
  have hSingle (xs : List ℕ) : (xs.flatMap fun i => [result (copies.getD i fallback)]) =
      xs.map (fun i => result (copies.getD i fallback)) := by
    induction xs with
    | nil => rfl
    | cons i tail ih => simp only [List.flatMap_cons,List.singleton_append,List.map_cons,ih]
  rw [hSingle]
  apply List.ext_getElem
  · simp
  · intro i _ hi
    have hFit : i < copies.length := by simpa only [List.length_map] using hi
    rw [List.getElem_map,List.getElem_range,List.getElem_map,List.getD_eq_getElem _ _ hFit]

end QSampVerif

end


