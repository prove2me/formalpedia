-- Prove2me | Definitions.hex_ad.hex_67.Def_CVQC_TargetCircuit_5e4c13b5b8
-- name    : CVQC_TargetCircuit_5e4c13b5b8
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T20:27:32.767278+00:00
-- url     : https://prove2.me/theorems/ad674f66-9e49-51a9-8056-4b3262dc9489
-- title:
--   Target First High Packet
-- statement:
--   - **Target First High Packet.** The H, native CCZ and terminal Z descriptors select their actual packet Pauli bases. All choices here use public schedule coordinates.
--   - **Target Gate Pad Retirement.** Carry the chronological retired-pad tape into the original growing reference, where the preceding packet block is always the first field.
--   - **Target Retired Pad Bank.** Every already retired packet keeps a distinct original coordinate. Hadamard retires no packets at the whole-gate boundary.
--   - **Target Chronological Literal Guard.** Replay the original clear decoder at one compiled instruction on its actual live keys, fresh packet keys, and literal prover responses.
--
--   The corresponding formal source files are [Lem_QSampVerif_ProtocolTargetFirstHighPacket](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetFirstHighPacket.lean), [Lem_QSampVerif_ProtocolTargetGatePadRetirement](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetGatePadRetirement.lean), [Lem_QSampVerif_ProtocolTargetRetiredPadBank](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetRetiredPadBank.lean), [Lem_QSampVerif_ProtocolTargetChronologicalLiteralGuard](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetChronologicalLiteralGuard.lean), [Lem_QSampVerif_ProtocolTargetSelectedPadTrace](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetSelectedPadTrace.lean), [Lem_QSampVerif_ProtocolTargetOrderHighWeight](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetOrderHighWeight.lean), [Lem_QSampVerif_ProtocolTargetCounterfactualPath](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetCounterfactualPath.lean), [Lem_QSampVerif_ProtocolTargetSelectedCCZKeys](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetSelectedCCZKeys.lean), [Lem_QSampVerif_ProtocolTargetNativeGuard](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetNativeGuard.lean), [Lem_QSampVerif_ProtocolTargetTerminalDecodeFromLayout](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetTerminalDecodeFromLayout.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetFirstHighPacket.lean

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

import Definitions.hex_d5.hex_e6.Def_CVQC_TargetCircuit_d7fde49581
import Definitions.hex_a3.hex_5b.Def_CVQC_QuantumCircuits_5604721827
import Definitions.hex_90.hex_aa.Def_CVQC_Authentication_93d760f659
import Definitions.hex_61.hex_a9.Def_CVQC_CCZ_7fe4c759c7
import Definitions.hex_c6.hex_69.Def_CVQC_CCZ_0dd1f4457c
import Definitions.hex_3c.hex_c5.Def_CVQC_TargetCircuit_c63114bac8
import Definitions.hex_fd.hex_9e.Def_CVQC_TargetCircuit_4f37e8d6ba
import Definitions.hex_f5.hex_cf.Def_CVQC_QuantumCircuits_0911e200bc
import Definitions.hex_a4.hex_28.Def_CVQC_TargetCircuit_84803dd432


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetFirstHighPacket


set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7700
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation TriorthogonalCCZ NativeFixedTranscript
open scoped Matrix Classical MatrixOrder ComplexOrder

/-- The H, native CCZ and terminal Z descriptors select their actual
packet Pauli bases. All choices here use public schedule coordinates. -/
noncomputable def TargetReadRound.faultGroup : TargetReadRound → NativeUseGroup
  | .hadamard _ => .hadamard 0
  | .ccz _ s => nativeUseLayerGroup s
  | .terminalZ _ => .direct 1

private theorem cvqcPrivate1_targetRoundPadWidth_group (v : ℕ) (r : TargetReadRound) :
    targetRoundPadWidth v (some r) = r.faultGroup.width v := by
  cases r <;> rfl

private abbrev cvqcPrivate1_RoundLabel (v : ℕ) (r : Option TargetReadRound) :=
  NativeMeasuredWord (targetRoundPadWidth v r) × NativeMeasuredWord (targetRoundPadWidth v r)

private def cvqcPrivate1_targetRoundFaultPacket : Option TargetReadRound → Type
  | some r => r.faultGroup.FaultPacket
  | none => Empty

private noncomputable def cvqcPrivate1_targetRoundFaultBasis :
    (r : Option TargetReadRound) → cvqcPrivate1_targetRoundFaultPacket r → MeasurementBasis
  | some r => nativeUseFaultBasis r.faultGroup
  | none => fun p => p.elim

private noncomputable def cvqcPrivate1_targetRoundFault (v : ℕ) :
    (r : Option TargetReadRound) → cvqcPrivate1_RoundLabel v r → cvqcPrivate1_targetRoundFaultPacket r → Pad (Positions v)
  | some r => fun q => nativeUseFaultPacket v r.faultGroup
      ((Equiv.cast (congrArg (fun w => NativeMeasuredWord w × NativeMeasuredWord w)
        (cvqcPrivate1_targetRoundPadWidth_group v r))) q)
  | none => fun _ p => p.elim

private noncomputable def cvqcPrivate1_targetRoundFaultSupport (v : ℕ)
    (r : Option TargetReadRound) (q : cvqcPrivate1_RoundLabel v r) (p : cvqcPrivate1_targetRoundFaultPacket r) : Finset (Positions v) :=
  (cvqcPrivate1_targetRoundFaultBasis r p).flipSupport (cvqcPrivate1_targetRoundFault v r q p)

private abbrev cvqcPrivate1_TargetLabelTape (v lam : ℕ) (C : TargetCircuit) :=
  ∀ i : Fin (targetReadRounds lam C).length, cvqcPrivate1_RoundLabel v ((targetReadRounds lam C)[i.val]?)

def targetRoundLowWeight (v : ℕ) (r : Option TargetReadRound) (q : cvqcPrivate1_RoundLabel v r) : Prop :=
  ∀ p : cvqcPrivate1_targetRoundFaultPacket r, (cvqcPrivate1_targetRoundFaultSupport v r q p).card < 3^v

theorem targetRoundLowWeight_iff_group (v : ℕ) (r : TargetReadRound)
    (q : cvqcPrivate1_RoundLabel v (some r)) :
    targetRoundLowWeight v (some r) q ↔ nativeUseGroupLowWeight v r.faultGroup
      (Equiv.cast (congrArg (fun w => NativeMeasuredWord w × NativeMeasuredWord w)
        (cvqcPrivate1_targetRoundPadWidth_group v r)) q) := by
  rfl

def targetRoundAvoidsTraps (v : ℕ) (π : Equiv.Perm (Positions v))
    (r : Option TargetReadRound) (q : cvqcPrivate1_RoundLabel v r) : Prop :=
  ∀ p : cvqcPrivate1_targetRoundFaultPacket r,
    (cvqcPrivate1_targetRoundFaultSupport v r q p).map π.symm.toEmbedding ⊆ (cvqcPrivate1_targetRoundFaultBasis r p).unchecked

theorem targetRoundAvoidsTraps_iff_group (v : ℕ) (π : Equiv.Perm (Positions v))
    (r : TargetReadRound) (q : cvqcPrivate1_RoundLabel v (some r)) :
    targetRoundAvoidsTraps v π (some r) q ↔ nativeUseGroupAvoidsTrap v π r.faultGroup
      (Equiv.cast (congrArg (fun w => NativeMeasuredWord w × NativeMeasuredWord w)
        (cvqcPrivate1_targetRoundPadWidth_group v r)) q) := by
  rfl

private theorem cvqcPrivate1_targetRoundHighPacket_exists (v : ℕ) (r : Option TargetReadRound) (q : cvqcPrivate1_RoundLabel v r)
    (h : ¬ targetRoundLowWeight v r q) :
    ∃ p : cvqcPrivate1_targetRoundFaultPacket r, 3^v ≤ (cvqcPrivate1_targetRoundFaultSupport v r q p).card :=
  (not_forall.mp h).imp fun _ hp => Nat.le_of_not_gt hp

private noncomputable def cvqcPrivate1_targetRoundHighWitness (v : ℕ) (r : Option TargetReadRound) (q : cvqcPrivate1_RoundLabel v r)
    (h : ¬ targetRoundLowWeight v r q) : NativePacketHighRead v :=
  let w := cvqcPrivate1_targetRoundHighPacket_exists v r q h
  ⟨cvqcPrivate1_targetRoundFaultBasis r w.choose,cvqcPrivate1_targetRoundFaultSupport v r q w.choose,w.choose_spec⟩

private noncomputable def cvqcPrivate1_targetHighReadRounds (v lam : ℕ) (C : TargetCircuit) (q : cvqcPrivate1_TargetLabelTape v lam C) :
    Finset (Fin (targetReadRounds lam C).length) :=
  Finset.univ.filter fun i => ¬ targetRoundLowWeight v ((targetReadRounds lam C)[i.val]?) (q i)

/-- The first target read containing a high physical Pauli support,
together with one checked packet witness at that read. Its choice is
independent of the hidden trap permutation and strict refinement. -/
noncomputable def targetEarliestHighPacket (v lam : ℕ) (C : TargetCircuit) (q : cvqcPrivate1_TargetLabelTape v lam C) :
    Option (Fin (targetReadRounds lam C).length × NativePacketHighRead v) :=
  let bad := cvqcPrivate1_targetHighReadRounds v lam C q
  if h : bad.Nonempty then
    let i := bad.min' h
    let r := (targetReadRounds lam C)[i.val]?
    have hBad : ¬ targetRoundLowWeight v r (q i) := (Finset.mem_filter.mp (Finset.min'_mem bad h)).2
    some (i,cvqcPrivate1_targetRoundHighWitness v r (q i) hBad)
  else none

theorem targetEarliestHighPacket_none (v lam : ℕ) (C : TargetCircuit) (q : cvqcPrivate1_TargetLabelTape v lam C) :
    targetEarliestHighPacket v lam C q = none ↔
      ∀ i, targetRoundLowWeight v ((targetReadRounds lam C)[i.val]?) (q i) := by
  dsimp only [targetEarliestHighPacket]
  split
  next h =>
    constructor
    · intro hn
      cases hn
    · intro hLow
      obtain ⟨i,hi⟩ := h
      exact ((Finset.mem_filter.mp hi).2 (hLow i)).elim
  next h =>
    constructor
    · intro _ i
      by_contra hi
      exact h ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ i,hi⟩⟩
    · intro _
      rfl

theorem targetEarliestHighPacket_before (v lam : ℕ) (C : TargetCircuit) (q : cvqcPrivate1_TargetLabelTape v lam C)
    (i : Fin (targetReadRounds lam C).length) (r : NativePacketHighRead v)
    (h : targetEarliestHighPacket v lam C q = some (i,r)) :
    ∀ j < i, targetRoundLowWeight v ((targetReadRounds lam C)[j.val]?) (q j) := by
  dsimp only [targetEarliestHighPacket] at h
  split at h
  next hHas =>
    have hi := congrArg Prod.fst (Option.some.inj h)
    intro j hj
    by_contra hBad
    let bad := cvqcPrivate1_targetHighReadRounds v lam C q
    have he : bad.min' hHas = i := hi
    have hj' : j ∈ bad := Finset.mem_filter.mpr ⟨Finset.mem_univ j,hBad⟩
    exact (not_le_of_gt hj) (he ▸ Finset.min'_le bad j hj')
  next => cases h

/-- If the selected high packet hits a checked trap, its actual
scheduled read fails the packetwise trap predicate. -/
theorem targetEarliestHighPacket_trap (v lam : ℕ) (C : TargetCircuit) (q : cvqcPrivate1_TargetLabelTape v lam C)
    (i : Fin (targetReadRounds lam C).length) (r : NativePacketHighRead v)
    (h : targetEarliestHighPacket v lam C q = some (i,r)) (π : Equiv.Perm (Positions v))
    (hTrap : ¬ r.support.map π.symm.toEmbedding ⊆ r.basis.unchecked) :
    ¬ targetRoundAvoidsTraps v π ((targetReadRounds lam C)[i.val]?) (q i) := by
  dsimp only [targetEarliestHighPacket] at h
  split at h
  next hHas =>
    let bad := cvqcPrivate1_targetHighReadRounds v lam C q
    let j := bad.min' hHas
    let d := (targetReadRounds lam C)[j.val]?
    have hBad : ¬ targetRoundLowWeight v d (q j) := (Finset.mem_filter.mp (Finset.min'_mem bad hHas)).2
    let p := cvqcPrivate1_targetRoundHighPacket_exists v d (q j) hBad
    let witness := cvqcPrivate1_targetRoundHighWitness v d (q j) hBad
    have he : (j,witness) = (i,r) := Option.some.inj h
    have hi : j = i := congrArg Prod.fst he
    have hr : witness = r := congrArg Prod.snd he
    intro avoids
    have hj : targetRoundAvoidsTraps v π d (q j) := by
      change targetRoundAvoidsTraps v π ((targetReadRounds lam C)[j.val]?) (q j)
      rw [hi]
      exact avoids
    exact hTrap (hr ▸ hj p.choose)
  next => cases h

/-- Read the chronological Pauli labels from the actual native history,
keeping all raw response fields available to its original prover map. -/
def nativePacketHistoryLabelAt {n : ℕ} (m : ℕ → ℕ) (step : ℕ → RoundStep n) :
    ∀ k, NativePacketPauliHistory m step k → ∀ i : Fin k,
      NativeMeasuredWord (m i.val) × NativeMeasuredWord (m i.val)
  | 0,_,i => i.elim0
  | k+1,(prev,_,q),i => Fin.lastCases q (fun j => nativePacketHistoryLabelAt m step k prev j) i

/-- The concrete first-high classifier for the complete original native
target history, in the type consumed by the first-high mass estimate. -/
noncomputable def targetNativeHistoryFirstHigh {n : ℕ} (v lam : ℕ) (C : TargetCircuit)
    (step : ℕ → RoundStep n)
    (history : NativePacketPauliHistory (targetReadPadWidth v lam C) step (targetReadRounds lam C).length) :
    Option (NativePacketHighRead v) :=
  (targetEarliestHighPacket v lam C (nativePacketHistoryLabelAt (targetReadPadWidth v lam C) step _ history)).map Prod.snd

theorem targetNativeHistoryFirstHigh_none {n : ℕ} (v lam : ℕ) (C : TargetCircuit)
    (step : ℕ → RoundStep n)
    (history : NativePacketPauliHistory (targetReadPadWidth v lam C) step (targetReadRounds lam C).length) :
    targetNativeHistoryFirstHigh v lam C step history = none ↔
      ∀ i : Fin (targetReadRounds lam C).length, targetRoundLowWeight v ((targetReadRounds lam C)[i.val]?)
        (nativePacketHistoryLabelAt (targetReadPadWidth v lam C) step _ history i) := by
  rw [targetNativeHistoryFirstHigh,Option.map_eq_none_iff,targetEarliestHighPacket_none]

/-- Bound the earliest high support from the original target read clock
against the actual prepared native reference mass of the arbitrary
prover. The classifier uses the original variable-width packet labels. -/
theorem targetNativeHistoryFirstHigh_mass_le {n v : ℕ} (lam : ℕ) (C : TargetCircuit)
    {A B : ℕ → Type} [∀ k, Fintype (A k)] [∀ k, Fintype (B k)]
    (step : ℕ → RoundStep n)
    (select : ∀ k, Transcript → Qubits (step k).outW.length → NativeMeasuredWord (targetReadPadWidth v lam C k))
    (next : Transcript → Str) (initial : Transcript)
    (physical : ∀ k, Transcript → NativeMeasuredWord (targetReadPadWidth v lam C k) × A k ≃ Qubits n)
    (W : ∀ k, Transcript → Matrix (NativeMeasuredWord (targetReadPadWidth v lam C k) × B (k+1)) (B k) ℂ)
    (K : Matrix (Qubits n) (B 0) ℂ) (Ω : ∀ k, Matrix (B k) (B k) ℂ)
    (hReference : ∀ k tr, Ω k = nativePreparedPacketReference (W k tr) (Ω (k+1))) :
    let m := targetReadPadWidth v lam C
    let h := (targetReadRounds lam C).length
    let firstHigh := targetNativeHistoryFirstHigh v lam C step
    (Ω h).PosSemidef →
    ∀ accepted : NativePacketPauliHistory m step h → Equiv.Perm (Positions v) → ℝ,
    (∀ q π, accepted q π ≤ refMass (Ω h) (nativePreparedPacketHistoryOperator m step select next initial physical W K h q)) →
    (∀ q π r, firstHigh q = some r → ¬ r.support.map π.symm.toEmbedding ⊆ r.basis.unchecked → accepted q π = 0) →
    (Fintype.card (Equiv.Perm (Positions v)) : ℝ)⁻¹ *
      (∑ π : Equiv.Perm (Positions v), ∑ q : NativePacketPauliHistory m step h,
        if (firstHigh q).isSome then accepted q π else 0) ≤ (2 / 3 : ℝ) ^ (3^v) * refMass (Ω 0) K := by
  intro m h firstHigh hp accepted hBudget hTrap
  exact nativePreparedPacketHistory_firstHigh_le m step select next initial physical W K Ω hReference h hp
    firstHigh accepted hBudget hTrap

/-- Bound the earliest high support from the original target read clock
against the actual prepared native reference mass of the arbitrary
prover. The classifier uses the original variable-width packet labels. -/
theorem targetNativeHistoryFirstHigh_directMass_le {n v : ℕ} (lam : ℕ) (C : TargetCircuit)
    {B : ℕ → Type} [∀ k, Fintype (B k)]
    (step : ℕ → RoundStep n)
    (select : ∀ k, Transcript → Qubits (step k).outW.length → NativeMeasuredWord (targetReadPadWidth v lam C k))
    (next : Transcript → Str) (initial : Transcript)
    (W : ∀ k, Transcript → Matrix (NativeMeasuredWord (targetReadPadWidth v lam C k) × B (k+1)) (B k) ℂ)
    (K : Matrix (Qubits n) (B 0) ℂ) (Ω : ∀ k, Matrix (B k) (B k) ℂ)
    (hReference : ∀ k tr, Ω k = nativePreparedPacketReference (W k tr) (Ω (k+1))) :
    let m := targetReadPadWidth v lam C
    let h := (targetReadRounds lam C).length
    let firstHigh := targetNativeHistoryFirstHigh v lam C step
    (Ω h).PosSemidef →
    ∀ accepted : NativePacketPauliHistory m step h → Equiv.Perm (Positions v) → ℝ,
    (∀ q π, accepted q π ≤ refMass (Ω h) (nativePreparedPacketDirectHistoryOperator m step select next initial W K h q)) →
    (∀ q π r, firstHigh q = some r → ¬ r.support.map π.symm.toEmbedding ⊆ r.basis.unchecked → accepted q π = 0) →
    (Fintype.card (Equiv.Perm (Positions v)) : ℝ)⁻¹ *
      (∑ π : Equiv.Perm (Positions v), ∑ q : NativePacketPauliHistory m step h,
        if (firstHigh q).isSome then accepted q π else 0) ≤ (2 / 3 : ℝ) ^ (3^v) * refMass (Ω 0) K := by
  intro m h firstHigh hp accepted hBudget hTrap
  let mass (q : NativePacketPauliHistory m step h) := refMass (Ω h)
    (nativePreparedPacketDirectHistoryOperator m step select next initial W K h q)
  have hNonneg (q : NativePacketPauliHistory m step h) : 0 ≤ mass q :=
    (RCLike.nonneg_iff.mp (hp.mul_mul_conjTranspose_same
      (nativePreparedPacketDirectHistoryOperator m step select next initial W K h q)).trace_nonneg).1
  have hFirst := nativePacketFirstHigh_mass_le firstHigh accepted mass hNonneg hBudget hTrap
  change _ ≤ (2 / 3 : ℝ) ^ (3^v) * ∑ q : NativePacketPauliHistory m step h,
    refMass (Ω h) (nativePreparedPacketDirectHistoryOperator m step select next initial W K h q) at hFirst
  rwa [nativePreparedPacketDirectHistory_reference m step select next initial W K Ω hReference h] at hFirst

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetGatePadRetirement


set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 9000
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms RealCompilerLayout TrapCode CCZInjection Distillation TriorthogonalCCZ
open scoped Classical

private abbrev cvqcPrivate2_Width (lam : ℕ) (C : TargetCircuit) := ambientWidth C.n (targetTicketBits lam C)
private abbrev cvqcPrivate2_Last (lam : ℕ) (C : TargetCircuit) := (compiledTargetWord lam C).length

/-- Carry the chronological retired-pad tape into the original growing
reference, where the preceding packet block is always the first field. -/
def targetGatePastAppend (v lam : ℕ) (C : TargetCircuit) :
    ∀ i h, targetGatePastKeys v lam C i → TargetRetiredPadSuffix (targetReadRetiredPads v lam C) i h →
      targetGatePastKeys v lam C (physicalReadPathEnd i h)
  | _,0,past,_ => past
  | i,h+1,past,p => targetGatePastAppend v lam C (i+1) h (p.1,past) p.2

private noncomputable def cvqcPrivate2_targetGatePastAfterSpent {v lam : ℕ} {C : TargetCircuit} (π : Equiv.Perm (Positions v))
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (b : TargetPadRefinement lam C)
    (i h : ℕ) (past : targetGatePastKeys v lam C i)
    (spent : targetSpentPadSuffix (targetCompiledGatePadCut π split tracks b) i h)
    (hEnd : physicalReadPathEnd i h = cvqcPrivate2_Last lam C) : targetGatePastKeys v lam C (cvqcPrivate2_Last lam C) :=
  cast (congrArg (targetGatePastKeys v lam C) hEnd)
    (targetGatePastAppend v lam C i h past (targetCompiledSpentRetired π split tracks b i h spent))

private theorem cvqcPrivate2_targetGatePastAfterSpent_cast {v lam : ℕ} {C : TargetCircuit} (π : Equiv.Perm (Positions v))
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (b : TargetPadRefinement lam C)
    (i a d : ℕ) (past : targetGatePastKeys v lam C i)
    (spent : targetSpentPadSuffix (targetCompiledGatePadCut π split tracks b) i a)
    (ha : physicalReadPathEnd i a = cvqcPrivate2_Last lam C) (hd : physicalReadPathEnd i d = cvqcPrivate2_Last lam C) (e : a = d) :
    cvqcPrivate2_targetGatePastAfterSpent π split tracks b i a past spent ha =
      cvqcPrivate2_targetGatePastAfterSpent π split tracks b i d past
        (cast (congrArg (targetSpentPadSuffix (targetCompiledGatePadCut π split tracks b) i) e) spent) hd := by
  cases e
  rfl

private theorem cvqcPrivate2_targetGatePastEnd_sub {lam : ℕ} {C : TargetCircuit} (i : ℕ) (hi : i ≤ cvqcPrivate2_Last lam C) :
    physicalReadPathEnd i (cvqcPrivate2_Last lam C-i) = cvqcPrivate2_Last lam C :=
  (physicalReadPathEnd_eq_add ..).trans (Nat.add_sub_of_le hi)

def targetGatePastOfRetired (v lam : ℕ) (C : TargetCircuit)
    (p : TargetRetiredPadSuffix (targetReadRetiredPads v lam C) 0 (cvqcPrivate2_Last lam C)) :
    targetGatePastKeys v lam C (cvqcPrivate2_Last lam C) :=
  cast (congrArg (targetGatePastKeys v lam C) (cvqcPrivate2_targetGatePastEnd_sub 0 (Nat.zero_le (cvqcPrivate2_Last lam C))))
    (targetGatePastAppend v lam C 0 (cvqcPrivate2_Last lam C) () p)

private def cvqcPrivate2_targetGatePastAppendEquiv (v lam : ℕ) (C : TargetCircuit) :
    ∀ i h, (targetGatePastKeys v lam C i × TargetRetiredPadSuffix (targetReadRetiredPads v lam C) i h) ≃
      targetGatePastKeys v lam C (physicalReadPathEnd i h)
  | _,0 => Equiv.prodPUnit _
  | i,h+1 =>
    ((Equiv.prodAssoc _ _ _).symm.trans ((Equiv.prodComm _ _).prodCongr (Equiv.refl _))).trans
      (cvqcPrivate2_targetGatePastAppendEquiv v lam C (i+1) h)

private theorem cvqcPrivate2_targetGatePastAppendEquiv_apply (v lam : ℕ) (C : TargetCircuit)
    (i h : ℕ) (past : targetGatePastKeys v lam C i) (p : TargetRetiredPadSuffix (targetReadRetiredPads v lam C) i h) :
    cvqcPrivate2_targetGatePastAppendEquiv v lam C i h (past,p) = targetGatePastAppend v lam C i h past p := by
  induction h generalizing i with
  | zero => rfl
  | succ h ih => exact ih (i+1) (p.1,past) p.2

/-- Forward and accumulated representations of the retained original
pad tape have the same independent product law. -/
def targetGatePastOfRetiredEquiv (v lam : ℕ) (C : TargetCircuit) :
    TargetRetiredPadSuffix (targetReadRetiredPads v lam C) 0 (cvqcPrivate2_Last lam C) ≃ targetGatePastKeys v lam C (cvqcPrivate2_Last lam C) :=
  (Equiv.punitProd _).symm.trans
    ((cvqcPrivate2_targetGatePastAppendEquiv v lam C 0 (cvqcPrivate2_Last lam C)).trans
      (Equiv.cast (congrArg (targetGatePastKeys v lam C) (cvqcPrivate2_targetGatePastEnd_sub 0 (Nat.zero_le (cvqcPrivate2_Last lam C))))))

theorem targetGatePastOfRetiredEquiv_apply (v lam : ℕ) (C : TargetCircuit)
    (p : TargetRetiredPadSuffix (targetReadRetiredPads v lam C) 0 (cvqcPrivate2_Last lam C)) :
    targetGatePastOfRetiredEquiv v lam C p = targetGatePastOfRetired v lam C p := by
  unfold targetGatePastOfRetiredEquiv targetGatePastOfRetired
  dsimp only [Equiv.trans_apply,Equiv.punitProd_symm_apply,Equiv.cast_apply]
  change cast _ (cvqcPrivate2_targetGatePastAppendEquiv v lam C 0 (cvqcPrivate2_Last lam C) ((),p)) = _
  rw [cvqcPrivate2_targetGatePastAppendEquiv_apply]

private noncomputable def TargetGatePadState.cvqcPrivate2_remainingPast {v lam : ℕ} {C : TargetCircuit}
    {π : Equiv.Perm (Positions v)} {split : Fin 8 ≃ Fin 4 ⊕ Fin 4}
    {tracks : Fin 4 ≃ Bool × Fin 2} {b : TargetPadRefinement lam C} {i : ℕ}
    (s : TargetGatePadState π split tracks b i) (hi : i ≤ cvqcPrivate2_Last lam C) : targetGatePastKeys v lam C (cvqcPrivate2_Last lam C) :=
  cvqcPrivate2_targetGatePastAfterSpent π split tracks b i _ s.past s.remaining.2 (cvqcPrivate2_targetGatePastEnd_sub i hi)

private theorem TargetGatePadState.cvqcPrivate2_remainingPast_advance {v lam : ℕ} {C : TargetCircuit}
    {π : Equiv.Perm (Positions v)} {split : Fin 8 ≃ Fin 4 ⊕ Fin 4}
    {tracks : Fin 4 ≃ Bool × Fin 2} {b : TargetPadRefinement lam C}
    (i : Fin (cvqcPrivate2_Last lam C)) (s : TargetGatePadState π split tracks b i) :
    s.cvqcPrivate2_remainingPast i.isLt.le = (s.advance i).cvqcPrivate2_remainingPast i.isLt := by
  let hLen := targetGateRemaining_succ i
  let st := s.advance i
  have hEnd : physicalReadPathEnd i ((cvqcPrivate2_Last lam C-(i.val+1))+1) = cvqcPrivate2_Last lam C :=
    cvqcPrivate2_targetGatePastEnd_sub (i.val+1) i.isLt
  have hClock := cvqcPrivate2_targetGatePastAfterSpent_cast π split tracks b i _ _ s.past s.remaining.2
    (cvqcPrivate2_targetGatePastEnd_sub i i.isLt.le) hEnd hLen
  unfold TargetGatePadState.cvqcPrivate2_remainingPast
  rw [hClock]
  have hSpent := congrArg Prod.snd (s.remaining_advance i)
  change cast (congrArg (targetSpentPadSuffix (targetCompiledGatePadCut π split tracks b) i.val) hLen) s.remaining.2 =
    ((s.cut i).2,st.remaining.2) at hSpent
  rw [hSpent]
  rfl

private theorem TargetGatePadState.cvqcPrivate2_remainingPast_final {v lam : ℕ} {C : TargetCircuit}
    {π : Equiv.Perm (Positions v)} {split : Fin 8 ≃ Fin 4 ⊕ Fin 4}
    {tracks : Fin 4 ≃ Bool × Fin 2} {b : TargetPadRefinement lam C}
    (s : TargetGatePadState π split tracks b (cvqcPrivate2_Last lam C)) :
    s.cvqcPrivate2_remainingPast le_rfl = s.past := by
  exact cvqcPrivate2_targetGatePastAfterSpent_cast π split tracks b (cvqcPrivate2_Last lam C) _ 0 s.past s.remaining.2 _ rfl (Nat.sub_self _)

/-- The final original retired reference is fully determined by the
retired coordinates of the very same uniform measured-mask equivalence. -/
theorem targetGatePadStateAt_final_past {v lam : ℕ} {C : TargetCircuit} {π : Equiv.Perm (Positions v)}
    {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2} {b : TargetPadRefinement lam C}
    (p : (Fin (cvqcPrivate2_Width lam C) → Report v × Report v) ×
      targetFreshPadSuffix (targetCompiledGatePadCut π split tracks b) 0 (cvqcPrivate2_Last lam C)) :
    let cut := targetCompiledGatePadCut π split tracks b
    let last := cvqcPrivate2_Last lam C
    let retired := (targetCompiledSpentPadReadEquiv π split tracks b (targetOriginalPadTapeEquiv cut 0 last p).2).2
    (targetGatePadStateAt π split tracks b p last le_rfl).past = targetGatePastOfRetired v lam C retired := by
  intro cut last retired
  have hMove (i : ℕ) (hi : i ≤ last) :
      (targetGatePadStateAt π split tracks b p i hi).cvqcPrivate2_remainingPast hi =
        (targetGatePadStateAt π split tracks b p 0 (Nat.zero_le last)).cvqcPrivate2_remainingPast (Nat.zero_le last) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      let j : Fin last := ⟨i,hi⟩
      let s := targetGatePadStateAt π split tracks b p i j.isLt.le
      change (s.advance j).cvqcPrivate2_remainingPast j.isLt = _
      rw [← s.cvqcPrivate2_remainingPast_advance j]
      exact ih j.isLt.le
  rw [← TargetGatePadState.cvqcPrivate2_remainingPast_final, hMove last le_rfl]
  unfold TargetGatePadState.cvqcPrivate2_remainingPast cvqcPrivate2_targetGatePastAfterSpent targetGatePastOfRetired
  change cast _ (targetGatePastAppend v lam C 0 last ()
      (targetCompiledSpentRetired π split tracks b 0 last (targetOriginalPadTapeEquiv cut 0 last p).2)) = _
  unfold retired
  rw [targetCompiledSpentPadReadEquiv_retired]

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetRetiredPadBank


set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms TrapCode CCZInjection Distillation TriorthogonalCCZ RealCompilerLayout
open scoped Classical Matrix Kronecker

private def cvqcPrivate3_retiredIndex {n : ℕ} : Option (RealInstr n) → Type
  | some (.ccz _ _ _) => Fin 6 ⊕ (Fin 3 × GadgetMemberEndpoint 2)
  | _ => Empty

private noncomputable instance cvqcPrivate3_retiredIndexFintype {n : ℕ} (g : Option (RealInstr n)) : Fintype (cvqcPrivate3_retiredIndex g) := by
  unfold cvqcPrivate3_retiredIndex
  split <;> infer_instance

theorem packetBankPadMatrix_sum {I J : Type} [Fintype I] [Fintype J] {v : ℕ}
    (π : Equiv.Perm (Positions v)) (p : I → Pad (Positions v)) (q : J → Pad (Positions v)) :
    let E := (Equiv.sumArrowEquivProdArrow I J (Report v)).symm
    (packetBankPadMatrix π (Sum.elim p q)).submatrix E E = packetBankPadMatrix π p ⊗ₖ packetBankPadMatrix π q := by
  intro E
  ext x y
  simp only [Matrix.submatrix_apply,Matrix.kroneckerMap_apply,packetBankPadMatrix_entry_prod,Fintype.prod_sum_type]
  rfl

private def cvqcPrivate3_targetRetiredBankBasis (v : ℕ) {n : ℕ} :
    (g : Option (RealInstr n)) → targetGateRetiredBasisAt v g ≃ (cvqcPrivate3_retiredIndex g → Report v)
  | some (.ccz _ _ _) =>
    ((Equiv.refl _).prodCongr (Equiv.curry _ _ _).symm).trans (Equiv.sumArrowEquivProdArrow _ _ _).symm
  | some (.h _) => Equiv.ofUnique Unit (Empty → Report v)
  | none => Equiv.ofUnique Unit (Empty → Report v)

private def cvqcPrivate3_targetRetiredBankPads (v : ℕ) {n : ℕ} :
    (g : Option (RealInstr n)) → targetGateRetiredKeysAt v g ≃ (cvqcPrivate3_retiredIndex g → Pad (Positions v))
  | some (.ccz _ _ _) =>
    let lower := (Equiv.curry _ _ _).symm.trans (Equiv.arrowCongr finProdFinEquiv (padComponents _))
    let inactive := Equiv.arrowCongr (Equiv.refl _) (padComponents _)
    (lower.prodCongr ((Equiv.curry _ _ _).symm.trans inactive)).trans (Equiv.sumArrowEquivProdArrow _ _ _).symm
  | some (.h _) => Equiv.ofUnique Unit (Empty → Pad (Positions v))
  | none => Equiv.ofUnique Unit (Empty → Pad (Positions v))

private theorem cvqcPrivate3_targetRetiredBank_padAt {v n : ℕ} (π : Equiv.Perm (Positions v)) (g : Option (RealInstr n))
    (p : targetGateRetiredKeysAt v g) :
    let E := cvqcPrivate3_targetRetiredBankBasis v g
    targetGateRetiredPadAt π g p = (packetBankPadMatrix π (cvqcPrivate3_targetRetiredBankPads v g p)).submatrix E E := by
  cases g with
  | none =>
    intro E
    ext x y
    cases x
    cases y
    simp [targetGateRetiredPadAt,packetBankPadMatrix_entry_prod,cvqcPrivate3_retiredIndex]
  | some g =>
    cases g with
    | h _ =>
      intro E
      ext x y
      cases x
      cases y
      simp [targetGateRetiredPadAt,packetBankPadMatrix_entry_prod,cvqcPrivate3_retiredIndex]
    | ccz a d e =>
      intro E
      let lo (j : Fin 6) := let s := (finProdFinEquiv : Fin 3 × Fin 2 ≃ Fin 6).symm j
        padComponents (Positions v) (p.1 s.1 s.2)
      let ac (s : Fin 3 × GadgetMemberEndpoint 2) := padComponents (Positions v) (p.2 s.1 s.2)
      let F := (Equiv.sumArrowEquivProdArrow (Fin 6) (Fin 3 × GadgetMemberEndpoint 2) (Report v)).symm
      let M := packetBankPadMatrix π (Sum.elim lo ac)
      have hBank := packetBankPadMatrix_sum π lo ac
      ext x y
      let H := (Equiv.curry (Fin 3) (GadgetMemberEndpoint 2) (Report v)).symm
      change packetBankPadMatrix π lo x.1 y.1 * packetBankPadMatrix π ac (H x.2) (H y.2) =
        M (F (x.1,H x.2)) (F (y.1,H y.2))
      exact (congrArg (fun D => D (x.1,H x.2) (y.1,H y.2)) hBank).symm

/-- Every already retired packet keeps a distinct original coordinate.
Hadamard retires no packets at the whole-gate boundary. -/
def targetGatePastPacketIndex (lam : ℕ) (C : TargetCircuit) : ℕ → Type
  | 0 => Empty
  | i+1 => cvqcPrivate3_retiredIndex (compiledTargetWord lam C)[i]? ⊕ targetGatePastPacketIndex lam C i

noncomputable instance targetGatePastPacketIndexFintype (lam : ℕ) (C : TargetCircuit) :
    ∀ i, Fintype (targetGatePastPacketIndex lam C i)
  | 0 => inferInstanceAs (Fintype Empty)
  | i+1 => @instFintypeSum _ _ inferInstance (targetGatePastPacketIndexFintype lam C i)

def targetGatePastPacketBasis (v lam : ℕ) (C : TargetCircuit) (R : Type) :
    ∀ i, targetGatePastBasis v lam C R i ≃ (targetGatePastPacketIndex lam C i → Report v) × R
  | 0 => (Equiv.uniqueProd R (Empty → Report v)).symm
  | i+1 => ((cvqcPrivate3_targetRetiredBankBasis v (compiledTargetWord lam C)[i]?).prodCongr
      (targetGatePastPacketBasis v lam C R i)).trans
      ((Equiv.prodAssoc _ _ _).symm.trans ((Equiv.sumArrowEquivProdArrow _ _ _).symm.prodCongr (Equiv.refl _)))

def targetGatePastPacketPads (v lam : ℕ) (C : TargetCircuit) :
    ∀ i, targetGatePastKeys v lam C i ≃ (targetGatePastPacketIndex lam C i → Pad (Positions v))
  | 0 => Equiv.ofUnique Unit (Empty → Pad (Positions v))
  | i+1 =>
    let head := (Equiv.cast (targetGateRetiredKeysAt_actual v lam C i)).trans
      (cvqcPrivate3_targetRetiredBankPads v (compiledTargetWord lam C)[i]?)
    (head.prodCongr (targetGatePastPacketPads v lam C i)).trans (Equiv.sumArrowEquivProdArrow _ _ _).symm

/-- The original retained pads are independent packet masks on the
entire retired bank. The outside reference operator remains arbitrary. -/
theorem targetGatePastPad_packetBank {v lam : ℕ} {C : TargetCircuit} {R : Type}
    (π : Equiv.Perm (Positions v)) (T : Matrix R R ℂ) (i : ℕ) (p : targetGatePastKeys v lam C i) :
    let E := targetGatePastPacketBasis v lam C R i
    targetGatePastPad π T i p =
      (packetBankPadMatrix π (targetGatePastPacketPads v lam C i p) ⊗ₖ T).submatrix E E := by
  intro E
  induction i with
  | zero =>
    ext x y
    change T x y = packetBankPadMatrix (I := Empty) π (targetGatePastPacketPads v lam C 0 p) (E x).1 (E y).1 *
      T (E x).2 (E y).2
    rw [packetBankPadMatrix_entry_prod,Finset.univ_eq_empty,Finset.prod_empty,one_mul]
    rfl
  | succ i ih =>
    unfold targetGatePastPad
    rw [ih p.2]
    unfold targetGateRetiredPad
    rw [cvqcPrivate3_targetRetiredBank_padAt]
    ext x y
    let F := cvqcPrivate3_targetRetiredBankBasis v (compiledTargetWord lam C)[i]?
    let E₀ := targetGatePastPacketBasis v lam C R i
    let po := cvqcPrivate3_targetRetiredBankPads v (compiledTargetWord lam C)[i]? (cast (targetGateRetiredKeysAt_actual v lam C i) p.1)
    let qo := targetGatePastPacketPads v lam C i p.2
    let G := (Equiv.sumArrowEquivProdArrow (cvqcPrivate3_retiredIndex (compiledTargetWord lam C)[i]?)
      (targetGatePastPacketIndex lam C i) (Report v)).symm
    let M := packetBankPadMatrix π (Sum.elim po qo)
    change packetBankPadMatrix π po (F x.1) (F y.1) *
      (packetBankPadMatrix π qo (E₀ x.2).1 (E₀ y.2).1 * T (E₀ x.2).2 (E₀ y.2).2) =
      M (G (F x.1,(E₀ x.2).1)) (G (F y.1,(E₀ y.2).1)) * T (E₀ x.2).2 (E₀ y.2).2
    rw [← mul_assoc]
    congr 1
    exact (congrArg (fun D => D (F x.1,(E₀ x.2).1) (F y.1,(E₀ y.2).1)) (packetBankPadMatrix_sum π po qo)).symm

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetChronologicalLiteralGuard


set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 9000
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity RealCompilerLayout TrapCode CCZInjection Distillation TriorthogonalCCZ NativeFixedTranscript
open scoped Classical

private abbrev cvqcPrivate4_Width (lam : ℕ) (C : TargetCircuit) := ambientWidth C.n (targetTicketBits lam C)
private abbrev cvqcPrivate4_Last (lam : ℕ) (C : TargetCircuit) := (compiledTargetWord lam C).length
private abbrev cvqcPrivate4_PadPair (v : ℕ) := Report v × Report v

/-- Replay the original clear decoder at one compiled instruction on
its actual live keys, fresh packet keys, and literal prover responses. -/
noncomputable def targetCompiledLiteralGateCheckAt {v lam n : ℕ} {C : TargetCircuit}
    (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (cap : ℕ) (b : TargetPadRefinement lam C) (step : ℕ → RoundStep n) (raw : ∀ k, Qubits (step k).outW.length)
    (i : Fin (cvqcPrivate4_Last lam C)) (old : Fin (cvqcPrivate4_Width lam C) → cvqcPrivate4_PadPair v)
    (p : (targetCompiledGatePadCut π split tracks b i).Fresh) :
    (g : RealInstr (cvqcPrivate4_Width lam C)) → (compiledTargetWord lam C)[i] = g → Prop
  | .h wire,hGate =>
    let fresh : cvqcPrivate4_PadPair v × cvqcPrivate4_PadPair v := cast (congrArg TargetGatePadCut.Fresh
      (targetCompiledGatePadCut_hadamard π split tracks b i wire hGate)) p
    let r := (List.ofFn (raw (targetReadGateStart lam C i.val))).take cap
    decodeBell v π (padComponents _ (old wire)) (padComponents _ fresh.1)
      (nativeBellRawPair (pairs := 1) (fun j => r.getD j.val false) 0) = some (b.hadamard i)
  | .ccz a d e,hGate =>
    let op := ![a,d,e]
    let operand := targetCCZOperandEmbedding lam C i op hGate
    let fresh : TargetCCZPhysicalFreshPads v := cast (congrArg TargetGatePadCut.Fresh
      (targetCompiledGatePadCut_ccz π split tracks b i op hGate)) p
    let key := targetCCZSelectedGateKeys operand (padComponents _ ∘ old) fresh
    let used := targetCCZOriginalUsePads tracks (orderedNativeUseMembers (useDecodedBit (b.ccz i).2.2) (b.order i)) key
    let k := targetReadGateStart lam C i.val
    decodeNativeUse split tracks π (originalNativeUseAux used) (originalNativeUseKeys used)
      (targetCCZNativeRawTape v cap (fun s => (step (k+s.val)).outW.length) (fun s => raw (k+s.val))) = some (b.ccz i)

noncomputable def targetCompiledLiteralGateCheck {v lam n : ℕ} {C : TargetCircuit}
    (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (cap : ℕ) (b : TargetPadRefinement lam C) (step : ℕ → RoundStep n) (raw : ∀ k, Qubits (step k).outW.length)
    (i : ℕ) (old : Fin (cvqcPrivate4_Width lam C) → cvqcPrivate4_PadPair v)
    (p : (targetCompiledGatePadCut π split tracks b i).Fresh) : Prop :=
  if hi : i < cvqcPrivate4_Last lam C then
    targetCompiledLiteralGateCheckAt π split tracks cap b step raw ⟨i,hi⟩ old p (compiledTargetWord lam C)[i] rfl
  else True

private theorem cvqcPrivate4_targetCompiledLiteralGateCheck_on {v lam n : ℕ} {C : TargetCircuit}
    (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (cap : ℕ) (b : TargetPadRefinement lam C) (step : ℕ → RoundStep n) (raw : ∀ k, Qubits (step k).outW.length)
    (i : Fin (cvqcPrivate4_Last lam C)) (old : Fin (cvqcPrivate4_Width lam C) → cvqcPrivate4_PadPair v) (p : (targetCompiledGatePadCut π split tracks b i).Fresh)
    (g : RealInstr (cvqcPrivate4_Width lam C)) (h : (compiledTargetWord lam C)[i] = g) :
    targetCompiledLiteralGateCheck π split tracks cap b step raw i old p =
      targetCompiledLiteralGateCheckAt π split tracks cap b step raw i old p g h := by
  cases h
  rw [targetCompiledLiteralGateCheck,dif_pos i.isLt]
  cases i
  rfl

/-- The chronological native tests on a produced spent-pad coordinate
are exactly the verifier's strict decoder on the original input keys. -/
theorem targetCompiledLiteralGateCheck_spent {v lam n : ℕ} {C : TargetCircuit}
    (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (cap : ℕ) (b : TargetPadRefinement lam C) (output : Qubits C.outW.length)
    (step : ℕ → RoundStep n) (msg : ℕ → Str) (raw : ∀ k, Qubits (step k).outW.length)
    (fits : ∀ k < (targetReadRounds lam C).length, targetReadPadWidth v lam C k ≤ ((List.ofFn (raw k)).take cap).length)
    (i : Fin (cvqcPrivate4_Last lam C)) (old : Fin (cvqcPrivate4_Width lam C) → cvqcPrivate4_PadPair v) (p : (targetCompiledGatePadCut π split tracks b i).Fresh) :
    let path := targetNativePauliPath π cap b output step msg raw
    targetCompiledNativeGateGuard π split tracks b path i ((targetCompiledGatePadCut π split tracks b i).reindex (old,p)).2 ↔
      targetCompiledLiteralGateCheck π split tracks cap b step raw i old p := by
  intro path
  let cut := targetCompiledGatePadCut π split tracks b i
  let spent := (cut.reindex (old,p)).2
  cases hg : (compiledTargetWord lam C)[i] with
  | h wire =>
    let e := targetCompiledGatePadCut_hadamard π split tracks b i wire hg
    let fresh : cvqcPrivate4_PadPair v × cvqcPrivate4_PadPair v := cast (congrArg TargetGatePadCut.Fresh e) p
    have hReindex := targetGatePadCut_reindex_cast e old p
    change ((cut.reindex (old,p)).1,cast (congrArg TargetGatePadCut.Spent e) spent) =
      targetHadamardOriginalPadEquiv v π wire (b.hadamard i) (old,fresh) at hReindex
    have hMeasured : Equiv.cast (congrArg TargetGatePadCut.Spent e) spent =
        (targetHadamardOriginalPadEquiv v π wire (b.hadamard i) (old,fresh)).2 :=
      (Prod.mk.inj hReindex).2
    rw [cvqcPrivate4_targetCompiledLiteralGateCheck_on π split tracks cap b step raw i old p (.h wire) hg]
    have hTest := targetCompiledNativeGateGuard_hadamard π split tracks b path i wire hg spent
    dsimp only at hTest
    rw [hMeasured] at hTest
    have hClock := targetReadRound_hadamard lam C i wire hg
    have hWidth := fits _ (List.getElem?_eq_some_iff.mp hClock).choose
    rw [targetReadPadWidth,hClock,targetRoundPadWidth] at hWidth
    have hFits : 2*(3*7^v) ≤ ((List.ofFn (raw (targetReadGateStart lam C i.val))).take cap).length := by
      rw [show 2*(3*7^v) = 1*(3*7^v+3*7^v) by ring]
      exact hWidth
    have hLocal := targetNativePauliPath_hadamard π cap b output step msg raw i wire hg old fresh.1 fresh.2 hFits
    refine hTest.trans (hLocal.trans ?_)
    rw [if_pos hFits]
    rfl
  | ccz a d e =>
    let op := ![a,d,e]
    let operand := targetCCZOperandEmbedding lam C i op hg
    let eq := targetCompiledGatePadCut_ccz π split tracks b i op hg
    let fresh : TargetCCZPhysicalFreshPads v := cast (congrArg TargetGatePadCut.Fresh eq) p
    let key := targetCCZSelectedGateKeys operand (padComponents _ ∘ old) fresh
    have hKey (j : Fin 3) : key (.inl (Fin.natAdd 3 j)) = padComponents _ (old (op j)) :=
      targetCCZSelectedGateKeys_old operand (padComponents _ ∘ old) fresh j
    have hFresh : targetCCZPhysicalFreshPads key = fresh :=
      targetCCZSelectedGateKeys_fresh operand (padComponents _ ∘ old) fresh
    let next := (targetCCZCompletePadCut operand split tracks π (b.order i) (b.ccz i)).reindex (old,fresh)
    have hReindex := targetGatePadCut_reindex_cast eq old p
    change ((cut.reindex (old,p)).1,cast (congrArg TargetGatePadCut.Spent eq) spent) = next at hReindex
    have hMeasured : Equiv.cast (congrArg TargetGatePadCut.Spent eq) spent = next.2 :=
      (Prod.mk.inj hReindex).2
    rw [cvqcPrivate4_targetCompiledLiteralGateCheck_on π split tracks cap b step raw i old p (.ccz a d e) hg]
    have hTest := targetCompiledNativeGateGuard_ccz π split tracks b path i a d e hg spent
    dsimp only at hTest
    rw [hMeasured] at hTest
    have hLocal := targetNativePauliPath_ccz π cap b output step msg raw split tracks i op hg key old hKey
    dsimp only at hLocal
    rw [hFresh] at hLocal
    exact hTest.trans hLocal.symm

private theorem cvqcPrivate4_targetOriginalPadTapePasses_congr {K : Type} (cut : ℕ → TargetGatePadCut K)
    (left right : ∀ i, K → (cut i).Fresh → Prop) (k h : ℕ) (p : K × targetFreshPadSuffix cut k h)
    (hLocal : ∀ i, k ≤ i → i < k+h → ∀ old fresh, left i old fresh ↔ right i old fresh) :
    targetOriginalPadTapePasses cut left k h p ↔ targetOriginalPadTapePasses cut right k h p := by
  induction h generalizing k with
  | zero => rfl
  | succ h ih =>
    let next := (cut k).reindex (p.1,p.2.1)
    exact and_congr (hLocal k le_rfl (by omega) p.1 p.2.1)
      (ih (k+1) (next.1,p.2.2) (fun i ha hb => hLocal i (by omega) (by omega)))

/-- The exact complete original uniform tape tests the literal native
decoders on the evolving live keys and the original terminal replies. -/
theorem targetOriginalNativeReadPadTapeEquiv_literalGuard {v lam n : ℕ} {C : TargetCircuit}
    (hOut : C.outW.Nodup) (π : Equiv.Perm (Positions v))
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (cap : ℕ) (b : TargetPadRefinement lam C) (output : Qubits C.outW.length)
    (step : ℕ → RoundStep n) (msg : ℕ → Str) (raw : ∀ k, Qubits (step k).outW.length)
    (fits : ∀ k < (targetReadRounds lam C).length, targetReadPadWidth v lam C k ≤ ((List.ofFn (raw k)).take cap).length)
    (p : (Fin (cvqcPrivate4_Width lam C) → cvqcPrivate4_PadPair v) × targetFreshPadSuffix (targetCompiledGatePadCut π split tracks b) 0 (cvqcPrivate4_Last lam C)) :
    let cut := targetCompiledGatePadCut π split tracks b
    let final := targetOriginalPadTapeEquiv cut 0 (cvqcPrivate4_Last lam C) p
    let path := targetNativePauliPath π cap b output step msg raw
    let start := targetReadGateStart lam C (cvqcPrivate4_Last lam C)
    path.passes 0 (targetReadRounds lam C).length (targetOriginalNativeReadPadTapeEquiv hOut π split tracks b p).1 ↔
      targetOriginalPadTapePasses cut (targetCompiledLiteralGateCheck π split tracks cap b step raw) 0 (cvqcPrivate4_Last lam C) p ∧
      ∀ j : Fin C.outW.length, let reply := (List.ofFn (raw (start+j.val))).take cap
        MeasurementBasis.z.decode v π (padComponents _ (final.1 (targetOutputSelection lam C hOut j)))
          (nativeRawPacket (reports := 1) (fun r => reply.getD r.val false) 0) = some (output j) := by
  intro cut final path start
  refine (targetOriginalNativeReadPadTapeEquiv_passes hOut π split tracks b path p).trans ?_
  apply and_congr
  · refine (targetSpentPadSuffixPasses_of_original cut
      (targetCompiledNativeGateGuard π split tracks b path) 0 (cvqcPrivate4_Last lam C) p).trans ?_
    apply cvqcPrivate4_targetOriginalPadTapePasses_congr
    intro i _ hi old fresh
    exact targetCompiledLiteralGateCheck_spent π split tracks cap b output step msg raw fits
      ⟨i, by simpa only [Nat.zero_add] using hi⟩ old fresh
  · refine (targetTerminalPadReadEquiv_passes lam C hOut path final.1).trans ?_
    apply forall_congr'
    intro j
    let i := Fin.cast (targetTerminalWires_length lam C).symm j
    let k := start+j.val
    have hClock := targetReadRound_terminal lam C i
    have hWidth := fits k (List.getElem?_eq_some_iff.mp hClock).choose
    change targetReadPadWidth v lam C (targetReadGateStart lam C (cvqcPrivate4_Last lam C)+i.val) ≤ _ at hWidth
    rw [targetReadPadWidth,hClock,targetRoundPadWidth] at hWidth
    have hDecode := targetNativePauliPath_terminal π cap b output step msg raw i
      (final.1 (targetOutputSelection lam C hOut j)) hWidth
    have hIdx : Fin.cast (targetTerminalWires_length lam C) i = j := Fin.ext rfl
    have hWidth' : 3*7^v ≤
        ((List.ofFn (raw (targetReadGateStart lam C (cvqcPrivate4_Last lam C)+i.val))).take cap).length := hWidth
    refine hDecode.trans ?_
    rw [if_pos hWidth',hIdx]
    rfl

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetSelectedPadTrace


set_option autoImplicit false
set_option maxHeartbeats 2250000
set_option maxRecDepth 11000
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity RealCompilerLayout TrapCode CCZInjection Distillation NativeFixedTranscript TriorthogonalCCZ
open scoped Classical

private abbrev cvqcPrivate5_Last (lam : ℕ) (C : TargetCircuit) := (compiledTargetWord lam C).length
private abbrev cvqcPrivate5_Width (lam : ℕ) (C : TargetCircuit) := ambientWidth C.n (targetTicketBits lam C)

private theorem cvqcPrivate5_targetOriginalPadTapePasses_cast {K : Type} (cut : ℕ → TargetGatePadCut K)
    (test : ∀ i, K → (cut i).Fresh → Prop) (i h h' : ℕ) (e : h = h') (live : K) (fresh : targetFreshPadSuffix cut i h) :
    targetOriginalPadTapePasses cut test i h (live,fresh) ↔
      targetOriginalPadTapePasses cut test i h' (live,cast (congrArg (targetFreshPadSuffix cut i) e) fresh) := by
  cases e
  rfl

/-- The strict gate decoder tests the live keys produced by exactly
the preceding original gate updates, and the original fresh entry at
this cut. -/
theorem targetOriginalPadTapePasses_at {v lam : ℕ} {C : TargetCircuit}
    (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (b : TargetPadRefinement lam C) (p : OriginalTargetPadTape π split tracks b)
    (test : ∀ i, (Fin (cvqcPrivate5_Width lam C) → Report v × Report v) → (targetCompiledGatePadCut π split tracks b i).Fresh → Prop)
    (accepted : targetOriginalPadTapePasses (targetCompiledGatePadCut π split tracks b) test 0 (cvqcPrivate5_Last lam C) p)
    (i : Fin (cvqcPrivate5_Last lam C)) :
    let s := targetGatePadStateAt π split tracks b p i.val i.isLt.le
    test i.val s.live (s.openFuture i).1 := by
  intro s
  let cut := targetCompiledGatePadCut π split tracks b
  have hSplit (k : Fin (cvqcPrivate5_Last lam C)) (t : TargetGatePadState π split tracks b k.val) :
      targetOriginalPadTapePasses cut test k.val (cvqcPrivate5_Last lam C-k.val) (t.live,t.future) ↔
        test k.val t.live (t.openFuture k).1 ∧ targetOriginalPadTapePasses cut test (k.val+1)
          (cvqcPrivate5_Last lam C-(k.val+1)) ((t.advance k).live,(t.advance k).future) :=
    cvqcPrivate5_targetOriginalPadTapePasses_cast cut test k.val _ _ (targetGateRemaining_succ k) t.live t.future
  have hRemain (k : ℕ) (hk : k ≤ cvqcPrivate5_Last lam C) :
      let t := targetGatePadStateAt π split tracks b p k hk
      targetOriginalPadTapePasses cut test k (cvqcPrivate5_Last lam C-k) (t.live,t.future) := by
    induction k with
    | zero => exact accepted
    | succ k ih =>
      let j : Fin (cvqcPrivate5_Last lam C) := ⟨k,hk⟩
      let pre := targetGatePadStateAt π split tracks b p k j.isLt.le
      exact ((hSplit j pre).mp (ih j.isLt.le)).2
  exact ((hSplit i s).mp (hRemain i.val i.isLt.le)).1

/-- Prescribing the strict check at every reached key-tape boundary
is equivalent to passing the entire original gate tape. -/
theorem targetOriginalPadTapePasses_iff_at {v lam : ℕ} {C : TargetCircuit}
    (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (b : TargetPadRefinement lam C) (p : OriginalTargetPadTape π split tracks b)
    (test : ∀ i, (Fin (cvqcPrivate5_Width lam C) → Report v × Report v) → (targetCompiledGatePadCut π split tracks b i).Fresh → Prop) :
    targetOriginalPadTapePasses (targetCompiledGatePadCut π split tracks b) test 0 (cvqcPrivate5_Last lam C) p ↔
      ∀ i : Fin (cvqcPrivate5_Last lam C), let s := targetGatePadStateAt π split tracks b p i.val i.isLt.le
        test i.val s.live (s.openFuture i).1 := by
  refine ⟨fun h i => targetOriginalPadTapePasses_at π split tracks b p test h i,?_⟩
  intro hAll
  let cut := targetCompiledGatePadCut π split tracks b
  let valid (k : ℕ) (hk : k ≤ cvqcPrivate5_Last lam C) :=
    let s := targetGatePadStateAt π split tracks b p k hk
    targetOriginalPadTapePasses cut test k (cvqcPrivate5_Last lam C-k) (s.live,s.future)
  have hLast : valid (cvqcPrivate5_Last lam C) le_rfl := by
    let s := targetGatePadStateAt π split tracks b p (cvqcPrivate5_Last lam C) le_rfl
    refine (cvqcPrivate5_targetOriginalPadTapePasses_cast cut test (cvqcPrivate5_Last lam C) _ _ (Nat.sub_self _) s.live s.future).mpr ?_
    trivial
  have hPrior (k : ℕ) (hk : k < cvqcPrivate5_Last lam C) (hNext : valid (k+1) hk) : valid k hk.le := by
    let i : Fin (cvqcPrivate5_Last lam C) := ⟨k,hk⟩
    let s := targetGatePadStateAt π split tracks b p k hk.le
    exact (cvqcPrivate5_targetOriginalPadTapePasses_cast cut test k _ _ (targetGateRemaining_succ i) s.live s.future).mpr
      ⟨hAll i,hNext⟩
  exact Nat.decreasingInduction (motive := valid) hPrior hLast (Nat.zero_le _)

theorem targetCompiledLiteralGateCheck_at {v lam n : ℕ} {C : TargetCircuit}
    (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (cap : ℕ) (b : TargetPadRefinement lam C) (step : ℕ → RoundStep n) (raw : ∀ k, Qubits (step k).outW.length)
    (i : Fin (cvqcPrivate5_Last lam C)) (s : TargetGatePadState π split tracks b i.val)
    (g : RealInstr (cvqcPrivate5_Width lam C)) (hGate : (compiledTargetWord lam C)[i] = g) :
    targetCompiledLiteralGateCheck π split tracks cap b step raw i.val s.live (s.openFuture i).1 =
      targetCompiledLiteralGateCheckAt π split tracks cap b step raw i s.live (s.openFuture i).1 g hGate := by
  cases hGate
  rw [targetCompiledLiteralGateCheck,dif_pos i.isLt]
  cases i
  rfl

/-- The successful original H test is the literal Bell decoder, and
its pad-tape successor writes the old chart's exact corrected frame. -/
theorem targetGatePadState_hadamard {v lam n : ℕ} {C : TargetCircuit}
    (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (cap : ℕ) (b : TargetPadRefinement lam C) (step : ℕ → RoundStep n) (raw : ∀ k, Qubits (step k).outW.length)
    (i : Fin (cvqcPrivate5_Last lam C)) (wire : Fin (cvqcPrivate5_Width lam C)) (hGate : (compiledTargetWord lam C)[i] = .h wire)
    (s : TargetGatePadState π split tracks b i.val)
    (hCheck : targetCompiledLiteralGateCheck π split tracks cap b step raw i.val s.live (s.openFuture i).1) :
    let fresh : (Report v × Report v) × (Report v × Report v) := cast (congrArg TargetGatePadCut.Fresh
      (targetCompiledGatePadCut_hadamard π split tracks b i wire hGate)) (s.openFuture i).1
    let r := (List.ofFn (raw (targetReadGateStart lam C i.val))).take cap
    let label := b.hadamard i
    decodeBell v π (padComponents _ (s.live wire)) (padComponents _ fresh.1)
      (nativeBellRawPair (pairs := 1) (fun j => r.getD j.val false) 0) = some label ∧
    padComponents _ ∘ (s.advance i).live = Function.update (padComponents _ ∘ s.live) wire
      (absorbLogicalFrame π (padComponents _ fresh.2) label.1 label.2) := by
  intro fresh r label
  have h := targetCompiledLiteralGateCheck_at π split tracks cap b step raw i s (.h wire) hGate
  have hDecode := h.mp hCheck
  refine ⟨hDecode,?_⟩
  let e := targetCompiledGatePadCut_hadamard π split tracks b i wire hGate
  have hLive := congrArg Prod.fst (targetGatePadCut_reindex_cast e s.live (s.openFuture i).1)
  change (s.advance i).live = (targetHadamardOriginalPadEquiv v π wire label (s.live,fresh)).1 at hLive
  rw [hLive]
  exact targetHadamardOriginalPadEquiv_live v π wire label s.live fresh.1 fresh.2

/-- The complete original CCZ strict decoder reads the physical fresh
key entry at its own gate, in the selected member's native role order. -/
theorem targetGatePadState_ccz {v lam n : ℕ} {C : TargetCircuit}
    (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (cap : ℕ) (b : TargetPadRefinement lam C) (step : ℕ → RoundStep n) (raw : ∀ k, Qubits (step k).outW.length)
    (i : Fin (cvqcPrivate5_Last lam C)) (a d e : Fin (cvqcPrivate5_Width lam C)) (hGate : (compiledTargetWord lam C)[i] = .ccz a d e)
    (s : TargetGatePadState π split tracks b i.val)
    (hCheck : targetCompiledLiteralGateCheck π split tracks cap b step raw i.val s.live (s.openFuture i).1) :
    let op := ![a,d,e]
    let operand := targetCCZOperandEmbedding lam C i op hGate
    let cut := targetCCZCompletePadCut operand split tracks π (b.order i) (b.ccz i)
    let fresh : TargetCCZPhysicalFreshPads v := cast (congrArg TargetGatePadCut.Fresh
      (targetCompiledGatePadCut_ccz π split tracks b i op hGate)) (s.openFuture i).1
    let member := orderedNativeUseMembers (useDecodedBit (b.ccz i).2.2) (b.order i)
    let keys := targetCCZOriginalUsePads tracks member (targetCCZSelectedGateKeys operand (padComponents _ ∘ s.live) fresh)
    let k := targetReadGateStart lam C i.val
    decodeNativeUse split tracks π (originalNativeUseAux keys) (originalNativeUseKeys keys)
      (targetCCZNativeRawTape v cap (fun j => (step (k+j.val)).outW.length) (fun j => raw (k+j.val))) = some (b.ccz i) ∧
      (s.advance i).live = (cut.reindex (s.live,fresh)).1 := by
  intro op operand cut fresh member keys k
  have h := targetCompiledLiteralGateCheck_at π split tracks cap b step raw i s (.ccz a d e) hGate
  refine ⟨h.mp hCheck,?_⟩
  exact congrArg Prod.fst (targetGatePadCut_reindex_cast
    (targetCompiledGatePadCut_ccz π split tracks b i op hGate) s.live (s.openFuture i).1)

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetOrderHighWeight


set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8900
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms TrapCode CCZInjection Distillation NativeFixedTranscript RealCompilerLayout
open scoped Classical

private abbrev cvqcPrivate6_Orders (lam : ℕ) (C : TargetCircuit) := (TargetCCZIndex lam C × Fin 3) → Bool

/-- The first high target packet is charged once after summing the
original private target gadget orders. Strict trajectories can affect the
physical selectors, and their weights may depend on every private order. -/
theorem targetCCZOrderSelectors_firstHigh_le_mean {n v : ℕ} {D : Type*} [Fintype D]
    (lam : ℕ) (C : TargetCircuit) (step : ℕ → RoundStep n)
    (decoded : D → Fin (compiledTargetWord lam C).length → UseDecodedRecord)
    (mass : cvqcPrivate6_Orders lam C → NativePacketPauliHistory (targetReadPadWidth v lam C) step (targetReadRounds lam C).length → ℝ)
    (weight : cvqcPrivate6_Orders lam C → Equiv.Perm (Positions v) →
      NativePacketPauliHistory (targetReadPadWidth v lam C) step (targetReadRounds lam C).length → D → ℝ)
    (hMass : ∀ s q, 0 ≤ mass s q)
    (hPlain : ∀ s π q, (∑ d, weight ((targetCCZOrderSelectorsEquiv lam C (decoded d)).symm s) π q d) ≤ 1)
    (hTrap : ∀ o π q d r, targetNativeHistoryFirstHigh v lam C step q = some r →
      ¬ r.support.map π.symm.toEmbedding ⊆ r.basis.unchecked → weight o π q d = 0)
    (B : ℝ) (hBudget : (Fintype.card (cvqcPrivate6_Orders lam C) : ℝ)⁻¹ * (∑ s, ∑ q, mass s q) ≤ B) :
    let firstHigh := targetNativeHistoryFirstHigh v lam C step
    (Fintype.card (Equiv.Perm (Positions v)) : ℝ)⁻¹ *
        ((Fintype.card (cvqcPrivate6_Orders lam C) : ℝ)⁻¹ * ∑ o : cvqcPrivate6_Orders lam C, ∑ π : Equiv.Perm (Positions v),
          ∑ q : NativePacketPauliHistory (targetReadPadWidth v lam C) step (targetReadRounds lam C).length,
          if (firstHigh q).isSome then ∑ d, mass (targetCCZOrderSelectorsEquiv lam C (decoded d) o) q * weight o π q d
          else 0) ≤ (2 / 3 : ℝ) ^ (3^v) * B := by
  intro firstHigh
  let Hist := NativePacketPauliHistory (targetReadPadWidth v lam C) step (targetReadRounds lam C).length
  let check (q : Hist) (π : Equiv.Perm (Positions v)) : Prop :=
    ∃ r, firstHigh q = some r ∧ r.support.map π.symm.toEmbedding ⊆ r.basis.unchecked
  let checkedMass (s : cvqcPrivate6_Orders lam C) (π : Equiv.Perm (Positions v)) (q : Hist) :=
    if check q π then mass s q else 0
  have hPoint (o : cvqcPrivate6_Orders lam C) (π : Equiv.Perm (Positions v)) (q : Hist) :
      (if (firstHigh q).isSome then ∑ d, mass (targetCCZOrderSelectorsEquiv lam C (decoded d) o) q * weight o π q d
          else 0) = ∑ d, checkedMass (targetCCZOrderSelectorsEquiv lam C (decoded d) o) π q * weight o π q d := by
    cases hr : firstHigh q with
    | none =>
      have hNo : ¬ check q π := by simp [check,hr]
      simp [checkedMass,hNo]
    | some r =>
      by_cases hPass : r.support.map π.symm.toEmbedding ⊆ r.basis.unchecked
      · have hp : check q π := ⟨r,hr,hPass⟩
        simp [checkedMass,hp]
      · have hp : ¬ check q π := by simp [check,hr,hPass]
        have hz : ∀ d, weight o π q d = 0 := fun d => hTrap o π q d r hr hPass
        simp [hz]
  simp only [hPoint]
  let P := Equiv.Perm (Positions v)
  let S := cvqcPrivate6_Orders lam C
  let δ := (2 / 3 : ℝ) ^ (3^v)
  let c := (Fintype.card P : ℝ)
  let checkSum (s : S) (h : P × Hist) := checkedMass s h.1 h.2
  let W (o : S) (h : P × Hist) (d : D) := weight o h.1 h.2 d
  have hCheckedNonneg (s : S) (π : P) (q : Hist) : 0 ≤ checkedMass s π q :=
    by unfold checkedMass; split <;> first | exact hMass s q | exact le_rfl
  have hc : 0 < c := by
    change 0 < (Fintype.card P : ℝ)
    exact_mod_cast (Fintype.card_pos_iff.mpr (show Nonempty P from ⟨Equiv.refl _⟩))
  have hOne (s : S) : c⁻¹ * (∑ π : P,
      ∑ q : NativePacketPauliHistory (targetReadPadWidth v lam C) step (targetReadRounds lam C).length,
        checkedMass s π q) ≤ δ * ∑ q, mass s q := by
    have hLocal := nativePacketFirstHigh_mass_le firstHigh (fun q π => checkedMass s π q) (mass s)
      (hMass s) (fun q π => by unfold checkedMass; split <;> first | exact le_rfl | exact hMass s q)
      (fun q π r hr hHit => by
        unfold checkedMass
        have hNo : ¬ check q π := by simp [check,hr,hHit]
        rw [if_neg hNo])
    have hRemove (π : P) (q : Hist) : (if (firstHigh q).isSome then checkedMass s π q else 0) = checkedMass s π q := by
      cases hr : firstHigh q with
      | none => simp [hr,checkedMass,check]
      | some _ => rfl
    simp only [hRemove] at hLocal
    exact hLocal
  have hBound (s : S) : (∑ h : P × NativePacketPauliHistory (targetReadPadWidth v lam C) step
      (targetReadRounds lam C).length, checkSum s h) ≤ c * (δ * ∑ q, mass s q) := by
    rw [Fintype.sum_prod_type]
    exact (inv_mul_le_iff₀ hc).mp (hOne s)
  have hMean : (Fintype.card S : ℝ)⁻¹ * (∑ s : S, ∑ h : P × NativePacketPauliHistory
      (targetReadPadWidth v lam C) step (targetReadRounds lam C).length, checkSum s h) ≤ c * (δ * B) := by
    calc
      _ ≤ (Fintype.card S : ℝ)⁻¹ * (∑ s : S, c * (δ * ∑ q, mass s q)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ => hBound s) (by positivity)
      _ = c * (δ * ((Fintype.card S : ℝ)⁻¹ * (∑ s : S, ∑ q, mass s q))) := by
        simp only [← Finset.mul_sum]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hBudget (by positivity)) hc.le
  have hTotal := targetCCZOrderSelectors_reference_le_mean (H := P × NativePacketPauliHistory
    (targetReadPadWidth v lam C) step (targetReadRounds lam C).length) lam C decoded checkSum W
    (fun s h => hCheckedNonneg s h.1 h.2) (fun s h => hPlain s h.1 h.2) (c * (δ * B)) hMean
  change c⁻¹ * ((Fintype.card S : ℝ)⁻¹ * ∑ o : S, ∑ π : P,
    ∑ q : NativePacketPauliHistory (targetReadPadWidth v lam C) step (targetReadRounds lam C).length, ∑ d,
    checkedMass (targetCCZOrderSelectorsEquiv lam C (decoded d) o) π q * weight o π q d) ≤ δ * B
  simp only [W,checkSum,Fintype.sum_prod_type] at hTotal
  exact (inv_mul_le_iff₀ hc).mpr hTotal

theorem targetCCZOrderSelectors_firstHigh_le {n v : ℕ} {D : Type*} [Fintype D]
    (lam : ℕ) (C : TargetCircuit) (step : ℕ → RoundStep n)
    (decoded : D → Fin (compiledTargetWord lam C).length → UseDecodedRecord)
    (mass : cvqcPrivate6_Orders lam C → NativePacketPauliHistory (targetReadPadWidth v lam C) step (targetReadRounds lam C).length → ℝ)
    (weight : cvqcPrivate6_Orders lam C → Equiv.Perm (Positions v) →
      NativePacketPauliHistory (targetReadPadWidth v lam C) step (targetReadRounds lam C).length → D → ℝ)
    (hMass : ∀ s q, 0 ≤ mass s q)
    (hPlain : ∀ s π q, (∑ d, weight ((targetCCZOrderSelectorsEquiv lam C (decoded d)).symm s) π q d) ≤ 1)
    (hTrap : ∀ o π q d r, targetNativeHistoryFirstHigh v lam C step q = some r →
      ¬ r.support.map π.symm.toEmbedding ⊆ r.basis.unchecked → weight o π q d = 0)
    (B : ℝ) (hBudget : ∀ s, ∑ q, mass s q ≤ B) :
    let firstHigh := targetNativeHistoryFirstHigh v lam C step
    (Fintype.card (Equiv.Perm (Positions v)) : ℝ)⁻¹ *
        ((Fintype.card (cvqcPrivate6_Orders lam C) : ℝ)⁻¹ * ∑ o : cvqcPrivate6_Orders lam C, ∑ π : Equiv.Perm (Positions v),
          ∑ q : NativePacketPauliHistory (targetReadPadWidth v lam C) step (targetReadRounds lam C).length,
          if (firstHigh q).isSome then ∑ d, mass (targetCCZOrderSelectorsEquiv lam C (decoded d) o) q * weight o π q d
          else 0) ≤ (2 / 3 : ℝ) ^ (3^v) * B :=
  targetCCZOrderSelectors_firstHigh_le_mean lam C step decoded mass weight hMass hPlain hTrap B
    (targetCCZPhysicalSelectorMean_le _ B hBudget)

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetCounterfactualPath


set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 9000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity RealCompilerLayout TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical

private theorem cvqcPrivate7_targetRoundNativeSelector_eq_of_reports (v cap : ℕ) (round : Option TargetReadRound)
    {l r : ℕ} (a : Qubits l) (b : Qubits r) (h : List.ofFn a = List.ofFn b) :
    targetRoundNativeSelector v cap round a = targetRoundNativeSelector v cap round b := by
  have e : l = r := by simpa only [List.length_ofFn] using congrArg List.length h
  cases e
  exact congrArg (targetRoundNativeSelector v cap round) (List.ofFn_injective h)

private theorem NativePacketReadPath.cvqcPrivate7_passes_of_selected {n : ℕ} {m : ℕ → ℕ}
    (left right : NativePacketReadPath n m) (k h : ℕ) (p : FutureUseMasks m k h)
    (hSelected : ∀ j, k ≤ j → j < k+h → left.select j (left.raw j) = right.select j (right.raw j))
    (hAccepted : ∀ j, k ≤ j → j < k+h → left.accept j = right.accept j) :
    left.passes k h p ↔ right.passes k h p := by
  induction h generalizing k with
  | zero => rfl
  | succ h ih =>
    change (left.select k (left.raw k)+p.1.1 ∈ left.accept k ∧ left.passes (k+1) h p.2) ↔
      (right.select k (right.raw k)+p.1.1 ∈ right.accept k ∧ right.passes (k+1) h p.2)
    rw [hSelected k le_rfl (by omega),hAccepted k le_rfl (by omega)]
    exact and_congr Iff.rfl (ih (k+1) p.2 (fun j hj hk => hSelected j (by omega) (by omega))
      (fun j hj hk => hAccepted j (by omega) (by omega)))

/-- Fixing the actual native outcomes fixes every strict target pad
test, even when the earlier raw prefix and subsequent callbacks vary. -/
theorem targetNativePauliPath_adaptive_passes_prefix_congr {v lam : ℕ} {C : TargetCircuit}
    (π : Equiv.Perm (Positions v)) (cap : ℕ) (b : TargetPadRefinement lam C) (output : Qubits C.outW.length)
    (P : Prover) (left right : Transcript → Str) (start : ℕ)
    (a : Path P start (targetReadRounds lam C).length) (past past' : Transcript)
    (p : FutureUseMasks (targetReadPadWidth v lam C) 0 (targetReadRounds lam C).length) :
    let L := targetNativePauliPath_adaptive π cap b output P left start a past
    let R := targetNativePauliPath_adaptive π cap b output P right start a past'
    L.passes 0 (targetReadRounds lam C).length p ↔ R.passes 0 (targetReadRounds lam C).length p := by
  intro L R
  let count := (targetReadRounds lam C).length
  have hRaw := adaptiveRecords_raw_eq P left right start count a past past'
  have hGet (old : Transcript) (rows : List (RoundRecord P.n)) (j : ℕ) :
      ((old++rows.map Prod.snd).getD (old.length+j) ([],[])).2 = (rows.map (Prod.snd ∘ Prod.snd)).getD j [] := by
    rw [List.getD_eq_getElem?_getD,List.getElem?_append_right (Nat.le_add_right ..),Nat.add_sub_cancel_left,
      List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_map]
    cases rows[j]? <;> rfl
  have hTable (j : ℕ) (hj : j < count) : List.ofFn (L.raw j) = List.ofFn (R.raw j) := by
    calc
      _ = ((past++(adaptiveRecords P left start count a past).map Prod.snd).getD (past.length+j) ([],[])).2 :=
        NativePacketPathFields.adaptive_raw_at P left start count a past j hj
      _ = ((adaptiveRecords P left start count a past).map (Prod.snd ∘ Prod.snd)).getD j [] := hGet _ _ _
      _ = ((adaptiveRecords P right start count a past').map (Prod.snd ∘ Prod.snd)).getD j [] :=
        congrArg (fun words : List Str => words.getD j []) hRaw
      _ = ((past'++(adaptiveRecords P right start count a past').map Prod.snd).getD (past'.length+j) ([],[])).2 :=
        (hGet _ _ _).symm
      _ = _ := (NativePacketPathFields.adaptive_raw_at P right start count a past' j hj).symm
  apply NativePacketReadPath.cvqcPrivate7_passes_of_selected L R
  · intro j _ hj
    have he := hTable j (by simpa only [Nat.zero_add] using hj)
    exact cvqcPrivate7_targetRoundNativeSelector_eq_of_reports v cap ((targetReadRounds lam C)[j]?) (L.raw j) (R.raw j) he
  · intro j _ _
    rfl

/-- Strict tests on the same raw path agree under a change of callback. -/
theorem targetNativePauliPath_adaptive_passes_replay {v lam : ℕ} {C : TargetCircuit}
    (π : Equiv.Perm (Positions v)) (cap : ℕ) (b : TargetPadRefinement lam C) (output : Qubits C.outW.length)
    (P : Prover) (left right : Transcript → Str) (start : ℕ)
    (a : Path P start (targetReadRounds lam C).length) (past : Transcript)
    (p : FutureUseMasks (targetReadPadWidth v lam C) 0 (targetReadRounds lam C).length) :
    let L := targetNativePauliPath_adaptive π cap b output P left start a past
    let R := targetNativePauliPath_adaptive π cap b output P right start a past
    L.passes 0 (targetReadRounds lam C).length p ↔ R.passes 0 (targetReadRounds lam C).length p :=
  targetNativePauliPath_adaptive_passes_prefix_congr π cap b output P left right start a past past p

/-- Compatibility with the full-horizon target pad comparison. -/
theorem targetNativePauliPath_adaptive_passes_eq {v lam : ℕ} {C : TargetCircuit}
    (π : Equiv.Perm (Positions v)) (cap : ℕ) (b : TargetPadRefinement lam C) (output : Qubits C.outW.length)
    (P : Prover) (left right : Transcript → Str) (start : ℕ)
    (a : Path P start (targetReadRounds lam C).length) (past : Transcript)
    (_hLen : start+(targetReadRounds lam C).length ≤ P.steps.length)
    (p : FutureUseMasks (targetReadPadWidth v lam C) 0 (targetReadRounds lam C).length) :
    let L := targetNativePauliPath_adaptive π cap b output P left start a past
    let R := targetNativePauliPath_adaptive π cap b output P right start a past
    L.passes 0 (targetReadRounds lam C).length p ↔ R.passes 0 (targetReadRounds lam C).length p :=
  targetNativePauliPath_adaptive_passes_replay π cap b output P left right start a past p

/-- On one native raw history, replace the actual private callback with
the same physical commands on strict support. Outside strict support
both original uniform-pad contributions vanish. -/
theorem targetNativePauliPath_adaptive_guardedBorn_eq {v lam : ℕ} {C : TargetCircuit}
    (π : Equiv.Perm (Positions v)) (cap : ℕ) (b : TargetPadRefinement lam C) (output : Qubits C.outW.length)
    (P : Prover) (left right : Transcript → Str) (start : ℕ)
    (a : Path P start (targetReadRounds lam C).length) (past : Transcript)
    (hLen : start+(targetReadRounds lam C).length ≤ P.steps.length)
    (p : FutureUseMasks (targetReadPadWidth v lam C) 0 (targetReadRounds lam C).length) (ψ : QState P.n) :
    let count := (targetReadRounds lam C).length
    let L := targetNativePauliPath_adaptive π cap b output P left start a past
    let R := targetNativePauliPath_adaptive π cap b output P right start a past
    let full := past ++ (adaptiveRecords P left start count a past).map Prod.snd
    (L.passes 0 count p → ∀ j < count, left (full.take (past.length+j)) = right (full.take (past.length+j))) →
    (if L.passes 0 count p then bornWeight (adaptivePath P left start count a past ψ).2 else 0) =
      (if R.passes 0 count p then bornWeight (adaptivePath P right start count a past ψ).2 else 0) := by
  intro count L R full hCommand
  have hGuard := targetNativePauliPath_adaptive_passes_eq π cap b output P left right start a past hLen p
  change L.passes 0 count p ↔ R.passes 0 count p at hGuard
  by_cases h : L.passes 0 count p
  · rw [if_pos h,if_pos (hGuard.mp h),adaptivePath_eq_of_prefixCommand P left right start count a past ψ (hCommand h)]
  · rw [if_neg h,if_neg (fun yes => h (hGuard.mpr yes))]

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetSelectedCCZKeys


set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 9000

namespace QSampVerif

open QAlgorithms.Complexity TrapCode CCZInjection Distillation TriorthogonalCCZ

/-- The incoming selected magic packets and untouched auxiliaries of
the actual typed CCZ request, together with the prior live data,
reconstruct the original complete fresh-key coordinate exactly. -/
theorem targetCCZBankKey_selectedGateKeys {v n base height ambient : ℕ} {roster : List Str}
    {R : TargetCCZAuxiliaryBank v base height roster} {incoming : Fin 6 → Str}
    (G : TargetCCZInjectionGeometry R incoming ambient) (fallback : Fin 6 → NativeRosterKeyOrigin v roster)
    (keys : RegisterKeys v 6) (operand : Fin 3 ↪ Fin n) (old : RegisterKeys v n)
    (fresh : TargetCCZPhysicalFreshPads v)
    (hMagic : ∀ r : Fin 3, keys (r.castAdd 3) = padComponents _ (fresh.1 r))
    (hData : ∀ r : Fin 3, keys (Fin.natAdd 3 r) = old (operand r))
    (hAux : ∀ p : TargetCCZAuxPacket, let origin := R.keyOrigin p
      nativePreparedPacketKeys origin.kind v origin.bank origin.first origin.height origin.row = padComponents _ (fresh.2 p)) :
    targetCCZBankKey G fallback (targetCCZInitialKeyState G.incomingPlace keys) =
      targetCCZSelectedGateKeys operand old fresh := by
  funext p
  rw [targetCCZBankKey_initial]
  cases p with
  | inr p => exact hAux p
  | inl r =>
    obtain ⟨r,rfl⟩ := (finSumFinEquiv : Fin 3 ⊕ Fin 3 ≃ Fin 6).surjective r
    cases r with
    | inl r =>
      change keys (r.castAdd 3) = Fin.append (padComponents _ ∘ fresh.1) (old ∘ operand) (r.castAdd 3)
      rw [Fin.append_left]
      exact hMagic r
    | inr r =>
      change keys (Fin.natAdd 3 r) = Fin.append (padComponents _ ∘ fresh.1) (old ∘ operand) (Fin.natAdd 3 r)
      rw [Fin.append_right]
      exact hData r

/-- On a CCZ gate fed by its original tape entry, the selected decoder
and the survivors use exactly the pad cut that defines the clear path. -/
theorem targetCCZSelectedOriginalPads_eq_gate {v n base height ambient : ℕ} {roster : List Str}
    {R : TargetCCZAuxiliaryBank v base height roster} {incoming : Fin 6 → Str}
    (G : TargetCCZInjectionGeometry R incoming ambient) (fallback : Fin 6 → NativeRosterKeyOrigin v roster)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (order : Fin 3 → Bool) (decoded : UseDecodedRecord) (keys : RegisterKeys v 6) (operand : Fin 3 ↪ Fin n)
    (old : Fin n → Report v × Report v) (fresh : TargetCCZPhysicalFreshPads v)
    (hKey : targetCCZBankKey G fallback (targetCCZInitialKeyState G.incomingPlace keys) =
      targetCCZSelectedGateKeys operand (padComponents _ ∘ old) fresh) :
    let member := orderedNativeUseMembers (useDecodedBit decoded.2.2) order
    let b := targetCCZSelectedOriginalPads G fallback tracks member keys
    b = targetCCZOriginalUsePads tracks member (targetCCZSelectedGateKeys operand (padComponents _ ∘ old) fresh) ∧
    (padComponents _ ∘ ((targetCCZCompletePadCut operand split tracks π order decoded).reindex (old,fresh)).1) =
      LivePreparedRoster.replaceKeys operand (padComponents _ ∘ old) (nativeUseBoundaryWorkingKeys split tracks π b decoded 10) := by
  intro member b
  have hB : b = targetCCZOriginalUsePads tracks member (targetCCZSelectedGateKeys operand (padComponents _ ∘ old) fresh) := by
    change targetCCZOriginalUsePads tracks member (targetCCZBankKey G fallback (targetCCZInitialKeyState G.incomingPlace keys)) = _
    rw [hKey]
  refine ⟨hB,?_⟩
  let key := targetCCZSelectedGateKeys operand (padComponents _ ∘ old) fresh
  have hFresh : targetCCZPhysicalFreshPads key = fresh := targetCCZSelectedGateKeys_fresh operand (padComponents _ ∘ old) fresh
  have hOld (j : Fin 3) : key (.inl (Fin.natAdd 3 j)) = padComponents _ (old (operand j)) :=
    targetCCZSelectedGateKeys_old operand (padComponents _ ∘ old) fresh j
  have hNext := targetCCZCompletePadCut_live operand split tracks π order decoded key old hOld
  dsimp only at hNext
  rw [hFresh] at hNext
  rw [hB]
  exact hNext

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetNativeGuard


set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval TrapCode Distillation CCZInjection TriorthogonalCCZ NativeFixedTranscript RealCompilerLayout

private abbrev cvqcPrivate9_Width (lam : ℕ) (C : TargetCircuit) := ambientWidth C.n (targetTicketBits lam C)
private abbrev cvqcPrivate9_PadWord (m : ℕ → ℕ) (k : ℕ) := NativeMeasuredWord (m k) × NativeMeasuredWord (m k)

private theorem cvqcPrivate9_nativeReadGuard_cast {m : ℕ → ℕ} {ambient a b : ℕ}
    (R : NativePacketReadPath ambient m) (e : a = b) (p : cvqcPrivate9_PadWord m a) :
    (R.select b (R.raw b) + ((Equiv.cast (congrArg (cvqcPrivate9_PadWord m) e)) p).1 ∈ R.accept b) ↔
      R.select a (R.raw a) + p.1 ∈ R.accept a := by
  cases e
  rfl

/-- The literal target guard contains every scheduled read once, grouped
by its original logical gate and terminal output. -/
theorem targetNativePauliPath_passes_byInstruction {v lam ambient : ℕ} {C : TargetCircuit}
    (R : NativePacketReadPath ambient (targetReadPadWidth v lam C))
    (mask : ∀ k, cvqcPrivate9_PadWord (targetReadPadWidth v lam C) k) :
    let m := targetReadPadWidth v lam C
    let count := (targetReadRounds lam C).length
    let table (i : Fin count) : cvqcPrivate9_PadWord m (0+i.val) :=
      (Equiv.cast (congrArg (cvqcPrivate9_PadWord m) (Nat.zero_add i.val).symm)) (mask i.val)
    let test (j : ℕ) := R.select j (R.raw j)+(mask j).1 ∈ R.accept j
    R.passes 0 count (futureUseMasksEquiv m 0 count table) ↔
      (∀ (i : Fin (compiledTargetWord lam C).length) (q : Fin (cvqcPrivate9_Width lam C)),
        (compiledTargetWord lam C)[i] = .h q → test (targetReadGateStart lam C i.val)) ∧
      (∀ (i : Fin (compiledTargetWord lam C).length) (a b d : Fin (cvqcPrivate9_Width lam C)),
        (compiledTargetWord lam C)[i] = .ccz a b d → ∀ s : Fin 10, test (targetReadGateStart lam C i.val+s.val)) ∧
      (∀ i : Fin (targetTerminalWires lam C).length,
        test (targetReadGateStart lam C (compiledTargetWord lam C).length+i.val)) := by
  intro m count table test
  refine (R.passes_table 0 count table).trans ?_
  have hTest (i : Fin count) : (R.select (0+i.val) (R.raw (0+i.val)) + (table i).1 ∈ R.accept (0+i.val)) ↔
      test i.val := cvqcPrivate9_nativeReadGuard_cast R (Nat.zero_add i.val).symm (mask i.val)
  refine (forall_congr' hTest).trans ?_
  constructor
  · intro h
    have hAt {j : ℕ} {r : TargetReadRound} (e : (targetReadRounds lam C)[j]? = some r) : test j :=
      h ⟨j,(List.getElem?_eq_some_iff.mp e).choose⟩
    exact ⟨fun i q he => hAt (targetReadRound_hadamard lam C i q he),
      fun i a b d he s => hAt (targetReadRound_ccz lam C i a b d s he),
      fun i => hAt (targetReadRound_terminal lam C i)⟩
  · rintro ⟨hH,hC,hZ⟩ i
    obtain ⟨j,q,hGate,he,_⟩ | ⟨j,a,b,d,s,hGate,he,_⟩ | ⟨j,he,_⟩ := targetReadRound_cases_at lam C i
    · exact he.symm ▸ hH j q hGate
    · exact he.symm ▸ hC j a b d hGate s
    · exact he.symm ▸ hZ j

private theorem cvqcPrivate9_nativeTerminal_ofFn_cast {a b : ℕ} (h : a = b) {X : Type*} (f : Fin b → X) :
    List.ofFn (fun i : Fin a => f (Fin.cast h i)) = List.ofFn f := by
  subst b
  rfl

/-- The actual terminal decoder on the verifier view is the complete
list of strict tests on the same clipped native reply words. -/
theorem targetTerminalDecodeFromTranscript_literalGuard {v : ℕ} (lam : ℕ) (C : TargetCircuit)
    (start cap : ℕ) (π : Equiv.Perm (Positions v))
    (keys : Fin (targetTerminalWires lam C).length → Pad (Positions v))
    (tr : Transcript) (reply : Fin (targetTerminalWires lam C).length → Str)
    (hReply : ∀ i : Fin (targetTerminalWires lam C).length,
      (tr.getD (protocolTargetTerminalStart start lam C+i.val) ([],[])).2.take cap = reply i)
    (output : Qubits C.outW.length) :
    targetTerminalDecodeFromTranscript lam C start cap π keys tr = some (List.ofFn output) ↔
      ∀ i, (if 3*7^v ≤ (reply i).length then
        MeasurementBasis.z.decode v π (keys i) (nativeRawPacket (reports := 1) (fun j => (reply i).getD j.val false) 0)
        else none) = some (output (Fin.cast (targetTerminalWires_length lam C) i)) := by
  rw [targetTerminalDecodeFromTranscript,targetTerminalOutput_eq_some_iff]
  rw [← cvqcPrivate9_nativeTerminal_ofFn_cast (targetTerminalWires_length lam C) output,List.map_ofFn,List.ofFn_inj,funext_iff]
  simp only [hReply,Function.comp_apply]

/-- The original verifier accepts the literal output word exactly when
the reached live table is present and all of its terminal packets pass. -/
theorem targetFinalOutputOnLiveTable_literalGuard {v ambient : ℕ} (V : ClassicalVerifier) (lam : ℕ) (C : TargetCircuit)
    (start : ℕ) (tape : Str) (tr : Transcript) (π : Equiv.Perm (Positions v)) (current : Option Str)
    (hOutput : TargetFinalOutputOnLiveTable (ambient := ambient) V lam C start tape tr π current)
    (live : List Str) (place : Fin (targetTerminalWires lam C).length → Fin (3*7^v) → Fin ambient)
    (keys : Fin (targetTerminalWires lam C).length → Pad (Positions v))
    (hLive : ∀ i : Fin (targetTerminalWires lam C).length, ((targetTerminalWires lam C)[i]).val < live.length)
    (hRows : ∀ i : Fin (targetTerminalWires lam C).length,
      live[((targetTerminalWires lam C)[i]).val]'(hLive i) = targetLivePacket (place i) (keys i))
    (hCurrent : current = none ∨ current = some (tup live))
    (reply : Fin (targetTerminalWires lam C).length → Str)
    (hReply : ∀ i : Fin (targetTerminalWires lam C).length,
      (tr.getD (protocolTargetTerminalStart start lam C+i.val) ([],[])).2.take (V.msgBound (commonInput lam C)) = reply i)
    (output : Qubits C.outW.length) :
    V.output (V.view (commonInput lam C) tape tr) = some (List.ofFn output) ↔
      current = some (tup live) ∧
      ∀ i, (if 3*7^v ≤ (reply i).length then
        MeasurementBasis.z.decode v π (keys i) (nativeRawPacket (reports := 1) (fun j => (reply i).getD j.val false) 0)
        else none) = some (output (Fin.cast (targetTerminalWires_length lam C) i)) := by
  rcases hCurrent with hNone | hSome
  · rw [hOutput.1 hNone,hNone]
    simp
  · rw [hOutput.2 live place keys hLive hSome hRows]
    simpa only [hSome,true_and] using
      targetTerminalDecodeFromTranscript_literalGuard lam C start (V.msgBound (commonInput lam C)) π keys tr reply hReply output

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetTerminalDecodeFromLayout


set_option autoImplicit false
set_option maxHeartbeats 1900000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout TrapCode CCZInjection Distillation TriorthogonalCCZ
open NativeFixedTranscript

private abbrev cvqcPrivate10_Last (lam : ℕ) (C : TargetCircuit) := (compiledTargetWord lam C).length
private abbrev cvqcPrivate10_Width (lam : ℕ) (C : TargetCircuit) := ambientWidth C.n (targetTicketBits lam C)

/-- Actual accepted terminal samples require the complete original
clipped Z replies, and fix the decoded bits on the final carried keys. -/
theorem targetTerminalDecode_onSuccessfulLayout {v depth ambient lam : ℕ} {C : TargetCircuit}
    (hOut : C.outW.Nodup) (π : Equiv.Perm (Positions v))
    (global : PreparedRosterAddress v depth (protocolPreparationJobs lam C) ↪ Fin ambient)
    (chart : LivePreparedRoster v depth (cvqcPrivate10_Width lam C) (targetInstructionRosterBase lam C (cvqcPrivate10_Last lam C)) (protocolPreparationJobs lam C))
    (pads : RegisterKeys v (cvqcPrivate10_Width lam C))
    (V : ClassicalVerifier) (tape : Str) (start : ℕ) (tr : Transcript) (current : Option Str)
    (output : Qubits C.outW.length) :
    let x := commonInput lam C
    let cap := V.msgBound x
    let clock := targetReadGateStart lam C (cvqcPrivate10_Last lam C)
    let reply := fun j : Fin C.outW.length => (tr.getD (start+clock+j.val) ([],[])).2.take cap
    TargetFinalOutputOnLiveTable (ambient := ambient) V lam C start tape tr π current →
    current = some (tup (chart.rows global pads)) →
    V.output (V.view x tape tr) = some (List.ofFn output) →
    ∀ j : Fin C.outW.length, 3*7^v ≤ (reply j).length ∧
      MeasurementBasis.z.decode v π (pads (targetOutputSelection lam C hOut j))
        (nativeRawPacket (reports := 1) (fun r => (reply j).getD r.val false) 0) = some (output j) := by
  intro x cap clock reply hOutput hTable hAccept j
  let wires := targetTerminalWires lam C
  let live := chart.rows global pads
  let place (i : Fin wires.length) (w : Fin (3*7^v)) := global (chart.place (wires[i],w))
  let key (i : Fin wires.length) := pads wires[i]
  have hLive (i : Fin wires.length) : wires[i].val < live.length := by
    simpa only [live,LivePreparedRoster.rows,targetLiveRecords_length] using wires[i].isLt
  have hRows (i : Fin wires.length) : live[wires[i].val]'(hLive i) = targetLivePacket (place i) (key i) := targetLiveRecords_at _ _ _
  let E : Fin wires.length ≃ Fin C.outW.length := finCongr (targetTerminalWires_length lam C)
  have hReply (i : Fin wires.length) : (tr.getD (protocolTargetTerminalStart start lam C+i.val) ([],[])).2.take cap = reply (E i) := rfl
  have h := (targetFinalOutputOnLiveTable_literalGuard V lam C start tape tr π current hOutput
    live place key hLive hRows (Or.inr hTable) (fun i => reply (E i)) hReply output).mp hAccept
  let i := E.symm j
  have he : E i = j := E.apply_symm_apply j
  have hKey : key i = pads (targetOutputSelection lam C hOut (E i)) := congrArg pads (targetOutputSelection_get lam C hOut i)
  have hRead := h.2 i
  change (if 3*7^v ≤ (reply (E i)).length then
    MeasurementBasis.z.decode v π (key i) (nativeRawPacket (reports := 1) (fun r => (reply (E i)).getD r.val false) 0)
    else none) = some (output (E i)) at hRead
  rw [hKey,he] at hRead
  split at hRead
  · exact ⟨by assumption,hRead⟩
  · contradiction

end QSampVerif

end


