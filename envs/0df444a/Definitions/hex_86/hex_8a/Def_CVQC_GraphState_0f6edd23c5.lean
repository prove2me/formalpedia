-- Prove2me | Definitions.hex_86.hex_8a.Def_CVQC_GraphState_0f6edd23c5
-- name    : CVQC_GraphState_0f6edd23c5
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-19T13:02:28.834729+00:00
-- url     : https://prove2.me/theorems/868a57d9-ba93-5739-a7c2-e2a6da1598b5
-- title:
--   Original Ranked Graph Visible Forest
-- statement:
--   - **Original Ranked Graph Visible Forest.** The weighted genuine original start for one visible Four row.
--
--   The corresponding formal source files are [Lem_QSampVerif_ProtocolOriginalRankedGraphVisibleForest](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolOriginalRankedGraphVisibleForest.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolOriginalRankedGraphVisibleForest.lean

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

import Definitions.hex_24.hex_fb.Def_CVQC_GraphState_c3baedc977

set_option autoImplicit false
set_option maxHeartbeats 280000
set_option maxRecDepth 14500
set_option backward.isDefEq.respectTransparency true
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout NativeFixedTranscript Distillation
open TriorthogonalCCZ TrapCode FourRosterReplay CCZInjection
open scoped Classical Matrix ComplexOrder

noncomputable section

attribute [local irreducible] protocolScale protocolPreparationJobs

private abbrev V (lam : ℕ) (C : TargetCircuit) := TargetOriginalCodeLevel lam C
private abbrev D (lam : ℕ) (C : TargetCircuit) := TargetOriginalTreeDepth lam C
private abbrev Jobs (lam : ℕ) (C : TargetCircuit) := protocolPreparationJobs lam C
private abbrev Slots (lam : ℕ) (C : TargetCircuit) := ∀ k : PreparationTreeKind,
  6*k.resourceRows (V lam C) ≤ protocolFourGateSlots lam C ∧ 3*k.resourceRows (V lam C) ≤ protocolFourReportSlots lam C
private abbrev Roots {v d ambient : ℕ} (R : NativeCCZRun v d ambient) := Fin (cczRootJobIndices R.jobs).length
private abbrev Cols (lam : ℕ) (C : TargetCircuit) :=
  ∀ j : Fin (Jobs lam C).length, Fin ((Jobs lam C)[j].realCopies (D lam C)) → (Fin ((Jobs lam C)[j].resourceRows (V lam C)) → ZMod 2) → ℂ
private abbrev Fault (lam : ℕ) (C : TargetCircuit) := Fin (cczRootJobIndices (Jobs lam C)).length → Fin (14^D lam C) → Bool
variable {front Vfy beforeCCZ prior : ClassicalVerifier} {Pprep : ℕ → TargetCircuit → Prover}
  {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
  {lam : ℕ} {C : TargetCircuit} {P : Prover} {bank retained offset : Str → Str} {slots : Slots lam C}

private abbrev Factor (order : TargetCCZIndex lam C → Fin 3 → Bool) :=
  OriginalGraphFourStartFactor (Vfy := Vfy) (beforeCCZ := beforeCCZ) (prior := prior) (Pprep := Pprep)
    (split := split) (tracks := tracks) lam C P bank retained offset order slots

private abbrev Selected (lam : ℕ) (C : TargetCircuit) := OriginalRecordedSelectedRows lam C
private abbrev FourFault (lam : ℕ) (C : TargetCircuit) :=
  Fin (fourPreparationJobIndices (Jobs lam C)).length → Fin (4^D lam C) → Bool
private abbrev Observe (lam : ℕ) (C : TargetCircuit) (P : Prover) :=
  (Selected lam C → ZMod 2 × ZMod 2) → Matrix (Qubits P.n) (Qubits P.n) ℂ →ₗ[ℂ]
    (Qubits (compiledTargetCircuit lam C).outW.length → ℂ)
private abbrev Tape (lam : ℕ) (C : TargetCircuit) (offset : Str → Str) (roster : OriginalRankedGraphCoins lam C) :=
  protocolNativePristineRankedRosterTape lam C (offset (commonInput lam C)).length roster
private abbrev Order (lam : ℕ) (C : TargetCircuit) (offset : Str → Str) (roster : OriginalRankedGraphCoins lam C)
    (i : TargetCCZIndex lam C) :=
  targetCCZSecretOrder (targetInstructionRosterBase lam C i.val.val)
    (protocolDistillationOrderTable lam C (offset (commonInput lam C)).length (Tape lam C offset roster))

variable {S : QFHEScheme} {b : ℕ} {suffix physicalBase : Str → Str} {family : ℕ → TargetCircuit → PublicSource}

private abbrev Hidden (lam : ℕ) (C : TargetCircuit) := OriginalRankedGraphPhysicalHidden lam C
private abbrev Code (lam : ℕ) (C : TargetCircuit) := Equiv.Perm (Positions (V lam C))
private abbrev Vid (front : ClassicalVerifier) (lam : ℕ) (C : TargetCircuit) (P : Prover) := OriginalGraphFourVisibleRow front lam C P
private abbrev Output (lam : ℕ) (C : TargetCircuit) := Qubits (compiledTargetCircuit lam C).outW.length
private abbrev Cipher (lam : ℕ) (C : TargetCircuit) (P : Prover) := Matrix (Qubits P.n) ((Selected lam C → Bool) × Unit) ℂ

variable {context seed : Str → Str}
variable (spec : OriginalForestActualRuntime (Vfy := Vfy) (prior := prior) (Pprep := Pprep) (context := context)
  (seed := seed) (bank := bank) (retained := retained) (offset := offset) (split := split) (tracks := tracks) (lam := lam) (C := C))
variable (background : OriginalRankedGraphCodeOrderBackground lam C)
variable {Q : Type} [Fintype Q]
variable (H : Code lam C → Type) [∀ π, Fintype (H π)]

private abbrev roster (h : Hidden lam C) := (originalRankedGraphPhysicalCodeOrderFiber lam C).symm (background,h)
private abbrev RowFactor (h : Hidden lam C) := Factor (Vfy := Vfy) (beforeCCZ := beforeCCZ) (prior := prior) (Pprep := Pprep)
  (split := split) (tracks := tracks) (P := P) (bank := bank) (retained := retained) (offset := offset) (slots := slots)
  (Order lam C offset (roster background h))

variable (starts : ∀ h : Hidden lam C, Q → Vid front lam C P → Option
  (RowFactor (Vfy := Vfy) (beforeCCZ := beforeCCZ) (prior := prior) (Pprep := Pprep) (split := split)
    (tracks := tracks) (P := P) (bank := bank) (retained := retained) (offset := offset) (slots := slots) background h))
variable (tag : ∀ h : Hidden lam C, Q → H h.1)
variable (canonicalColumns : ∀ π, H π → Cols lam C)
variable (envelope : ∀ π, H π → ℝ) (mass : Hidden lam C → Q → ℝ)

/-- The weighted genuine original start for one visible Four row. -/
def originalRankedGraphVisibleRead (j : Vid front lam C P) (h : Hidden lam C) (q : Q) : Output lam C → ℂ :=
  (starts h q j).elim 0 (fun f => (f.weight : ℂ) • f.read spec.depth)

/-- Center one visible ranked Four record on the common incoming physical
reference, carrying its actual private startup weights. -/
def OriginalRankedGraphVisibleForestSpec (j : Vid front lam C P)
    (Ω : Matrix (Qubits (Pprep lam C).n) (Qubits (Pprep lam C).n) ℂ)
    (outer : Matrix (Qubits P.n) (Qubits (Pprep lam C).n) ℂ) (M : ℕ) (h : ℝ) : Prop :=
  let x := commonInput lam C
  let y (o : Output lam C) := ((compiledTargetCircuit lam C).outputDist o : ℂ)
  Ω.PosSemidef →
  Vfy.rounds x = prior.rounds x+(targetReadRounds lam C).length →
  0 < C.outW.length →
  ∀ (rounds : Hidden lam C → ℕ) (observe : Hidden lam C → Observe lam C P)
    (columns : Hidden lam C → Q → Cols lam C) (fault : Hidden lam C → Fault lam C)
    (fourFault : Hidden lam C → FourFault lam C) (η : Hidden lam C → Q → Unit → ℂ)
    (G : Hidden lam C → Cipher lam C P)
    (place : PreparedRosterAddress (V lam C) (D lam C) (Jobs lam C) ↪ Fin (Pprep lam C).n),
  (∀ π, (∀ z, 0 ≤ envelope π z) ∧ ∑ z, envelope π z ≤ 1) →
  (∀ k q, 0 ≤ mass k q) →
  (∀ k z, (∑ q, if tag k q = z then mass k q else 0) ≤ envelope k.1 z) →
  (∀ k q i l, canonicalColumns k.1 (tag k q) (originalCCZRosterJobIndex (Jobs lam C) i)
    (originalCCZRosterLeafIndex (D lam C) i l) =
    columns k q (originalCCZRosterJobIndex (Jobs lam C) i) (originalCCZRosterLeafIndex (D lam C) i l)) →
  (∀ k i, (Finset.univ.filter (fun l => fault k i l = true)).card < 2^D lam C) →
  (∀ k k', fault k = fault k') →
  (∀ k q F, starts k q j = some F → 0 ≤ F.weight ∧ F.weight ≤ mass k q ∧
    OriginalGraphFourVisibleWitness (S := S) (b := b) (suffix := suffix) (physicalBase := physicalBase) (family := family)
      lam C P bank retained offset (Tape lam C offset (roster background k)) slots
      (protocolCoinPrecision (protocolScale lam C.encode.length)) (physicalBase x).length (rounds k) (observe k)
      (columns k q) (fault k) (fourFault k) (η k q) (G k) j F) →
  (∀ k q F, starts k q j = some F →
    F.boundary.layout.place = place ∧ F.outer = outer ∧ F.startReference spec.depth = Ω) →
  (∀ k q F, starts k q j = some F → F.boundary.run.nodes+1 ≤ M) →
  acceptedL1 (centerAccepted y ((Fintype.card (Hidden lam C) : ℂ)⁻¹ • ∑ k, ∑ q, originalRankedGraphVisibleRead spec background starts j k q)) ≤
    2 * nativeFactorizableError 0 M (3^V lam C) h * refMass Ω outer



end

end QSampVerif.HNTest.NativeMeasurement


