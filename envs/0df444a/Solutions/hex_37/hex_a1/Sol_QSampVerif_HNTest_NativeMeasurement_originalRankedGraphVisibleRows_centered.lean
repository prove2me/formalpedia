-- Prove2me | solution 1 for QSampVerif.HNTest.NativeMeasurement.originalRankedGraphVisibleRows_centered
-- status  : ACCEPTED   (prove)
-- author  : @ethanlee515
-- created : 2026-12-19T13:18:34.236071+00:00
-- url     : https://prove2.me/submissions/99202bb8-81e4-4436-961a-f9f341a46925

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

import Definitions.hex_fe.hex_1c.Def_CVQC_TargetCircuit_0bce1dc5c7
import Definitions.hex_36.hex_1a.Def_CVQC_GraphState_f4c7adbe14
import Definitions.hex_12.hex_d5.Def_CVQC_Protocol_4ddab61719
import Definitions.hex_86.hex_8a.Def_CVQC_GraphState_0f6edd23c5
import Theorems.hex_d5.hex_7b.Thm_QSampVerif_HNTest_NativeMeasurement_originalRankedGraphVisibleRead_centered

set_option autoImplicit false
set_option maxHeartbeats 280000
set_option maxRecDepth 14500
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

open QSampVerif QSampVerif.HNTest QSampVerif.HNTest.NativeMeasurement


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

theorem solution {D₀ A₀ : Type} [Fintype D₀] [Fintype A₀]
    (fine : Q ≃ D₀ × A₀)
    (sameBackground : ∀ i k : Hidden lam C,
      (originalRankedGraphCodeOrderFiber lam C (roster background i)).1 =
        (originalRankedGraphCodeOrderFiber lam C (roster background k)).1)
    (M : ℕ) (errorRate : ℝ) (Gfree : Matrix (Qubits P.n) (Selected lam C → Bool) ℂ)
    (out : Hidden lam C → D₀ → A₀ → Output lam C → ℂ)
    (hClock : Vfy.rounds (commonInput lam C) = prior.rounds (commonInput lam C)+(targetReadRounds lam C).length) :
    let x := commonInput lam C
    let tape (k : Hidden lam C) := Tape lam C offset (roster background k)
    let rounds (k : Hidden lam C) :=
      let setup := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length
        (protocolRosterPlansFromTape lam C (offset x).length (tape k))
      2*rspAttemptCount setup.calibration setup.modes.length setup.defect+1
    let target (o : Output lam C) := ((compiledTargetCircuit lam C).outputDist o : ℂ)
    let read (j : Vid front lam C P) (k : Hidden lam C) (d : D₀) (a : A₀) :=
      originalRankedGraphVisibleRead spec background starts j k (fine.symm (d,a))
    let err := nativeFactorizableError 0 M (3^V lam C) errorRate
    ∀ (observe : Hidden lam C → Observe lam C P) (columns : Hidden lam C → Q → Cols lam C)
      (fault : Hidden lam C → Fault lam C) (fourFault : Hidden lam C → FourFault lam C)
      (fourFaultCommon : FourFault lam C) (η : Hidden lam C → Q → Unit → ℂ) (G : Hidden lam C → Cipher lam C P),
    (∀ π, (∀ z, 0 ≤ envelope π z) ∧ ∑ z, envelope π z ≤ 1) →
    (∀ k q, 0 ≤ mass k q) →
    (∀ k z, (∑ q, if tag k q = z then mass k q else 0) ≤ envelope k.1 z) →
    (∀ k q i l, canonicalColumns k.1 (tag k q) (originalCCZRosterJobIndex (Jobs lam C) i)
      (originalCCZRosterLeafIndex (D lam C) i l) =
        columns k q (originalCCZRosterJobIndex (Jobs lam C) i) (originalCCZRosterLeafIndex (D lam C) i l)) →
    (∀ k i, (Finset.univ.filter (fun l => fault k i l = true)).card < 2^D lam C) →
    (∀ k k', fault k = fault k') →
    (∀ k, fourFault k = fourFaultCommon) →
    (∀ k, G k = Gfree.submatrix id (Prod.fst : ((Selected lam C → Bool) × Unit) → (Selected lam C → Bool))) →
    (∀ k q j F, starts k q j = some F → 0 ≤ F.weight ∧ F.weight ≤ mass k q ∧
      OriginalGraphFourVisibleWitness (S := S) (b := b) (suffix := suffix) (physicalBase := physicalBase) (family := family)
        lam C P bank retained offset (tape k) slots (protocolCoinPrecision (protocolScale lam C.encode.length))
        (physicalBase x).length (rounds k) (observe k) (columns k q) (fault k) (fourFault k) (η k q) (G k) j F) →
    (0 < C.outW.length → ∀ k q j F, starts k q j = some F → F.boundary.run.nodes+1 ≤ M) →
    (∀ k d a, out k d a = ∑ j, read j k d a) →
    acceptedL1 (centerAccepted target ((Fintype.card (Hidden lam C) : ℂ)⁻¹ • ∑ k, ∑ d, ∑ a, out k d a)) ≤
      2*err*graphEffectiveCipherMass Gfree := by
  intro x tape rounds target read err observe columns fault fourFault fourFaultCommon η G
    hEnvelope hMass hFineCap hColumns hLeaf hFault hFourFault hG hStarts hCount hSplit
  have hErr : 0 ≤ err := nativeFactorizableError_nonneg 0 M (3^V lam C) errorRate
  have hNonnegative : 0 ≤ (2*err) * graphEffectiveCipherMass Gfree := by
    unfold graphEffectiveCipherMass bornWeight
    positivity
  let Y := (Fintype.card (Hidden lam C) : ℂ)⁻¹ • ∑ k, ∑ d, ∑ a, out k d a
  change acceptedL1 (centerAccepted target Y) ≤ _
  by_cases hEmpty : C.outW.length = 0
  · exact (nativeCompiledCentered_zeroWidth lam C hEmpty Y).trans_le hNonnegative
  have hOut : 0 < C.outW.length := Nat.pos_of_ne_zero hEmpty
  have hVisibleReference := originalGraphFourVisible_commonReference (S := S) (b := b) (front := front) (Vfy := Vfy)
    (beforeCCZ := beforeCCZ) (prior := prior) (Pprep := Pprep) (split := split) (tracks := tracks) (suffix := suffix)
    (physicalBase := physicalBase) (family := family) (I := Hidden lam C × Q)
    lam C P bank retained offset slots spec.depth (fun k => roster background k.1) (fun i k => sameBackground i.1 k.1)
    (fun k => observe k.1) (fun k => columns k.1 k.2) (fun k => fault k.1) fourFaultCommon
    (fun k => η k.1 k.2) Gfree (fun k => starts k.1 k.2) (fun k j F live => by
      let witness (f : FourFault lam C) (g : Cipher lam C P) :=
        OriginalGraphFourVisibleWitness (S := S) (b := b) (suffix := suffix) (physicalBase := physicalBase) (family := family)
          lam C P bank retained offset (tape k.1) slots (protocolCoinPrecision (protocolScale lam C.encode.length))
          (physicalBase x).length (rounds k.1) (observe k.1) (columns k.1 k.2) (fault k.1) f (η k.1 k.2) g j F
      exact Eq.mp (congrArg₂ witness (hFourFault k.1) (hG k.1)) (hStarts k.1 k.2 j F live).2.2)
  rcases hVisibleReference with hNone | ⟨place,Gvis,Ω,hΩ,hVisible,hBudget⟩
  · have hRead (j : Vid front lam C P) (k : Hidden lam C) (d : D₀) (a : A₀) : read j k d a = 0 :=
      congrArg (fun f => f.elim 0 (fun f => (f.weight : ℂ) • f.read spec.depth)) (hNone (k,fine.symm (d,a)) j)
    have hZero (k : Hidden lam C) (d : D₀) (a : A₀) : out k d a = 0 :=
      (hSplit k d a).trans (Finset.sum_eq_zero fun j _ => hRead j k d a)
    have hY : Y = 0 := by simp only [Y,hZero,Finset.sum_const_zero,smul_zero]
    rw [hY,map_zero]
    simpa only [acceptedL1,Pi.zero_apply,norm_zero,Finset.sum_const_zero] using hNonnegative
  · let budget (j : Vid front lam C P) := refMass Ω (Gvis j)
    refine originalRankedGraphHiddenRows_centered target out read budget err (graphEffectiveCipherMass Gfree) hErr hSplit hBudget.le ?_
    intro j
    have hActual := originalRankedGraphVisibleRead_centered (S := S) (b := b) (suffix := suffix)
      (physicalBase := physicalBase) (family := family) spec background H starts tag canonicalColumns envelope mass
      j Ω (Gvis j) M errorRate hΩ hClock hOut rounds observe columns fault fourFault η G place
      hEnvelope hMass hFineCap hColumns hLeaf hFault (fun k q F live => hStarts k q j F live)
      (fun k q F live => hVisible (k,q) j F live) (fun k q F live => hCount hOut k q j F live)
    have hFlatten (k : Hidden lam C) :
        (∑ q : Q, originalRankedGraphVisibleRead spec background starts j k q) = ∑ d : D₀, ∑ a : A₀, read j k d a := by
      let f := originalRankedGraphVisibleRead spec background starts j k
      exact (fine.symm.sum_comp f).symm.trans (Fintype.sum_prod_type (f ∘ fine.symm))
    have hTotal : ((Fintype.card (Hidden lam C) : ℂ)⁻¹ • ∑ k : Hidden lam C, ∑ q : Q,
        originalRankedGraphVisibleRead spec background starts j k q) =
        (Fintype.card (Hidden lam C) : ℂ)⁻¹ • ∑ k : Hidden lam C, ∑ d : D₀, ∑ a : A₀, read j k d a :=
      congrArg ((Fintype.card (Hidden lam C) : ℂ)⁻¹ • ·) (Finset.sum_congr rfl fun k _ => hFlatten k)
    exact (congrArg (fun g => acceptedL1 (centerAccepted target g)) hTotal).symm.trans_le hActual
end
