-- Prove2me | Definitions.hex_59.hex_6a.Def_CVQC_QuantumCircuits_3b7f762f12
-- name    : CVQC_QuantumCircuits_3b7f762f12
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T19:05:19.230306+00:00
-- url     : https://prove2.me/theorems/596a51d0-0d78-58dc-b0d8-cca49b4634d3
-- title:
--   Terminal Read Chart
-- statement:
--   - **Terminal Read Chart.** A measurement chart records each measured register in its chronological position and keeps the entire surviving reference.
--   - **Packet Plain Trajectory.** Follow the clear word rows on the absolute measurement clock.
--   - **Packet Absolute Words.** Enumerate the original finite native word table at its absolute zero-based clock. Outside its allocated window the value is unused.
--   - **Packet Transport Chart.** Change the two carried coordinates of one physical pad transport while preserving the measured word and its exact Pauli label.
--
--   The corresponding formal source files are [Lem_QSampVerif_NativeTerminalReadChart](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeTerminalReadChart.lean), [Lem_QSampVerif_NativePacketPlainTrajectory](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativePacketPlainTrajectory.lean), [Lem_QSampVerif_NativePacketAbsoluteWords](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativePacketAbsoluteWords.lean), [Lem_QSampVerif_NativePacketTransportChart](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativePacketTransportChart.lean), [Lem_QSampVerif_NativePacketLiteralRecordedPath](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativePacketLiteralRecordedPath.lean), [Lem_QSampVerif_NativePacketPlainComposition](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativePacketPlainComposition.lean), [Lem_QSampVerif_NativePacketSpectatorOperator](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativePacketSpectatorOperator.lean), [Lem_QSampVerif_NativePacketPlainSums](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativePacketPlainSums.lean), [Lem_QSampVerif_NativePacketOriginalPathRows](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativePacketOriginalPathRows.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeTerminalReadChart.lean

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

import Definitions.hex_41.hex_8f.Def_CVQC_Authentication_b07e5253ce
import Definitions.hex_90.hex_aa.Def_CVQC_Authentication_93d760f659
import Definitions.hex_cb.hex_fd.Def_CVQC_Authentication_f32d006b1a
import Definitions.hex_86.hex_3d.Def_CVQC_QuantumCircuits_24f3c66b91
import Definitions.hex_e7.hex_23.Def_CVQC_QuantumCircuits_02429dc8ba


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeTerminalReadChart


set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 7500

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms Distillation CCZInjection
open scoped Matrix Classical

private abbrev cvqcPrivate1_Word (m : ℕ → ℕ) (k : ℕ) := NativeMeasuredWord (m k)

/-- A measurement chart records each measured register in its chronological
position and keeps the entire surviving reference. -/
abbrev TerminalReadWords (D : ℕ → Type) (k : ℕ) : ℕ → Type
  | 0 => Unit
  | h+1 => D k × TerminalReadWords D (k+1) h

/-- A sequence of one-packet measurements splits the initial basis
into its successive measured words and its final reference basis. -/
def terminalReadBasis {m : ℕ → ℕ} {C : ℕ → Type*}
    (k : ℕ) : (h : ℕ) →
    (∀ j, k ≤ j → j < k+h → C j ≃ cvqcPrivate1_Word m j × C (j+1)) →
      C k ≃ TerminalReadWords (cvqcPrivate1_Word m) k h × C (physicalReadPathEnd k h)
  | 0,_ => {
      toFun := fun x => ((),x)
      invFun := Prod.snd
      left_inv := fun _ => rfl
      right_inv := fun ⟨(),_⟩ => rfl }
  | h+1,chart => (chart k le_rfl (by omega)).trans
      (((Equiv.refl _).prodCongr (terminalReadBasis (k+1) h
        (fun j hj hj' => chart j (by omega) (by omega)))).trans (Equiv.prodAssoc _ _ _).symm)

/-- Reindex the chronological tree of words by finite round positions. -/
def terminalReadWordsEquiv (D : ℕ → Type) (k : ℕ) :
    (h : ℕ) → (∀ i : Fin h, D (k+i)) ≃ TerminalReadWords D k h
  | 0 => {
      toFun := fun _ => ()
      invFun := fun _ i => i.elim0
      left_inv := fun _ => funext fun i => i.elim0
      right_inv := by intro x; cases x; rfl }
  | h+1 =>
    let split := (Fin.consEquiv (fun i : Fin (h+1) => D (k+i))).symm
    let align := Equiv.piCongrRight (fun i : Fin h =>
      Equiv.cast (congrArg D (show k+(i.succ : ℕ) = k+1+(i : ℕ) by simp only [Fin.val_succ]; omega)))
    split.trans ((Equiv.refl (D k)).prodCongr (align.trans (terminalReadWordsEquiv D (k+1) h)))

/-- Put the hidden decoded terminal words in the same time order as the
fixed Pauli history. The shift is on the physical packet of that round. -/
def terminalReadShifted {m : ℕ → ℕ} (raw : ∀ k, cvqcPrivate1_Word m k)
    (accept : ∀ k, cvqcPrivate1_Word m k → Finset (cvqcPrivate1_Word m k)) (k : ℕ) :
    (h : ℕ) → FutureUseMasks m k h → FutureUseOutcomes m raw accept k h → TerminalReadWords (cvqcPrivate1_Word m) k h
  | 0,_,_ => ()
  | h+1,q,y => ((y.1 : cvqcPrivate1_Word m k)+q.1.1,terminalReadShifted raw accept (k+1) h q.2 y.2)

/-- The terminal value of each accepted row has the original
strict acceptance condition at its absolute chronological round. -/
def terminalReadOutcomesEquiv {m : ℕ → ℕ} (raw : ∀ k, cvqcPrivate1_Word m k)
    (accept : ∀ k, cvqcPrivate1_Word m k → Finset (cvqcPrivate1_Word m k)) (k : ℕ) :
    (h : ℕ) →
      (∀ i : Fin h, ↥(accept (k+i) (raw (k+i)))) ≃ FutureUseOutcomes m raw accept k h
  | 0 => {
      toFun := fun _ => ()
      invFun := fun _ i => i.elim0
      left_inv := fun _ => funext fun i => i.elim0
      right_inv := by intro x; cases x; rfl }
  | h+1 =>
    let split := (Fin.consEquiv (fun i : Fin (h+1) => ↥(accept (k+i) (raw (k+i))))).symm
    let align := Equiv.piCongrRight (fun i : Fin h =>
      Equiv.cast (congrArg (fun j => ↥(accept j (raw j)))
        (show k+(i.succ : ℕ) = k+1+(i : ℕ) by simp only [Fin.val_succ]; omega)))
    split.trans ((Equiv.refl _).prodCongr (align.trans (terminalReadOutcomesEquiv raw accept (k+1) h)))

private theorem cvqcPrivate1_terminalReadShift_cast {m : ℕ → ℕ} (raw : ∀ k, cvqcPrivate1_Word m k)
    (accept : ∀ k, cvqcPrivate1_Word m k → Finset (cvqcPrivate1_Word m k))
    {a b : ℕ} (e : a = b) (q : cvqcPrivate1_Word m a × cvqcPrivate1_Word m a) (y : ↥(accept a (raw a))) :
    (Equiv.cast (congrArg (cvqcPrivate1_Word m) e)) ((y : cvqcPrivate1_Word m a)+q.1) =
      ((Equiv.cast (congrArg (fun j => ↥(accept j (raw j))) e)) y : cvqcPrivate1_Word m b) +
        ((Equiv.cast (congrArg (fun j => cvqcPrivate1_Word m j × cvqcPrivate1_Word m j) e)) q).1 := by
  cases e
  rfl

/-- Forgetting the acceptance subtypes gives the pointwise physical
shift at every original round, with the variable word widths intact. -/
theorem terminalReadShifted_table {m : ℕ → ℕ} (raw : ∀ k, cvqcPrivate1_Word m k)
    (accept : ∀ k, cvqcPrivate1_Word m k → Finset (cvqcPrivate1_Word m k)) (k h : ℕ)
    (q : ∀ i : Fin h, cvqcPrivate1_Word m (k+i) × cvqcPrivate1_Word m (k+i))
    (y : ∀ i : Fin h, ↥(accept (k+i) (raw (k+i)))) :
    terminalReadShifted raw accept k h (futureUseMasksEquiv m k h q) (terminalReadOutcomesEquiv raw accept k h y) =
      terminalReadWordsEquiv (cvqcPrivate1_Word m) k h (fun i => (y i : cvqcPrivate1_Word m (k+i))+(q i).1) := by
  induction h generalizing k with
  | zero => rfl
  | succ h ih =>
    let e (i : Fin h) : k+(i.succ : ℕ) = k+1+(i : ℕ) := by simp only [Fin.val_succ]; omega
    let q' (i : Fin h) := (Equiv.cast (congrArg (fun j => cvqcPrivate1_Word m j × cvqcPrivate1_Word m j) (e i))) (q i.succ)
    let y' (i : Fin h) := (Equiv.cast (congrArg (fun j => ↥(accept j (raw j))) (e i))) (y i.succ)
    let w' (i : Fin h) := (Equiv.cast (congrArg (cvqcPrivate1_Word m) (e i))) ((y i.succ : cvqcPrivate1_Word m (k+i.succ))+(q i.succ).1)
    change ((y 0).val+(q 0).1,
      terminalReadShifted raw accept (k+1) h (futureUseMasksEquiv m (k+1) h q') (terminalReadOutcomesEquiv raw accept (k+1) h y')) =
      ((y 0).val+(q 0).1,terminalReadWordsEquiv (cvqcPrivate1_Word m) (k+1) h w')
    rw [ih]
    exact congrArg (fun f => ((y 0).val+(q 0).1,terminalReadWordsEquiv (cvqcPrivate1_Word m) (k+1) h f))
      (funext fun i => (cvqcPrivate1_terminalReadShift_cast raw accept (e i) (q i.succ) (y i.succ)).symm)

/-- For terminal cuts, the clear part of a chronological fixed Pauli
path is the joint coordinate slice. The original response operator is
absent from this identity and can be left unchanged on every branch. -/
theorem loadedSuffixPlain_terminalReadBasis {m : ℕ → ℕ} {C : ℕ → Type*}
    [∀ k, Fintype (C k)] [∀ k, DecidableEq (C k)]
    (U : ∀ k, Matrix (cvqcPrivate1_Word m k × C (k+1)) (C k) ℂ)
    (raw : ∀ k, cvqcPrivate1_Word m k) (accept : ∀ k, cvqcPrivate1_Word m k → Finset (cvqcPrivate1_Word m k))
    (k h : ℕ) (chart : ∀ j, k ≤ j → j < k+h → C j ≃ cvqcPrivate1_Word m j × C (j+1))
    (hU : ∀ j (h₁ : k ≤ j) (h₂ : j < k+h) (ψ : C j → ℂ), U j *ᵥ ψ = ψ ∘ (chart j h₁ h₂).symm)
    (q : FutureUseMasks m k h) (y : FutureUseOutcomes m raw accept k h) (ψ : C k → ℂ) :
    loadedSuffixPlain m C U raw accept k h q y ψ =
      fun r => ψ ((terminalReadBasis k h chart).symm (terminalReadShifted raw accept k h q y,r)) := by
  induction h generalizing k with
  | zero => rfl
  | succ h ih =>
    let tailChart j (hj : k+1 ≤ j) (hj' : j < k+1+h) := chart j (by omega) (by omega)
    have hTail j (hj : k+1 ≤ j) (hj' : j < k+1+h) (u : C j → ℂ) :
        U j *ᵥ u = u ∘ (tailChart j hj hj').symm := hU j (by omega) (by omega) u
    rw [loadedSuffixPlain,ih (k+1) tailChart hTail,hU k le_rfl (by omega)]
    funext r
    rw [nativeMeasuredWordSlice_mulVec]
    rfl

private theorem cvqcPrivate1_terminalReadWord_cast {m : ℕ → ℕ} (word : ∀ j, cvqcPrivate1_Word m j)
    {j k : ℕ} (e : j = k) : (Equiv.cast (congrArg (cvqcPrivate1_Word m) e)) (word j) = word k := by
  cases e
  rfl

/-- Splitting an entire terminal basis records the chronological packet
words and the last element of the same basis trajectory. -/
theorem terminalReadBasis_of_trajectory {m : ℕ → ℕ} {C : ℕ → Type*}
    (word : ∀ j, cvqcPrivate1_Word m j) (x : ∀ j, C j)
    (k h : ℕ) (chart : ∀ j, k ≤ j → j < k+h → C j ≃ cvqcPrivate1_Word m j × C (j+1))
    (hStep : ∀ j (hj : k ≤ j) (hj' : j < k+h), chart j hj hj' (x j) = (word j,x (j+1))) :
    terminalReadBasis k h chart (x k) =
      (terminalReadWordsEquiv (cvqcPrivate1_Word m) k h (fun i => word (k+i.val)),x (physicalReadPathEnd k h)) := by
  induction h generalizing k with
  | zero => rfl
  | succ h ih =>
    let tailChart j (hj : k+1 ≤ j) (hj' : j < k+1+h) := chart j (by omega) (by omega)
    have hTail j (hj : k+1 ≤ j) (hj' : j < k+1+h) : tailChart j hj hj' (x j) = (word j,x (j+1)) :=
      hStep j (by omega) (by omega)
    let e (i : Fin h) : k+(i.succ : ℕ) = k+1+i.val := by simp only [Fin.val_succ]; omega
    let tail (i : Fin h) := (Equiv.cast (congrArg (cvqcPrivate1_Word m) (e i))) (word (k+i.succ.val))
    have hWords : tail = fun i : Fin h => word (k+1+i.val) := funext fun i => cvqcPrivate1_terminalReadWord_cast word (e i)
    change (let a := chart k le_rfl (by omega) (x k)
      let b := terminalReadBasis (k+1) h tailChart a.2
      ((a.1,b.1),b.2)) =
      ((word k,terminalReadWordsEquiv (cvqcPrivate1_Word m) (k+1) h tail),x (physicalReadPathEnd (k+1) h))
    rw [hStep k le_rfl (by omega),hWords]
    exact congrArg (fun p => ((word k,p.1),p.2)) (ih (k+1) tailChart hTail)


end QSampVerif.NativeFixedTranscript

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativePacketPlainTrajectory


set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8000
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms CCZInjection Distillation
open scoped Classical Matrix

private abbrev cvqcPrivate2_Word (m : ℕ → ℕ) (k : ℕ) := NativeMeasuredWord (m k)

/-- Follow the clear word rows on the absolute measurement clock. -/
noncomputable def loadedClearTimeline {V : ℕ → Type*} [∀ k, Fintype (V k)] {m : ℕ → ℕ}
    (U : ∀ k, Matrix (cvqcPrivate2_Word m k × V (k+1)) (V k) ℂ) (word : ∀ k, cvqcPrivate2_Word m k) (ψ : V 0 → ℂ) :
    (k : ℕ) → V k → ℂ
  | 0 => ψ
  | k+1 => fun x => (U k *ᵥ loadedClearTimeline U word ψ k) (word k,x)

/-- Once a checked clear row is zero, the same unnormalized branch
remains zero through every later absolute cut. -/
theorem loadedClearTimeline_zero_after {V : ℕ → Type*} [∀ k, Fintype (V k)] {m : ℕ → ℕ}
    (U : ∀ k, Matrix (cvqcPrivate2_Word m k × V (k+1)) (V k) ℂ) (word : ∀ k, cvqcPrivate2_Word m k) (ψ : V 0 → ℂ)
    {a b : ℕ} (hab : a ≤ b) (h : loadedClearTimeline U word ψ a = 0) :
    loadedClearTimeline U word ψ b = 0 := by
  induction b,hab using Nat.le_induction with
  | base => exact h
  | succ k _ ih =>
    rw [loadedClearTimeline,ih,Matrix.mulVec_zero]
    rfl

private theorem cvqcPrivate2_chronoWord_cast {m : ℕ → ℕ} (word : ∀ k, cvqcPrivate2_Word m k) {a b : ℕ} (h : a = b) :
    (Equiv.cast (congrArg (cvqcPrivate2_Word m) h)) (word a) = word b := by
  cases h
  rfl

/-- A clear row can be evaluated on its original absolute
trajectory. The shifted strict outcome table records exactly which
component of each native preparation to use. -/
theorem loadedSuffixPlain_of_trajectory {V : ℕ → Type*} [∀ k, Fintype (V k)] [∀ k, DecidableEq (V k)]
    (m : ℕ → ℕ) (U : ∀ k, Matrix (cvqcPrivate2_Word m k × V (k+1)) (V k) ℂ)
    (raw : ∀ k, cvqcPrivate2_Word m k) (accept : ∀ k, cvqcPrivate2_Word m k → Finset (cvqcPrivate2_Word m k))
    (word : ∀ k, cvqcPrivate2_Word m k) (ψ : ∀ k, V k → ℂ) (k h : ℕ)
    (q : FutureUseMasks m k h) (y : FutureUseOutcomes m raw accept k h)
    (hWord : terminalReadShifted raw accept k h q y = terminalReadWordsEquiv (cvqcPrivate2_Word m) k h (fun i => word (k+i.val)))
    (hStep : ∀ j, k ≤ j → j < k+h → (fun x => (U j *ᵥ ψ j) (word j,x)) = ψ (j+1)) :
    loadedSuffixPlain m V U raw accept k h q y (ψ k) = ψ (physicalReadPathEnd k h) := by
  induction h generalizing k with
  | zero => rfl
  | succ h ih =>
    let e (i : Fin h) : k+(i.succ : ℕ) = (k+1)+i := by simp only [Fin.val_succ]; omega
    let rest (i : Fin h) := Equiv.cast (congrArg (cvqcPrivate2_Word m) (e i)) (word (k+i.succ.val))
    change ((y.1 : cvqcPrivate2_Word m k)+q.1.1,terminalReadShifted raw accept (k+1) h q.2 y.2) =
      (word k, terminalReadWordsEquiv (cvqcPrivate2_Word m) (k+1) h rest) at hWord
    have hHead := (Prod.mk.inj hWord).1
    have hTail := (Prod.mk.inj hWord).2
    have hRest : rest = fun i : Fin h => word (k+1+i.val) := funext fun i => cvqcPrivate2_chronoWord_cast word (e i)
    rw [hRest] at hTail
    rw [loadedSuffixPlain]
    have hCut : measuredWordSlice ((y.1 : cvqcPrivate2_Word m k)+q.1.1) *ᵥ (U k *ᵥ ψ k) = ψ (k+1) := by
      funext x
      rw [nativeMeasuredWordSlice_mulVec,hHead]
      exact congrFun (hStep k le_rfl (by omega)) x
    rw [hCut]
    exact ih (k+1) q.2 y.2 hTail (fun j h₁ h₂ => hStep j (by omega) (by omega))

/-- Reuse the absolute clear trajectory on any portion of the literal
accepted row tape with its exact saved Pauli flips. -/
theorem loadedClearTimeline_suffix {V : ℕ → Type*} [∀ k, Fintype (V k)] [∀ k, DecidableEq (V k)]
    {m : ℕ → ℕ} (U : ∀ k, Matrix (cvqcPrivate2_Word m k × V (k+1)) (V k) ℂ)
    (raw : ∀ k, cvqcPrivate2_Word m k) (accept : ∀ k, cvqcPrivate2_Word m k → Finset (cvqcPrivate2_Word m k))
    (word : ∀ k, cvqcPrivate2_Word m k) (ψ : V 0 → ℂ) (k h : ℕ)
    (q : FutureUseMasks m k h) (y : FutureUseOutcomes m raw accept k h)
    (hWord : terminalReadShifted raw accept k h q y = terminalReadWordsEquiv (cvqcPrivate2_Word m) k h (fun i => word (k+i.val))) :
    loadedSuffixPlain m V U raw accept k h q y (loadedClearTimeline U word ψ k) =
      loadedClearTimeline U word ψ (physicalReadPathEnd k h) :=
  loadedSuffixPlain_of_trajectory m U raw accept word (loadedClearTimeline U word ψ) k h q y hWord (by intro j _ _; rfl)

end QSampVerif.NativeFixedTranscript

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativePacketAbsoluteWords


set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 9500

namespace QSampVerif.NativeFixedTranscript

open CCZInjection Distillation
open scoped Classical Matrix

private abbrev cvqcPrivate3_Word (m : ℕ → ℕ) (j : ℕ) := NativeMeasuredWord (m j)
private abbrev cvqcPrivate3_Label (m : ℕ → ℕ) (j : ℕ) := cvqcPrivate3_Word m j × cvqcPrivate3_Word m j

/-- Enumerate the original finite native word table at its absolute
zero-based clock. Outside its allocated window the value is unused. -/
noncomputable def nativePacketAbsoluteWords {D : ℕ → Type*} [∀ j, Zero (D j)] {n : ℕ}
    (words : ∀ i : Fin n, D (0+i.val)) (j : ℕ) : D j :=
  if hj : j < n then (Equiv.cast (congrArg D (Nat.zero_add j))) (words ⟨j,hj⟩) else 0

theorem nativePacketAbsoluteWords_fin {D : ℕ → Type*} [∀ j, Zero (D j)] {n : ℕ}
    (words : ∀ i : Fin n, D (0+i.val)) (i : Fin n) :
    nativePacketAbsoluteWords words (0+i.val) = words i := by
  let e := Nat.zero_add i.val
  have hCast {a b : ℕ} (h : a = b) : Equiv.cast (congrArg D h) (nativePacketAbsoluteWords words a) =
      nativePacketAbsoluteWords words b := by
    cases h
    rfl
  apply (Equiv.cast (congrArg D e)).injective
  rw [hCast e]
  exact dif_pos i.isLt

/-- The absolute table of a native Pauli tape uses its exact variable
packet widths and puts its labels back into the same finite tape. -/
theorem nativePacketAbsoluteLabels_roundtrip (m : ℕ → ℕ) (n : ℕ)
    (q : FutureUseMasks m 0 n) :
    futureUseMasksEquiv m 0 n
      (fun i => nativePacketAbsoluteWords (D := cvqcPrivate3_Label m) ((futureUseMasksEquiv m 0 n).symm q) (0+i.val)) = q := by
  have h : (fun i : Fin n => nativePacketAbsoluteWords (D := cvqcPrivate3_Label m) ((futureUseMasksEquiv m 0 n).symm q) (0+i.val)) =
      (futureUseMasksEquiv m 0 n).symm q := funext (nativePacketAbsoluteWords_fin _)
  rw [h,Equiv.apply_symm_apply]

private theorem cvqcPrivate3_absoluteWord_mem_cast {m : ℕ → ℕ} (accept : ∀ j, Finset (cvqcPrivate3_Word m j))
    {i j : ℕ} (e : i = j) (x : cvqcPrivate3_Word m i) (hx : x ∈ accept i) :
    Equiv.cast (congrArg (cvqcPrivate3_Word m) e) x ∈ accept j := by
  cases e
  exact hx

/-- Read the original unshifted strict outcomes at the absolute
native clock. Values beyond the allocated tape are unused. -/
noncomputable def nativePacketAbsoluteOutcomes {m : ℕ → ℕ}
    (raw : ∀ j, cvqcPrivate3_Word m j) (accept : ∀ j, cvqcPrivate3_Word m j → Finset (cvqcPrivate3_Word m j))
    (h : ℕ) (y : FutureUseOutcomes m raw accept 0 h) (j : ℕ) : cvqcPrivate3_Word m j :=
  nativePacketAbsoluteWords (fun i : Fin h => ((terminalReadOutcomesEquiv raw accept 0 h).symm y i).val) j

theorem nativePacketAbsoluteOutcomes_fin {m : ℕ → ℕ}
    (raw : ∀ j, cvqcPrivate3_Word m j) (accept : ∀ j, cvqcPrivate3_Word m j → Finset (cvqcPrivate3_Word m j))
    (h : ℕ) (y : FutureUseOutcomes m raw accept 0 h) (i : Fin h) :
    nativePacketAbsoluteOutcomes raw accept h y (0+i.val) = ((terminalReadOutcomesEquiv raw accept 0 h).symm y i).val :=
  nativePacketAbsoluteWords_fin _ i

theorem nativePacketAbsoluteOutcomes_mem {m : ℕ → ℕ}
    (raw : ∀ j, cvqcPrivate3_Word m j) (accept : ∀ j, cvqcPrivate3_Word m j → Finset (cvqcPrivate3_Word m j))
    (h : ℕ) (y : FutureUseOutcomes m raw accept 0 h) (j : ℕ) (hj : j < h) :
    nativePacketAbsoluteOutcomes raw accept h y j ∈ accept j (raw j) := by
  unfold nativePacketAbsoluteOutcomes nativePacketAbsoluteWords
  rw [dif_pos hj]
  exact cvqcPrivate3_absoluteWord_mem_cast (fun t => accept t (raw t)) (Nat.zero_add j) _
    ((terminalReadOutcomesEquiv raw accept 0 h).symm y ⟨j,hj⟩).property

/-- The deterministic recovered strict word table follows the same
original absolute clear trajectory. -/
theorem loadedSuffixPlain_absoluteOutcomes {V : ℕ → Type*} [∀ j, Fintype (V j)] [∀ j, DecidableEq (V j)]
    (m : ℕ → ℕ) (U : ∀ j, Matrix (cvqcPrivate3_Word m j × V (j+1)) (V j) ℂ)
    (raw : ∀ j, cvqcPrivate3_Word m j) (accept : ∀ j, cvqcPrivate3_Word m j → Finset (cvqcPrivate3_Word m j))
    (n : ℕ) (q : ∀ j, cvqcPrivate3_Label m j) (y : FutureUseOutcomes m raw accept 0 n) (ψ : V 0 → ℂ) :
    loadedSuffixPlain m V U raw accept 0 n (futureUseMasksEquiv m 0 n (fun i => q (0+i.val))) y ψ =
      loadedClearTimeline U (fun j => nativePacketAbsoluteOutcomes raw accept n y j+(q j).1) ψ
        (physicalReadPathEnd 0 n) := by
  let table := (terminalReadOutcomesEquiv raw accept 0 n).symm y
  apply loadedClearTimeline_suffix
  have h := terminalReadShifted_table raw accept 0 n (fun i => q (0+i.val)) table
  change terminalReadShifted raw accept 0 n (futureUseMasksEquiv m 0 n (fun i => q (0+i.val)))
    (terminalReadOutcomesEquiv raw accept 0 n table) = _ at h
  rw [(terminalReadOutcomesEquiv raw accept 0 n).apply_symm_apply y] at h
  have hy : (fun i : Fin n => (table i).val+(q (0+i.val)).1) =
      fun i : Fin n => nativePacketAbsoluteOutcomes raw accept n y (0+i.val)+(q (0+i.val)).1 := by
    funext i
    rw [nativePacketAbsoluteOutcomes_fin]
  rwa [hy] at h

/-- Any strict outcome tape recovers its same compatible absolute
outcomes and evaluates along the original clear trajectory. -/
theorem loadedSuffixPlain_absoluteWords {V : ℕ → Type*} [∀ j, Fintype (V j)] [∀ j, DecidableEq (V j)]
    (m : ℕ → ℕ) (U : ∀ j, Matrix (cvqcPrivate3_Word m j × V (j+1)) (V j) ℂ)
    (raw : ∀ j, cvqcPrivate3_Word m j) (accept : ∀ j, cvqcPrivate3_Word m j → Finset (cvqcPrivate3_Word m j))
    (n : ℕ) (q : ∀ j, cvqcPrivate3_Label m j) (y : FutureUseOutcomes m raw accept 0 n) (ψ : V 0 → ℂ) :
    ∃ Y : ∀ j, cvqcPrivate3_Word m j, (∀ j, j < n → Y j ∈ accept j (raw j)) ∧
      loadedSuffixPlain m V U raw accept 0 n (futureUseMasksEquiv m 0 n (fun i => q (0+i.val))) y ψ =
        loadedClearTimeline U (fun j => Y j+(q j).1) ψ (physicalReadPathEnd 0 n) :=
  ⟨nativePacketAbsoluteOutcomes raw accept n y,nativePacketAbsoluteOutcomes_mem raw accept n y,
    loadedSuffixPlain_absoluteOutcomes m U raw accept n q y ψ⟩

end QSampVerif.NativeFixedTranscript

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativePacketTransportChart


set_option autoImplicit false

namespace QSampVerif.CCZInjection

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript Distillation
open scoped Classical Matrix Kronecker

/-- Change the two carried coordinates of one physical pad transport
while preserving the measured word and its exact Pauli label. -/
theorem nativePacketPadTransport_reindex {width : ℕ} {B C B' C' : Type*}
    [Fintype B] [Fintype C] [Fintype B'] [Fintype C']
    (before : B' ≃ B) (after : C' ≃ C)
    (W U : Matrix (NativeMeasuredWord width × C) B ℂ)
    (P : Matrix B B ℂ) (Q : Matrix C C ℂ)
    (pad : NativeMeasuredWord width × NativeMeasuredWord width) (phase : ZMod 2)
    (h : W * P = PauliBinary.sign phase • ((wordPadMatrix pad ⊗ₖ Q) * U)) :
    let rows := (Equiv.refl (NativeMeasuredWord width)).prodCongr after
    W.submatrix rows before * P.submatrix before before =
      PauliBinary.sign phase • ((wordPadMatrix pad ⊗ₖ Q.submatrix after after) * U.submatrix rows before) := by
  intro rows
  rw [Matrix.submatrix_mul_equiv,h]
  change PauliBinary.sign phase • (((wordPadMatrix pad ⊗ₖ Q) * U).submatrix rows before) = _
  rw [← Matrix.submatrix_mul_equiv (wordPadMatrix pad ⊗ₖ Q) U rows rows before]
  rfl

/-- The carried chart can be reindexed between local physical reads
without changing the isometry of their preparation. -/
theorem nativePacketPreparation_reindex_isometry {width : ℕ} {B C B' C' : Type*}
    [Fintype B] [Fintype C] [Fintype B'] [Fintype C']
    (before : B' ≃ B) (after : C' ≃ C)
    (W : Matrix (NativeMeasuredWord width × C) B ℂ) (h : Wᴴ * W = 1) :
    let rows := (Equiv.refl (NativeMeasuredWord width)).prodCongr after
    (W.submatrix rows before)ᴴ * W.submatrix rows before = 1 := by
  intro rows
  rw [Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,h]
  ext a b
  rw [Matrix.submatrix_apply,Matrix.one_apply,Matrix.one_apply]
  simp only [before.injective.eq_iff]

/-- Move an entire local pad history to the connected carried charts.
The measured masks keep the original chronological coordinate at each
read and the retained pad uses the same final coordinate map. -/
theorem nativePacketPadTransportAlong_reindex {B C : ℕ → Type*}
    [∀ k, Fintype (B k)] [∀ k, Fintype (C k)] (m : ℕ → ℕ)
    (chart : ∀ k, C k ≃ B k)
    (W U : ∀ k, Matrix (NativeMeasuredWord (m k) × B (k+1)) (B k) ℂ)
    (P terminal : ∀ k, Matrix (B k) (B k) ℂ)
    (k h : ℕ) (q : FutureUseMasks m k h) :
    let extend (T : ∀ k, Matrix (NativeMeasuredWord (m k) × B (k+1)) (B k) ℂ) (j : ℕ) :=
      (T j).submatrix ((Equiv.refl _).prodCongr (chart (j+1))) (chart j)
    let move (T : ∀ k, Matrix (B k) (B k) ℂ) (j : ℕ) := (T j).submatrix (chart j) (chart j)
    loadedPadTransportAlong m B W U P terminal k h q →
      loadedPadTransportAlong m C (extend W) (extend U) (move P) (move terminal) k h q := by
  intro extend move hAlong
  induction h generalizing k with
  | zero =>
    exact congrArg (fun T : Matrix (B k) (B k) ℂ => T.submatrix (chart k) (chart k)) hAlong
  | succ h ih =>
    obtain ⟨⟨phase,hPhase⟩,hTail⟩ := hAlong
    exact ⟨⟨phase,nativePacketPadTransport_reindex (chart k) (chart (k+1)) (W k) (U k) (P k) (P (k+1))
      q.1 phase hPhase⟩,ih (k+1) q.2 hTail⟩

end QSampVerif.CCZInjection

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativePacketLiteralRecordedPath


set_option autoImplicit false
set_option maxHeartbeats 5850000
set_option maxRecDepth 9750

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity CCZInjection
open scoped Classical

noncomputable section

private def cvqcPrivate5_emptyNativeStep (n : ℕ) : RoundStep n := ⟨[],[],[]⟩

/-- On the packet clock a missing original prover round has the unique
empty-reply identity instrument. Present rounds retain their full record. -/
def nativePacketNormalizeRecord {n : ℕ} (r : RoundRecord n) : RoundRecord n :=
  match r.1 with
  | some _ => r
  | none => (some (cvqcPrivate5_emptyNativeStep n),r.2.1,[])

theorem nativePacketNormalizeRecord_replay {n : ℕ} (ψ : QState n) (r : RoundRecord n) :
    replayRecord ψ (nativePacketNormalizeRecord r) = replayRecord ψ r := by
  obtain ⟨s,msg,raw⟩ := r
  cases s with
  | some s => rfl
  | none =>
    funext a
    simp only [nativePacketNormalizeRecord,replayRecord,rawResponse,cvqcPrivate5_emptyNativeStep,List.map_nil,if_true,
      QAlgorithms.Complexity.runLayered,List.foldl_nil,loadX,xmask,List.length_nil,List.finRange_zero,List.any_nil,
      Bool.xor_false]

theorem nativePacketNormalizeRecords_replay {n : ℕ} (ψ : QState n) (records : List (RoundRecord n)) :
    (records.map nativePacketNormalizeRecord).foldl replayRecord ψ = records.foldl replayRecord ψ := by
  induction records generalizing ψ with
  | nil => rfl
  | cons r tail ih =>
    rw [List.map_cons,List.foldl_cons,List.foldl_cons,nativePacketNormalizeRecord_replay,ih]

/-- The complete literal reply extracted from the actual original
clock. The width comes from the prover's whole native step. -/
def nativePacketLiteralRaw (P : Prover) (start : ℕ) (records : List (RoundRecord P.n)) (k : ℕ) :
    Qubits (nativePacketProverStep P (start+k)).outW.length :=
  fun j => ((records[k]?.getD (none,[],[])).2.2).getD j.val false

private theorem cvqcPrivate5_ofFn_getD_of_length {w : ℕ} (raw : Str) (h : raw.length = w) :
    List.ofFn (fun j : Fin w => raw.getD j.val false) = raw := by
  apply List.ext_getElem
  · simpa only [List.length_ofFn] using h.symm
  · intro j hj hj'
    rw [List.getElem_ofFn,List.getD_eq_getElem _ _ hj']

theorem nativePacketLiteralRaw_at (P : Prover) (next : Transcript → Str) (start h : ℕ)
    (initial : Transcript) (a : Path P start h) (k : ℕ) (r : RoundRecord P.n)
    (hr : (adaptiveRecords P next start h a initial)[k]? = some r) :
    List.ofFn (nativePacketLiteralRaw P start (adaptiveRecords P next start h a initial) k) = r.2.2 := by
  obtain ⟨hStep,_,hWidth⟩ := adaptiveRecords_at P next start h a initial k r hr
  have hS : nativePacketProverStep P (start+k) = r.1.getD (cvqcPrivate5_emptyNativeStep P.n) := by
    rw [hStep]
    rfl
  have hSize : r.2.2.length = (nativePacketProverStep P (start+k)).outW.length := by
    rw [hS,hWidth]
    cases r.1 <;> rfl
  unfold nativePacketLiteralRaw
  simp only [hr,Option.getD_some]
  exact cvqcPrivate5_ofFn_getD_of_length r.2.2 hSize

/-- Even if the prover runs out of native steps, the dimensionally
typed packet path replays the exact original quantum branch. -/
theorem NativePacketReadPath.records_eq_normalized_adaptive {m : ℕ → ℕ}
    (P : Prover) (next : Transcript → Str) (start h : ℕ) (initial : Transcript) (a : Path P start h)
    (R : NativePacketReadPath P.n m)
    (hStep : R.step = fun k => nativePacketProverStep P (start+k))
    (hRaw : ∀ k < h, List.ofFn (R.raw k) = List.ofFn (nativePacketLiteralRaw P start (adaptiveRecords P next start h a initial) k))
    (hMessage : ∀ k < h, R.msg k = next ((initial ++ (adaptiveRecords P next start h a initial).map Prod.snd).take (initial.length+k))) :
    R.records 0 h = (adaptiveRecords P next start h a initial).map nativePacketNormalizeRecord := by
  let records := adaptiveRecords P next start h a initial
  have hLen : records.length = h := adaptiveRecords_length P next start h a initial
  rw [R.records_ofFn]
  apply List.ext_getElem
  · rw [List.length_ofFn,List.length_map]
    exact hLen.symm
  · intro k hk hK
    have hK' : k < records.length := by simpa only [List.length_map] using hK
    have hk' : k < h := by simpa only [List.length_ofFn] using hk
    let r := records[k]
    have hr : records[k]? = some r := List.getElem?_eq_getElem hK'
    obtain ⟨hs,hm,hw⟩ := adaptiveRecords_at P next start h a initial k r hr
    have hS : R.step k = r.1.getD (cvqcPrivate5_emptyNativeStep P.n) := by
      rw [hStep,hs]
      rfl
    have hR := (hRaw k hk').trans (nativePacketLiteralRaw_at P next start h initial a k r hr)
    have hM := (hMessage k hk').trans hm.symm
    rw [List.getElem_ofFn,List.getElem_map]
    let pack (j : ℕ) : RoundRecord P.n := (some (R.step j),R.msg j,List.ofFn (R.raw j))
    change pack (0+k) = nativePacketNormalizeRecord r
    rw [Nat.zero_add]
    change (some (R.step k),R.msg k,List.ofFn (R.raw k)) = nativePacketNormalizeRecord r
    rw [hM,hR,hS]
    rcases r with ⟨s,msg,raw⟩
    cases s with
    | some s => rfl
    | none =>
      have hEmpty : raw = [] := List.length_eq_zero_iff.mp hw
      rw [hEmpty]
      rfl

end

end QSampVerif.NativeFixedTranscript

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativePacketPlainComposition


set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 7000
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.NativeFixedTranscript

open CCZInjection Distillation
open scoped Matrix

private abbrev cvqcPrivate6_Word (m : ℕ → ℕ) (k : ℕ) := NativeMeasuredWord (m k)
private abbrev cvqcPrivate6_Label (m : ℕ → ℕ) (k : ℕ) := cvqcPrivate6_Word m k × cvqcPrivate6_Word m k

/-- A strict raw-word tape can be separated at any chronological block
boundary while retaining the actual decoder fiber at each cut. -/
noncomputable def nativePacketOutcomeConcat (m : ℕ → ℕ) (raw : ∀ k, cvqcPrivate6_Word m k)
    (accept : ∀ k, cvqcPrivate6_Word m k → Finset (cvqcPrivate6_Word m k)) :
    (k left right : ℕ) →
      (FutureUseOutcomes m raw accept k left × FutureUseOutcomes m raw accept (physicalReadPathEnd k left) right) ≃
        FutureUseOutcomes m raw accept k (right+left)
  | _,0,_ => Equiv.punitProd _
  | k,left+1,right => (Equiv.prodAssoc _ _ _).trans
      ((Equiv.refl ↥(accept k (raw k))).prodCongr (nativePacketOutcomeConcat m raw accept (k+1) left right))

/-- The exact same chronological boundary splits the Pauli labels. -/
def nativePacketLabelConcat (m : ℕ → ℕ) :
    (k left right : ℕ) → (FutureUseMasks m k left × FutureUseMasks m (physicalReadPathEnd k left) right) ≃
      FutureUseMasks m k (right+left)
  | _,0,_ => Equiv.punitProd _
  | k,left+1,right => (Equiv.prodAssoc _ _ _).trans
      ((Equiv.refl (cvqcPrivate6_Label m k)).prodCongr (nativePacketLabelConcat m (k+1) left right))

theorem nativePacketPlainConcat_end (k left right : ℕ) :
    physicalReadPathEnd k (right+left) = physicalReadPathEnd (physicalReadPathEnd k left) right := by
  rw [physicalReadPathEnd_eq_add,physicalReadPathEnd_eq_add,physicalReadPathEnd_eq_add]
  omega

/-- Compose two successive original under-pad windows on each exact
compatible row. The common ciphertext coefficient can be composed
separately since neither window consults it. -/
theorem nativePacketPlainConcat_eq {C : ℕ → Type*} [∀ k, Fintype (C k)] [∀ k, DecidableEq (C k)]
    (m : ℕ → ℕ) (U : ∀ k, Matrix (cvqcPrivate6_Word m k × C (k+1)) (C k) ℂ)
    (raw : ∀ k, cvqcPrivate6_Word m k) (accept : ∀ k, cvqcPrivate6_Word m k → Finset (cvqcPrivate6_Word m k))
    (k left right : ℕ) (q : FutureUseMasks m k left) (p : FutureUseMasks m (physicalReadPathEnd k left) right)
    (y : FutureUseOutcomes m raw accept k left)
    (z : FutureUseOutcomes m raw accept (physicalReadPathEnd k left) right) (ψ : C k → ℂ) :
    loadedSuffixPlain m C U raw accept k (right+left) (nativePacketLabelConcat m k left right (q,p))
      (nativePacketOutcomeConcat m raw accept k left right (y,z)) ψ =
      loadedSuffixPlain m C U raw accept (physicalReadPathEnd k left) right p z
        (loadedSuffixPlain m C U raw accept k left q y ψ) ∘
          Equiv.cast (congrArg C (nativePacketPlainConcat_end k left right)) := by
  induction left generalizing k with
  | zero => rfl
  | succ left ih =>
    let ψ' := measuredWordSlice (A := C (k+1)) ((y.1 : cvqcPrivate6_Word m k)+q.1.1) *ᵥ (U k *ᵥ ψ)
    change loadedSuffixPlain m C U raw accept (k+1) (right+left)
      (nativePacketLabelConcat m (k+1) left right (q.2,p))
      (nativePacketOutcomeConcat m raw accept (k+1) left right (y.2,z)) ψ' = _
    exact ih (k+1) q.2 p y.2 z ψ'

/-- Reindexing the surviving register preserves the clear branch mass. -/
theorem nativePlainMass_comp_equiv {A B : Type*} [Fintype A] [Fintype B]
    (e : A ≃ B) (f : B → ℂ) : nativePlainMass (f ∘ e) = nativePlainMass f :=
  Equiv.sum_comp e (fun b => ‖f b‖^2)

end QSampVerif.NativeFixedTranscript

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativePacketSpectatorOperator


set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 8700
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity Distillation CCZInjection
open scoped Classical Matrix Kronecker

private abbrev cvqcPrivate7_Word (m : ℕ) := NativeMeasuredWord m

private theorem cvqcPrivate7_measuredPauliCoeff_rightReference {m : ℕ} {A B : Type*} [Fintype A]
    (M : Matrix (cvqcPrivate7_Word m × B) (cvqcPrivate7_Word m × A) ℂ) (T : Matrix A A ℂ) (q : cvqcPrivate7_Word m × cvqcPrivate7_Word m) :
    measuredPauliCoeff (M * ((1 : Matrix (cvqcPrivate7_Word m) (cvqcPrivate7_Word m) ℂ) ⊗ₖ T)) q = measuredPauliCoeff M q * T := by
  have hM (y x : cvqcPrivate7_Word m) (b : B) (a : A) :
      (M * ((1 : Matrix (cvqcPrivate7_Word m) (cvqcPrivate7_Word m) ℂ) ⊗ₖ T)) (y,b) (x,a) = ∑ u, M (y,b) (x,u) * T u a := by
    simp only [Matrix.mul_apply,Fintype.sum_prod_type,Matrix.kroneckerMap_apply,Matrix.one_apply]
    rw [Finset.sum_eq_single x]
    · simp only [if_true,one_mul]
    · intro u _ hu
      simp only [hu,if_false,zero_mul,mul_zero,Finset.sum_const_zero]
    · simp
  ext b a
  simp only [measuredPauliCoeff,Matrix.of_apply,hM,Matrix.mul_apply,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro x _
  ac_rfl

/-- A matrix on the carried reference of a single native Pauli group
passes through the exact complete-raw ciphertext operator. -/
theorem nativePacketResponsePauli_rightReference {n m : ℕ} {A : Type*} [Fintype A]
    (step : RoundStep n) (select : Qubits step.outW.length → cvqcPrivate7_Word m) (msg : Str)
    (raw : Qubits step.outW.length) (q : cvqcPrivate7_Word m × cvqcPrivate7_Word m)
    (G : Matrix (Qubits n) (cvqcPrivate7_Word m × A) ℂ) (T : Matrix A A ℂ) :
    nativePacketResponsePauli step select msg (G * ((1 : Matrix (cvqcPrivate7_Word m) (cvqcPrivate7_Word m) ℂ) ⊗ₖ T)) raw q =
      nativePacketResponsePauli step select msg G raw q * T := by
  unfold nativePacketResponsePauli
  rw [← Matrix.mul_assoc,cvqcPrivate7_measuredPauliCoeff_rightReference]
  rw [Matrix.submatrix_mul _ _ _ id id Function.bijective_id,Matrix.submatrix_id_id]

/-- Carry a spectator operator through a complete native raw and Pauli
history when each original clear chart leaves that spectator in place. -/
theorem NativePacketReadPath.fixedDirectPauliOperator_rightReference {n : ℕ}
    {C : ℕ → Type*} [∀ k, Fintype (C k)] {m : ℕ → ℕ} (R : NativePacketReadPath n m)
    (W : ∀ k, Matrix (cvqcPrivate7_Word (m k) × C (k+1)) (C k) ℂ)
    (T : ∀ k, Matrix (C k) (C k) ℂ) (k h : ℕ)
    (passes : ∀ j, k ≤ j → j < k+h →
      T j * (W j)ᴴ = (W j)ᴴ * ((1 : Matrix (cvqcPrivate7_Word (m j)) (cvqcPrivate7_Word (m j)) ℂ) ⊗ₖ T (j+1)))
    (q : FutureUseMasks m k h) (G : Matrix (Qubits n) (C k) ℂ) :
    R.fixedDirectPauliOperator W k h q (G * T k) =
      R.fixedDirectPauliOperator W k h q G * T (physicalReadPathEnd k h) := by
  induction h generalizing k with
  | zero => rfl
  | succ h ih =>
    simp only [NativePacketReadPath.fixedDirectPauliOperator]
    rw [Matrix.mul_assoc,passes k le_rfl (by omega),← Matrix.mul_assoc,nativePacketResponsePauli_rightReference]
    exact ih (k+1) (fun j h₁ h₂ => passes j (by omega) (by omega)) q.2 _

end QSampVerif.NativeFixedTranscript

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativePacketPlainSums


set_option autoImplicit false
set_option maxHeartbeats 1850000
set_option maxRecDepth 9500

namespace QSampVerif.NativeFixedTranscript

open CCZInjection Distillation
open scoped Matrix

private abbrev cvqcPrivate8_Word (m : ℕ → ℕ) (j : ℕ) := NativeMeasuredWord (m j)

/-- Pair the exact chronological label windows at a designated native clock
and express their joined tape at the original complete schedule length. -/
def nativePacketLabelConcatAt (m : ℕ → ℕ) (start gateReads outReads : ℕ)
    {cut total : ℕ} (cutEq : cut = physicalReadPathEnd start gateReads)
    (totalEq : outReads+gateReads = total) :
    (FutureUseMasks m start gateReads × FutureUseMasks m cut outReads) ≃ FutureUseMasks m start total :=
  ((Equiv.refl _).prodCongr (Equiv.cast (congrArg (fun j => FutureUseMasks m j outReads) cutEq))).trans
    ((nativePacketLabelConcat m start gateReads outReads).trans
      (Equiv.cast (congrArg (FutureUseMasks m start) totalEq)))

private abbrev cvqcPrivate8_Label (m : ℕ → ℕ) (j : ℕ) := cvqcPrivate8_Word m j × cvqcPrivate8_Word m j

private theorem cvqcPrivate8_globalLabel_cast {m : ℕ → ℕ} (q : ∀ j, cvqcPrivate8_Label m j) {a b : ℕ}
    (e : a = b) : Equiv.cast (congrArg (cvqcPrivate8_Label m) e) (q a) = q b := by
  cases e
  rfl

private theorem cvqcPrivate8_futureUseMasksEquiv_from_global_succ (m : ℕ → ℕ) (q : ∀ j, cvqcPrivate8_Label m j)
    (k h : ℕ) :
    futureUseMasksEquiv m k (h+1) (fun i => q (k+i.val)) =
      (q k,futureUseMasksEquiv m (k+1) h (fun i => q (k+1+i.val))) := by
  let E (i : Fin h) : k+i.succ.val = k+1+i.val := by simp only [Fin.val_succ]; omega
  change (q k,futureUseMasksEquiv m (k+1) h
    (fun i => Equiv.cast (congrArg (cvqcPrivate8_Label m) (E i)) (q (k+i.succ.val)))) = _
  rw [show (fun i : Fin h => Equiv.cast (congrArg (cvqcPrivate8_Label m) (E i)) (q (k+i.succ.val))) =
    (fun i : Fin h => q (k+1+i.val)) from funext fun i => cvqcPrivate8_globalLabel_cast q (E i)]

/-- Splitting the absolute table and joining its two tapes retains the
same Fourier label at every original native read. -/
theorem nativePacketLabelConcatAt_table (m : ℕ → ℕ) (q : ∀ j, cvqcPrivate8_Label m j) (start gateReads outReads : ℕ)
    {cut total : ℕ} (cutEq : cut = physicalReadPathEnd start gateReads)
    (totalEq : outReads+gateReads = total) :
    nativePacketLabelConcatAt m start gateReads outReads cutEq totalEq
      (futureUseMasksEquiv m start gateReads (fun i => q (start+i.val)),
        futureUseMasksEquiv m cut outReads (fun i => q (cut+i.val))) =
    futureUseMasksEquiv m start total (fun i => q (start+i.val)) := by
  cases totalEq
  cases cutEq
  change nativePacketLabelConcat m start gateReads outReads _ = _
  induction gateReads generalizing start with
  | zero => rfl
  | succ g ih =>
    rw [cvqcPrivate8_futureUseMasksEquiv_from_global_succ]
    change (q start,nativePacketLabelConcat m (start+1) g outReads
      (futureUseMasksEquiv m (start+1) g fun i => q (start+1+i.val),
        futureUseMasksEquiv m (physicalReadPathEnd (start+1) g) outReads fun i =>
          q (physicalReadPathEnd (start+1) g+i.val))) = _
    rw [ih]
    exact (cvqcPrivate8_futureUseMasksEquiv_from_global_succ m q start (outReads+g)).symm

/-- The total clear mass splits exactly at the designated cut, including
its original strict prefix and suffix outcome sums. -/
theorem nativePacketPlainConcat_sum {B : ℕ → Type*} [∀ j, Fintype (B j)] [∀ j, DecidableEq (B j)]
    (m : ℕ → ℕ) (U : ∀ j, Matrix (cvqcPrivate8_Word m j × B (j+1)) (B j) ℂ)
    (raw : ∀ j, cvqcPrivate8_Word m j) (accept : ∀ j, cvqcPrivate8_Word m j → Finset (cvqcPrivate8_Word m j))
    (start gateReads outReads : ℕ) {cut total : ℕ} (cutEq : cut = physicalReadPathEnd start gateReads)
    (totalEq : outReads+gateReads = total)
    (q : FutureUseMasks m start gateReads) (p : FutureUseMasks m cut outReads) (ψ : B start → ℂ) :
    (∑ y : FutureUseOutcomes m raw accept start total,
      nativePlainMass (loadedSuffixPlain m B U raw accept start total
        (nativePacketLabelConcatAt m start gateReads outReads cutEq totalEq (q,p)) y ψ)) =
    ∑ y : FutureUseOutcomes m raw accept start gateReads,
      ∑ z : FutureUseOutcomes m raw accept cut outReads,
        nativePlainMass (loadedSuffixPlain m B U raw accept cut outReads p z
          (loadedSuffixPlain m B U raw accept start gateReads q y ψ ∘ Equiv.cast (congrArg B cutEq))) := by
  cases totalEq
  cases cutEq
  rw [← Equiv.sum_comp (nativePacketOutcomeConcat m raw accept start gateReads outReads)]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro z _
  change nativePlainMass (loadedSuffixPlain m B U raw accept start (outReads+gateReads)
    (nativePacketLabelConcat m start gateReads outReads (q,p))
    (nativePacketOutcomeConcat m raw accept start gateReads outReads (y,z)) ψ) = _
  rw [nativePacketPlainConcat_eq,nativePlainMass_comp_equiv]
  rfl

end QSampVerif.NativeFixedTranscript

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativePacketOriginalPathRows


set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 8500
set_option cleanup.letToHave false

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity
open scoped Classical

/-- At every existing row the literal raw decoder and the exact
finite native path table read the same full outcome. -/
theorem nativePacketLiteralRaw_eq_proverPathArray (P : Prover) (next : Transcript → Str) (start h : ℕ)
    (initial : Transcript) (a : Path P start h) (i : Fin h) :
    nativePacketLiteralRaw P start (adaptiveRecords P next start h a initial) i.val =
      nativePacketProverPathArray P start h a i := by
  let rows := adaptiveRecords P next start h a initial
  have hAt : i.val < rows.length := (adaptiveRecords_length P next start h a initial).symm ▸ i.isLt
  let row := rows[i.val]
  have hRecord : rows[i.val]? = some row := List.getElem?_eq_getElem hAt
  have hReplies := congrArg (fun t : List Str => t[i.val]?)
    (nativePacketProverPathArray_replies P start h a next initial)
  change (rows.map (fun r => r.2.2))[i.val]? =
    (List.ofFn (fun j => List.ofFn (nativePacketProverPathArray P start h a j)))[i.val]? at hReplies
  have hSize : i.val < (List.ofFn (fun j => List.ofFn (nativePacketProverPathArray P start h a j))).length := by
    rw [List.length_ofFn]
    exact i.isLt
  rw [List.getElem?_map,hRecord,Option.map_some,List.getElem?_eq_getElem hSize,List.getElem_ofFn,Fin.eta] at hReplies
  exact List.ofFn_injective ((nativePacketLiteralRaw_at P next start h initial a i.val row hRecord).trans
    (Option.some.inj hReplies))

/-- At clocks beyond the chosen original path all raw rows are empty
value extensions and carry no extra recorded values. -/
theorem nativePacketLiteralRaw_eq_zero_of_ge (P : Prover) (next : Transcript → Str) (start h : ℕ)
    (initial : Transcript) (a : Path P start h) (k : ℕ) (hk : h ≤ k) :
    nativePacketLiteralRaw P start (adaptiveRecords P next start h a initial) k = fun _ => false := by
  funext j
  unfold nativePacketLiteralRaw
  rw [List.getElem?_eq_none (by rwa [adaptiveRecords_length])]
  rfl

/-- A table containing the original complete outcomes determines the
same original transcript, including every actual verifier message. -/
theorem nativePacketTranscriptFromRows_eq_actual (P : Prover) (next : Transcript → Str) (start h : ℕ)
    (initial : Transcript) (a : Path P start h)
    (raw : ∀ k, Qubits (nativePacketProverStep P (start+k)).outW.length)
    (hRaw : ∀ i : Fin h, raw i.val = nativePacketProverPathArray P start h a i) :
    nativePacketTranscriptFromRows (fun k => nativePacketProverStep P (start+k)) next initial raw h =
      adaptiveResourceHistory P next start h a initial := by
  unfold adaptiveResourceHistory
  rw [nativePacketTranscriptFromRows_foldl,← adaptiveRecords_replies_foldl,
    nativePacketProverPathArray_replies]
  apply congrArg (fun rows : List Str => rows.foldl (fun tr r => tr++[(next tr,r)]) initial)
  apply congrArg List.ofFn
  funext i
  rw [hRaw i]

end QSampVerif.NativeFixedTranscript

end


