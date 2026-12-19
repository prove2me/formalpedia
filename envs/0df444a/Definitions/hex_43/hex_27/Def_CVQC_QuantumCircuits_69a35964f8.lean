-- Prove2me | Definitions.hex_43.hex_27.Def_CVQC_QuantumCircuits_69a35964f8
-- name    : CVQC_QuantumCircuits_69a35964f8
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T17:55:07.051954+00:00
-- url     : https://prove2.me/theorems/43270161-1f76-543c-a3ad-7e372658ced9
-- title:
--   Protected History
-- statement:
--   - **Protected History.** A physical gate can change only its mixing wire. Diagonal gates may read even a protected history wire and a CNOT leaves its control intact.
--   - **Marked Counter Readout.** Read the original test result or the observed marked outcome, using only the next unused slot of the private marked tape.
--   - **Marked Counter Trajectory.** The state and protected count readouts of every actual coherent prefix. Successive prefixes may use the same arena and all earlier record banks.
--   - **Tape Program Targets.** A native instruction placed by a wire embedding can only change a wire in that embedding.
--
--   The corresponding formal source files are [Lem_QSampVerif_NativeProtectedHistory](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeProtectedHistory.lean), [Lem_QSampVerif_NativeMarkedCounterReadout](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeMarkedCounterReadout.lean), [Lem_QSampVerif_NativeMarkedCounterTrajectory](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeMarkedCounterTrajectory.lean), [Lem_QSampVerif_NativeTapeProgramTargets](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeTapeProgramTargets.lean), [Lem_QSampVerif_NativePublicReplyInstrument](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativePublicReplyInstrument.lean), [Lem_QSampVerif_NativePublicRetainedResponse](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativePublicRetainedResponse.lean), [Lem_QSampVerif_NativePublicSourceResidual](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativePublicSourceResidual.lean), [Lem_QSampVerif_NativeMarkedRealBranch](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeMarkedRealBranch.lean), [Lem_QSampVerif_NativePublicResidualRecordReplay](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativePublicResidualRecordReplay.lean), [Lem_QSampVerif_NativePublicResidualBlockJoin](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativePublicResidualBlockJoin.lean), [Lem_QSampVerif_NativePublicResidualProtectedReadout](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativePublicResidualProtectedReadout.lean), [Lem_QSampVerif_NativePublicResidualBudget](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativePublicResidualBudget.lean), [Lem_QSampVerif_NativePublicResidualSavedLabel](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativePublicResidualSavedLabel.lean), [Lem_QSampVerif_NativePublicResidualPlacedSuffix](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativePublicResidualPlacedSuffix.lean), [Lem_QSampVerif_NativePublicResidualSubexponentialBudget](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativePublicResidualSubexponentialBudget.lean), [Lem_QSampVerif_NativeWeightedSourceTapePaths](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeWeightedSourceTapePaths.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeProtectedHistory.lean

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

import Definitions.hex_4e.hex_d2.Def_CVQC_StatePreparation_5313239582
import Definitions.hex_3b.hex_56.Def_CVQC_QuantumCircuits_2b9cc2fa15
import Definitions.hex_d9.hex_5f.Def_CVQC_StatePreparation_528ec181bd
import Definitions.hex_34.hex_a5.Def_CVQC_QuantumCircuits_c688efc220
import Definitions.hex_f5.hex_cf.Def_CVQC_QuantumCircuits_0911e200bc
import Definitions.hex_ad.hex_c3.Def_CVQC_StatePreparation_90e5426f26
import Definitions.hex_37.hex_b0.Def_CVQC_QuantumCircuits_77b0325815
import Definitions.hex_0c.hex_91.Def_CVQC_StatePreparation_f0ea8aa789
import Definitions.hex_6f.hex_84.Def_CVQC_QuantumCircuits_17325b4176
import Definitions.hex_1e.hex_90.Def_CVQC_StatePreparation_292ddfb37f
import Definitions.hex_47.hex_cb.Def_CVQC_Compiler_7bbbddfeba
import Definitions.hex_aa.hex_1b.Def_CVQC_StatePreparation_e7f53342f9


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeProtectedHistory


set_option autoImplicit false
set_option maxRecDepth 2600
set_option maxHeartbeats 650000

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open scoped BigOperators

/-- A physical gate can change only its mixing wire. Diagonal gates may
read even a protected history wire and a CNOT leaves its control intact. -/
def historyMixingWire {m : ℕ} : Instr m → Option (Fin m)
  | .h i | .x i | .cnot _ i _ => some i
  | .s _ | .t _ => none

private theorem cvqcPrivate1_restrict_apply1 {m : ℕ} {H : Type*} [DecidableEq H]
    (read : Qubits m → H) (h : H) (U : Matrix Bool Bool ℂ) (i : Fin m)
    (hl : ∀ x b, read (Function.update x i b) = read x) (ψ : QState m) :
    markedHistoryFiber read h (apply1 U i ψ) = apply1 U i (markedHistoryFiber read h ψ) := by
  funext x
  simp only [markedHistoryFiber, apply1, hl]
  split <;> simp_all

private theorem cvqcPrivate1_restrict_apply1_diag {m : ℕ} {H : Type*} [DecidableEq H] (read : Qubits m → H)
    (h : H) (U : Matrix Bool Bool ℂ) (hU : ∀ a b, b ≠ a → U a b = 0) (i : Fin m) (ψ : QState m) :
    markedHistoryFiber read h (apply1 U i ψ) = apply1 U i (markedHistoryFiber read h ψ) := by
  have hAct (φ : QState m) (x : Qubits m) : apply1 U i φ x = U (x i) (x i) * φ x := by
    unfold apply1
    rw [Finset.sum_eq_single (x i), Function.update_eq_self]
    · intro b _ hb
      rw [hU _ _ hb, zero_mul]
    · simp
  funext x
  simp only [markedHistoryFiber, hAct]
  split <;> simp_all

private theorem cvqcPrivate1_instr_historyFiber {m : ℕ} {H : Type*} [DecidableEq H] (read : Qubits m → H) (h : H)
    (g : Instr m) (hRead : ∀ j, historyMixingWire g = some j → ∀ x b, read (Function.update x j b) = read x)
    (ψ : QState m) : markedHistoryFiber read h (g.apply ψ) = g.apply (markedHistoryFiber read h ψ) := by
  cases g with
  | h i => exact cvqcPrivate1_restrict_apply1 read h _ i (hRead i rfl) ψ
  | x i => exact cvqcPrivate1_restrict_apply1 read h _ i (hRead i rfl) ψ
  | cnot i j hij =>
    funext x
    simp only [Instr.apply, cnotState, markedHistoryFiber, hRead j rfl]
  | s i =>
    exact cvqcPrivate1_restrict_apply1_diag read h _ (fun a b hb => by simp [sMat, Ne.symm hb]) i ψ
  | t i =>
    exact cvqcPrivate1_restrict_apply1_diag read h _ (fun a b hb => by simp [tMat, Ne.symm hb]) i ψ

/-- Conditioning on the previous protected readout commutes with the
whole native stage, even if its instructions use those bits as controls. -/
theorem runLayered_historyFiber {m : ℕ} {H : Type*} [DecidableEq H] (read : Qubits m → H) (h : H)
    (c : Layered m) (hRead : ∀ l ∈ c, ∀ g ∈ l, ∀ j, historyMixingWire g = some j →
      ∀ x b, read (Function.update x j b) = read x) (ψ : QState m) :
    markedHistoryFiber read h (runLayered c ψ) = runLayered c (markedHistoryFiber read h ψ) := by
  have hLayer (l : List (Instr m)) (hRead : ∀ g ∈ l, ∀ j, historyMixingWire g = some j →
      ∀ x b, read (Function.update x j b) = read x) (φ : QState m) :
      markedHistoryFiber read h (runLayer l φ) = runLayer l (markedHistoryFiber read h φ) := by
    induction l generalizing φ with
    | nil => rfl
    | cons g l ih =>
      simp only [runLayer, List.foldl_cons]
      change markedHistoryFiber read h (runLayer l (g.apply φ)) = runLayer l (g.apply (markedHistoryFiber read h φ))
      rw [ih (fun a ha => hRead a (List.mem_cons_of_mem _ ha)), cvqcPrivate1_instr_historyFiber read h g (hRead g (List.mem_cons_self ..))]
  induction c generalizing ψ with
  | nil => rfl
  | cons l c ih =>
    simp only [runLayered, List.foldl_cons]
    change markedHistoryFiber read h (runLayered c (runLayer l ψ)) = runLayered c (runLayer l (markedHistoryFiber read h ψ))
    rw [ih (fun a ha => hRead a (List.mem_cons_of_mem _ ha)), hLayer l (hRead l (List.mem_cons_self ..))]

private theorem cvqcPrivate1_bornWeight_historyFiber {m : ℕ} {H : Type*} [DecidableEq H] (read : Qubits m → H) (h : H) (ψ : QState m) :
    bornWeight (markedHistoryFiber read h ψ) = ∑ x : Qubits m, if read x = h then ‖ψ x‖ ^ 2 else 0 := by
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : read x = h <;> simp [markedHistoryFiber, hx]

/-- Two protected portions of the same history can be conditioned on
together even when they occupy different physical register banks. -/
theorem markedHistoryFiber_pair {m : ℕ} {H J : Type*} [DecidableEq H] [DecidableEq J]
    (left : Qubits m → H) (right : Qubits m → J) (a : H) (b : J) (ψ : QState m) :
    markedHistoryFiber (fun x => (left x,right x)) (a,b) ψ =
      markedHistoryFiber left a (markedHistoryFiber right b ψ) := by
  funext x
  by_cases hl : left x = a <;> by_cases hr : right x = b <;> simp [markedHistoryFiber,hl,hr]

theorem runLayered_historyFiber_pair {m : ℕ} {H J : Type*} [DecidableEq H] [DecidableEq J]
    (c : Layered m) (left : Qubits m → H) (right : Qubits m → J) (a : H) (b : J)
    (hLeft : ∀ ψ, markedHistoryFiber left a (runLayered c ψ) = runLayered c (markedHistoryFiber left a ψ))
    (hRight : ∀ ψ, markedHistoryFiber right b (runLayered c ψ) = runLayered c (markedHistoryFiber right b ψ))
    (ψ : QState m) :
    markedHistoryFiber (fun x => (left x,right x)) (a,b) (runLayered c ψ) =
      runLayered c (markedHistoryFiber (fun x => (left x,right x)) (a,b) ψ) := by
  simp only [markedHistoryFiber_pair,hRight,hLeft]

/-- A circuit preserving each protected field preserves their complete
finite history, including histories whose fields have different types. -/
theorem runLayered_historyFiber_family {m : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    {H : I → Type*} [∀ i, DecidableEq (H i)] (c : Layered m)
    (read : (i : I) → Qubits m → H i) (record : ∀ i, H i)
    (hFields : ∀ i ψ, markedHistoryFiber (read i) (record i) (runLayered c ψ) =
      runLayered c (markedHistoryFiber (read i) (record i) ψ)) (ψ : QState m) :
    markedHistoryFiber (fun x i => read i x) record (runLayered c ψ) =
      runLayered c (markedHistoryFiber (fun x i => read i x) record ψ) := by
  classical
  let project (s : Finset I) (φ : QState m) : QState m :=
    fun x => if ∀ i ∈ s, read i x = record i then φ x else 0
  have hStep (s : Finset I) (φ : QState m) : project s (runLayered c φ) = runLayered c (project s φ) := by
    induction s using Finset.induction_on with
    | empty =>
      have h (φ : QState m) : project ∅ φ = φ := by funext x; simp [project]
      rw [h,h]
    | @insert i s hi ih =>
      have h (φ : QState m) : project (insert i s) φ = markedHistoryFiber (read i) (record i) (project s φ) := by
        funext x
        simp only [project,Finset.forall_mem_insert,markedHistoryFiber]
        by_cases hi : read i x = record i <;> simp [hi]
      rw [h,h,ih,hFields]
  have hEq (φ : QState m) : markedHistoryFiber (fun x i => read i x) record φ = project Finset.univ φ := by
    funext x
    simp only [markedHistoryFiber,project,funext_iff,Finset.mem_univ,true_implies]
  rw [hEq,hEq,hStep]

/-- Decoding a preserved complete history into a counter or a branch
decision preserves the decoded event as well. -/
theorem runLayered_historyFiber_decode {m : ℕ} {H J : Type*} [Fintype H] [DecidableEq H] [DecidableEq J]
    (c : Layered m) (read : Qubits m → H) (decode : H → J) (j : J)
    (hRead : ∀ h φ, markedHistoryFiber read h (runLayered c φ) = runLayered c (markedHistoryFiber read h φ))
    (ψ : QState m) :
    markedHistoryFiber (decode ∘ read) j (runLayered c ψ) = runLayered c (markedHistoryFiber (decode ∘ read) j ψ) := by
  let S := Finset.univ.filter (fun h : H => decode h = j)
  have hFold (φ : QState m) : markedHistoryFiber (decode ∘ read) j φ = ∑ h ∈ S, markedHistoryFiber read h φ := by
    funext x
    rw [Finset.sum_apply,show S = Finset.univ.filter (fun h : H => decode h = j) from rfl,
      Finset.sum_filter,Finset.sum_eq_single (read x)]
    · simp [markedHistoryFiber]
    · intro h _ hh
      simp [markedHistoryFiber,hh.symm]
    · simp
  have hRun : runLayered c (∑ h ∈ S, markedHistoryFiber read h ψ) =
      ∑ h ∈ S, runLayered c (markedHistoryFiber read h ψ) := by
    rw [← nativeCircuitLinear_apply,map_sum]
    simp only [nativeCircuitLinear_apply]
  rw [hFold,hFold,hRun]
  apply Finset.sum_congr rfl
  intro h _
  exact hRead h ψ

/-- Any checked commuting history projection also preserves its Born mass. -/
theorem historyMass_eq_of_commutes {m : ℕ} {H : Type*} [DecidableEq H]
    (c : Layered m) (read : Qubits m → H) (h : H) (ψ : QState m)
    (hComm : markedHistoryFiber read h (runLayered c ψ) = runLayered c (markedHistoryFiber read h ψ)) :
    (∑ x : Qubits m, if read x = h then ‖runLayered c ψ x‖^2 else 0) =
      ∑ x : Qubits m, if read x = h then ‖ψ x‖^2 else 0 := by
  have hMass : bornWeight (runLayered c (markedHistoryFiber read h ψ)) = bornWeight (markedHistoryFiber read h ψ) :=
    runLayered_preserves_born_weight c (markedHistoryFiber read h ψ)
  rw [← cvqcPrivate1_bornWeight_historyFiber, hComm,hMass,cvqcPrivate1_bornWeight_historyFiber]

/-- A deterministic relation between protected reads holds on every
occupied output once it held on every occupied input. -/
theorem historySupport_of_commutes {m : ℕ} {H : Type*} [DecidableEq H] (c : Layered m)
    (read : Qubits m → H) (holds : H → Prop) (ψ : QState m)
    (hComm : ∀ h, markedHistoryFiber read h (runLayered c ψ) = runLayered c (markedHistoryFiber read h ψ))
    (hInput : ∀ x, ψ x ≠ 0 → holds (read x)) (y : Qubits m) (hy : runLayered c ψ y ≠ 0) : holds (read y) := by
  by_contra h
  have hZero : markedHistoryFiber read (read y) ψ = 0 := by
    funext x
    by_cases hx : read x = read y
    · have hs : ψ x = 0 := by
        by_contra ha
        exact h (hx ▸ hInput x ha)
      simp only [markedHistoryFiber,if_pos hx,hs,Pi.zero_apply]
    · simp only [markedHistoryFiber,if_neg hx,Pi.zero_apply]
  have he := congrFun (hComm (read y)) y
  have hRun : runLayered c (0 : QState m) = 0 := Steane.runLayered_zero c
  rw [hZero,hRun] at he
  exact hy (by simpa only [markedHistoryFiber,if_pos rfl,ite_true,Pi.zero_apply] using he)

/-- The native stage preserves the Born weight of each previous protected
history, before conditioning on any newly recorded outcomes. -/
theorem runLayered_preserves_history_mass {m : ℕ} {H : Type*} [DecidableEq H] (read : Qubits m → H) (h : H)
    (c : Layered m) (hRead : ∀ l ∈ c, ∀ g ∈ l, ∀ j, historyMixingWire g = some j →
      ∀ x b, read (Function.update x j b) = read x) (ψ : QState m) :
    (∑ x : Qubits m, if read x = h then ‖runLayered c ψ x‖ ^ 2 else 0) =
      ∑ x : Qubits m, if read x = h then ‖ψ x‖ ^ 2 else 0 := by
  have hMass : bornWeight (runLayered c (markedHistoryFiber read h ψ)) = bornWeight (markedHistoryFiber read h ψ) :=
    runLayered_preserves_born_weight c (markedHistoryFiber read h ψ)
  rw [← cvqcPrivate1_bornWeight_historyFiber, runLayered_historyFiber read h c hRead, hMass, cvqcPrivate1_bornWeight_historyFiber]

/-- Target disjointness suffices for counters decoded from a set of
protected record addresses. An instruction may use any of these bits as
controls. -/
theorem runLayered_preserves_readout_mass {m : ℕ} {W H : Type*} [DecidableEq H]
    (wire : W → Fin m) (decode : (W → Bool) → H) (h : H) (c : Layered m)
    (hOff : ∀ l ∈ c, ∀ g ∈ l, ∀ j, historyMixingWire g = some j → ∀ w, wire w ≠ j) (ψ : QState m) :
    (∑ x : Qubits m, if decode (x ∘ wire) = h then ‖runLayered c ψ x‖ ^ 2 else 0) =
      ∑ x : Qubits m, if decode (x ∘ wire) = h then ‖ψ x‖ ^ 2 else 0 := by
  apply runLayered_preserves_history_mass (fun x => decode (x ∘ wire)) h c _ ψ
  intro l hl g hg j hj x b
  congr 1
  funext w
  exact Function.update_of_ne (hOff l hl g hg j hj w) b x

/-- Deterministic private bookkeeping may temporarily touch the source
bits. A verified basis action that restores them preserves the same
readout mass on arbitrary coherent inputs. -/
theorem runLayered_preserves_history_mass_of_basis {m : ℕ} {H : Type*} [DecidableEq H]
    (read : Qubits m → H) (h : H) (c : Layered m) (ψ : QState m)
    (hBasis : ∀ x, ψ x ≠ 0 → ∃ y, runLayered c (basisAmplitudes x) = basisAmplitudes y ∧ read y = read x) :
    (∑ x : Qubits m, if read x = h then ‖runLayered c ψ x‖ ^ 2 else 0) =
      ∑ x : Qubits m, if read x = h then ‖ψ x‖ ^ 2 else 0 := by
  classical
  have hRun (φ : QState m) (y : Qubits m) :
      runLayered c φ y = ∑ x : Qubits m, φ x * runLayered c (basisAmplitudes x) y := by
    have hExpand : φ = ∑ x : Qubits m, φ x • basisAmplitudes x := by
      funext a
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, basisAmplitudes, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_eq_single a]
      · simp only [if_true]
      · exact fun x _ hx => if_neg hx.symm
      · simp
    conv_lhs => rw [hExpand]
    rw [← nativeCircuitLinear_apply, map_sum]
    simp only [map_smul, nativeCircuitLinear_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hProject : markedHistoryFiber read h (runLayered c ψ) = runLayered c (markedHistoryFiber read h ψ) := by
    funext y
    change (if read y = h then runLayered c ψ y else 0) = runLayered c (markedHistoryFiber read h ψ) y
    rw [hRun ψ y, hRun (markedHistoryFiber read h ψ) y]
    simp only [markedHistoryFiber, Finset.ite_sum_zero]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : ψ x = 0
    · simp [hx]
    · obtain ⟨z, hz, hRead⟩ := hBasis x hx
      rw [hz]
      by_cases hy : y = z
      · subst y
        simp [basisAmplitudes, hRead]
      · simp [basisAmplitudes, hy]
  have hMass : bornWeight (runLayered c (markedHistoryFiber read h ψ)) = bornWeight (markedHistoryFiber read h ψ) :=
    runLayered_preserves_born_weight c (markedHistoryFiber read h ψ)
  rw [← cvqcPrivate1_bornWeight_historyFiber, hProject, hMass, cvqcPrivate1_bornWeight_historyFiber]

section

open NativeTapeTemplate Turing BoundedStackExecution E261Clock
attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

/-- Materializing all private message banks in advance preserves every
marginal of the original fair tape. The prepared work may depend on
future choices, while the source bits and their sector weights are unchanged. -/
theorem programList_preserves_outside_mass {f : Str → Str} {m tape jobs : ℕ} {W H : Type*} [DecidableEq H]
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ j, Fintype (M.tm.Γ j)] (cap t : ℕ)
    (P : ProgramListLayout m tape jobs (Padded.width M.toTM2ComputableAux cap t))
    (program : Fin jobs → Template tape) (wire : W → Fin m) (read : (W → Bool) → H) (h : H) (ψ : QState m)
    (hOff : ∀ j, wire j ∉ Set.range P.workspace)
    (hZero : ∀ x, ψ x ≠ 0 → ∀ i j, x ((P.slot i).work j) = false)
    (hTime : ∀ i, M.time.eval (program i).length ≤ t)
    (hCap : ∀ i, (program i).length + t * pushMax M.tm.m ≤ cap) :
    (∑ x : Qubits m, if read (x ∘ wire) = h then ‖runLayered (programListCircuit M cap t P program) ψ x‖ ^ 2 else 0) =
      ∑ x : Qubits m, if read (x ∘ wire) = h then ‖ψ x‖ ^ 2 else 0 := by
  apply runLayered_preserves_history_mass_of_basis (fun x => read (x ∘ wire)) h _ ψ
  intro x hx
  obtain ⟨y, hBasis, hSame, _⟩ := programListCircuit_basis M cap t P program x (hZero x hx) hTime hCap
  exact ⟨y, hBasis, congrArg read (funext fun j => hSame (wire j) (hOff j))⟩

end

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeMarkedCounterReadout


set_option autoImplicit false
set_option maxRecDepth 3600
set_option maxHeartbeats 850000

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity

variable {S : QFHEScheme} {κ L bits : ℕ}

/-- Read the original test result or the observed marked outcome, using
only the next unused slot of the private marked tape. -/
def rspIndexedMarkedCounterReport (decode : RSPFirstDecoder) (C₀ d : ℕ) (modes : List RSPComputationMode)
    (coins : ℕ → RSPAttemptCoins S κ L bits) (reply : ℕ → Str × Str) (tape : RSPMarkedTape modes.length)
    (bad expectedBad : ℕ → Bool) (i kept : ℕ) : SourceMarkedReport SourceDefectFamily :=
  if rspIndexedChoice C₀ modes.length d coins i then
    .keep (SourceCounters.nextTapeMark tape.marks kept) (tape.familyAt kept) (bad i) (expectedBad i)
  else .test (rspIndexedWin decode C₀ d modes coins reply i)

/-- All keep outcomes count in the drift experiment. The verifier uses only
its first prescribed number of keeps to allocate preparation positions. -/
def rspIndexedMarkedCounters (decode : RSPFirstDecoder) (C₀ d : ℕ) (modes : List RSPComputationMode)
    (coins : ℕ → RSPAttemptCoins S κ L bits) (reply : ℕ → Str × Str) (tape : RSPMarkedTape modes.length)
    (bad expectedBad : ℕ → Bool) : (i : ℕ) → SourceCounters i modes.length d
  | 0 => ⟨0, 0, 0, 0, 0, false⟩
  | i + 1 =>
    let old := rspIndexedMarkedCounters decode C₀ d modes coins reply tape bad expectedBad i
    (rspIndexedMarkedCounterReport decode C₀ d modes coins reply tape bad expectedBad i old.keeps.val).advance old

private theorem cvqcPrivate2_filterLength_succ (f : ℕ → Bool) (i : ℕ) :
    ((List.range (i + 1)).filter f).length = ((List.range i).filter f).length + (f i).toNat := by
  rw [List.range_succ, List.filter_append, List.length_append]
  cases h : f i <;> simp [h]

private theorem cvqcPrivate2_rspIndexedWin_false_of_keep (decode : RSPFirstDecoder) (C₀ d : ℕ) (modes : List RSPComputationMode)
    (coins : ℕ → RSPAttemptCoins S κ L bits) (reply : ℕ → Str × Str) (i : ℕ)
    (h : rspIndexedChoice C₀ modes.length d coins i = true) : rspIndexedWin decode C₀ d modes coins reply i = false := by
  have hc : rspChoosePreparation C₀ modes.length d (coins i).keep = true := h
  simp [rspIndexedWin, rspIndexedRequest, rspAttemptRequestAtCount, hc]

/-- The real verifier log has the same test and win readout, and retains
exactly the capped keep count. -/
theorem rspIndexedMarkedCounters_log (decode : RSPFirstDecoder) (C₀ d : ℕ) (modes : List RSPComputationMode)
    (coins : ℕ → RSPAttemptCoins S κ L bits) (reply : ℕ → Str × Str) (tape : RSPMarkedTape modes.length)
    (bad expectedBad : ℕ → Bool) (i : ℕ) :
    let C := rspIndexedMarkedCounters decode C₀ d modes coins reply tape bad expectedBad i
    let log := rspIndexedLog decode C₀ d modes coins reply i
    C.keeps.val = ((List.range i).filter (rspIndexedChoice C₀ modes.length d coins)).length ∧
      C.tests.val = log.tests ∧ C.wins.val = log.wins ∧ log.retained.length = min modes.length C.keeps.val := by
  let choose := rspIndexedChoice C₀ modes.length d coins
  let win := rspIndexedWin decode C₀ d modes coins reply
  have hCounts (j : ℕ) :
      let C := rspIndexedMarkedCounters decode C₀ d modes coins reply tape bad expectedBad j
      C.keeps.val = ((List.range j).filter choose).length ∧
        C.tests.val = ((List.range j).filter (fun k => !choose k)).length ∧
        C.wins.val = ((List.range j).filter win).length := by
    induction j with
    | zero => simp [rspIndexedMarkedCounters]
    | succ j ih =>
      let C := rspIndexedMarkedCounters decode C₀ d modes coins reply tape bad expectedBad j
      obtain ⟨hKeep, hTest, hWin⟩ := ih
      change C.keeps.val = _ at hKeep
      change C.tests.val = _ at hTest
      change C.wins.val = _ at hWin
      rw [show rspIndexedMarkedCounters decode C₀ d modes coins reply tape bad expectedBad (j + 1) =
        (rspIndexedMarkedCounterReport decode C₀ d modes coins reply tape bad expectedBad j C.keeps.val).advance C by rfl]
      rw [cvqcPrivate2_filterLength_succ, cvqcPrivate2_filterLength_succ, cvqcPrivate2_filterLength_succ]
      have hChoose : rspIndexedChoice C₀ modes.length d coins j = choose j := rfl
      simp only [rspIndexedMarkedCounterReport, hChoose]
      cases hc : choose j
      · have he : rspIndexedWin decode C₀ d modes coins reply j = win j := rfl
        rw [he]
        cases hw : win j <;>
          simp [SourceMarkedReport.advance, ← hKeep, ← hTest, ← hWin]
      · have hw : rspIndexedWin decode C₀ d modes coins reply j = false :=
          cvqcPrivate2_rspIndexedWin_false_of_keep decode C₀ d modes coins reply j hc
        have hw' : win j = false := hw
        simp [hw', SourceMarkedReport.advance, ← hKeep, ← hTest, ← hWin]
  obtain ⟨hKeep, hTest, hWin⟩ := hCounts i
  refine ⟨hKeep, hTest, hWin, ?_⟩
  simp only [rspIndexedLog, List.length_reverse, List.length_map, rspKeptIndices_count, hKeep, choose]

private theorem cvqcPrivate2_report_fresh (decode : RSPFirstDecoder) (C₀ d : ℕ) (modes : List RSPComputationMode)
    (coins : ℕ → RSPAttemptCoins S κ L bits) (reply : ℕ → Str × Str) (tape : RSPMarkedTape modes.length)
    (bad expectedBad : ℕ → Bool) (i : ℕ) (C : SourceCounters i modes.length d)
    (hOld : C.marks.val = SourceCounters.tapeCount tape.marks C.keeps.val) :
    (rspIndexedMarkedCounterReport decode C₀ d modes coins reply tape bad expectedBad i C.keeps.val).marked = true →
      C.marks.val < modes.length := by
  intro h
  unfold rspIndexedMarkedCounterReport at h
  split at h
  · have hm : SourceCounters.nextTapeMark tape.marks C.keeps.val = true := h
    have hb := SourceCounters.tapeCount_le tape.marks (C.keeps.val + 1)
    rw [SourceCounters.tapeCount_succ, hm, Bool.toNat_true, ← hOld] at hb
    omega
  · cases h

theorem rspIndexedMarkedCounters_tape (decode : RSPFirstDecoder) (C₀ d : ℕ) (modes : List RSPComputationMode)
    (coins : ℕ → RSPAttemptCoins S κ L bits) (reply : ℕ → Str × Str) (tape : RSPMarkedTape modes.length)
    (bad expectedBad : ℕ → Bool) (i : ℕ) :
    let C := rspIndexedMarkedCounters decode C₀ d modes coins reply tape bad expectedBad i
    C.marks.val = SourceCounters.tapeCount tape.marks C.keeps.val ∧ C.failures.val ≤ C.marks.val := by
  induction i with
  | zero => simp [rspIndexedMarkedCounters, SourceCounters.tapeCount_zero]
  | succ i ih =>
    let C := rspIndexedMarkedCounters decode C₀ d modes coins reply tape bad expectedBad i
    let report := rspIndexedMarkedCounterReport decode C₀ d modes coins reply tape bad expectedBad i C.keeps.val
    change (report.advance C).marks.val = SourceCounters.tapeCount tape.marks (report.advance C).keeps.val ∧
      (report.advance C).failures.val ≤ (report.advance C).marks.val
    refine ⟨SourceCounters.advance_marks_eq_tapeCount C tape.marks report ih.1 ?_,
      report.advance_failure_invariant C ih.2 (cvqcPrivate2_report_fresh decode C₀ d modes coins reply tape bad expectedBad i C ih.1)⟩
    dsimp only [report, rspIndexedMarkedCounterReport]
    by_cases h : rspIndexedChoice C₀ modes.length d coins i = true
    · rw [if_pos h]
    · rw [if_neg h]
      trivial

theorem rspIndexedMarkedCounters_lawful (decode : RSPFirstDecoder) (C₀ d : ℕ) (modes : List RSPComputationMode)
    (coins : ℕ → RSPAttemptCoins S κ L bits) (reply : ℕ → Str × Str) (tape : RSPMarkedTape modes.length)
    (bad expectedBad : ℕ → Bool) (i : ℕ) :
    let C := rspIndexedMarkedCounters decode C₀ d modes coins reply tape bad expectedBad i
    let report := rspIndexedMarkedCounterReport decode C₀ d modes coins reply tape bad expectedBad i C.keeps.val
    C.Lawful (report.attempt C) (rspIndexedMarkedCounters decode C₀ d modes coins reply tape bad expectedBad (i+1)) := by
  dsimp only
  let C := rspIndexedMarkedCounters decode C₀ d modes coins reply tape bad expectedBad i
  let report := rspIndexedMarkedCounterReport decode C₀ d modes coins reply tape bad expectedBad i C.keeps.val
  have hOld := rspIndexedMarkedCounters_tape decode C₀ d modes coins reply tape bad expectedBad i
  exact report.advance_lawful C hOld.2 (cvqcPrivate2_report_fresh decode C₀ d modes coins reply tape bad expectedBad i C hOld.1)

/-- Using all keeps in the weighted process and using only allocated keeps
in the original terminal verifier give the same shortage and score bit. -/
theorem rspIndexedMarkedCounters_accept (decode : RSPFirstDecoder) (C₀ d : ℕ) (modes : List RSPComputationMode)
    (coins : ℕ → RSPAttemptCoins S κ L bits) (reply : ℕ → Str × Str) (tape : RSPMarkedTape modes.length)
    (bad expectedBad : ℕ → Bool) (i : ℕ) :
    let C := rspIndexedMarkedCounters decode C₀ d modes coins reply tape bad expectedBad i
    rspMarkedAccepted C₀ modes.length d C.keeps.val C.tests.val C.wins.val C.aborted =
      (!C.aborted && rspAttemptChecks C₀ d modes.length (rspIndexedLog decode C₀ d modes coins reply i)) := by
  dsimp only
  obtain ⟨_, hTest, hWin, hKept⟩ := rspIndexedMarkedCounters_log decode C₀ d modes coins reply tape bad expectedBad i
  rw [← rspMarkedAccepted_eq_original, hTest, hWin, hKept]
  simp [rspMarkedAccepted]

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeMarkedCounterTrajectory


set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 900000

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open scoped BigOperators Classical

/-- The state and protected count readouts of every actual coherent prefix.
Successive prefixes may use the same arena and all earlier record banks. -/
structure NativeMarkedCounterTrajectory (m K d : ℕ) where
  state : ℕ → QState m
  counts : (i : ℕ) → Qubits m → SourceCounters i K d
  prior : (i : ℕ) → Qubits m → SourceCounters i K d
  attempt : ℕ → Qubits m → SourceAttempt

namespace NativeMarkedCounterTrajectory

private noncomputable def cvqcPrivate3_allAttempts : Finset SourceAttempt := {.keep, .keepFailure, .testLoss, .testWin}

noncomputable local instance : Fintype SourceAttempt where
  elems := cvqcPrivate3_allAttempts
  complete := by intro a; cases a <;> simp [cvqcPrivate3_allAttempts]

noncomputable def mass {m K d : ℕ} (X : NativeMarkedCounterTrajectory m K d)
    (i : ℕ) (c : SourceCounters i K d) : ℝ :=
  ∑ x : Qubits m, if X.counts i x = c then ‖X.state i x‖ ^ 2 else 0

noncomputable def joint {m K d : ℕ} (X : NativeMarkedCounterTrajectory m K d)
    (i : ℕ) (c : SourceCounters i K d) (a : SourceAttempt) (next : SourceCounters (i+1) K d) : ℝ :=
  ∑ x : Qubits m, if X.prior i x = c ∧ X.attempt i x = a ∧ X.counts (i+1) x = next then
    ‖X.state (i+1) x‖ ^ 2 else 0

theorem mass_nonneg {m K d : ℕ} (X : NativeMarkedCounterTrajectory m K d) (i : ℕ) (c : SourceCounters i K d) :
    0 ≤ X.mass i c := Finset.sum_nonneg fun x _ => by split <;> positivity

theorem joint_nonneg {m K d : ℕ} (X : NativeMarkedCounterTrajectory m K d) (i : ℕ) (c : SourceCounters i K d)
    (a : SourceAttempt) (next : SourceCounters (i+1) K d) :
    0 ≤ X.joint i c a next := Finset.sum_nonneg fun x _ => by split <;> positivity

theorem joint_lawful {m K d : ℕ} (X : NativeMarkedCounterTrajectory m K d)
    (i : ℕ) (hLegal : ∀ x, X.state (i+1) x ≠ 0 → (X.prior i x).Lawful (X.attempt i x) (X.counts (i+1) x))
    (c : SourceCounters i K d) (a : SourceAttempt) (next : SourceCounters (i+1) K d)
    (h : X.joint i c a next ≠ 0) : c.Lawful a next := by
  by_contra hBad
  apply h
  unfold joint
  apply Finset.sum_eq_zero
  intro x _
  split
  · rename_i hEvent
    have hZero : X.state (i+1) x = 0 := by
      by_contra hn
      have hl := hLegal x hn
      rw [hEvent.1, hEvent.2.1, hEvent.2.2] at hl
      exact hBad hl
    simp only [hZero, norm_zero, zero_pow (by decide : 2 ≠ 0)]
  · rfl

private theorem cvqcPrivate3_eraseCounterAttempt_as_sum {S : Type*} (m : SourceAttempt → S → ℝ) (y : S) :
    eraseCounterAttempt m y = ∑ a, m a y := by
  have hEnum : Finset.univ = cvqcPrivate3_allAttempts := rfl
  rw [hEnum]
  simp [cvqcPrivate3_allAttempts, eraseCounterAttempt, Finset.sum_insert, add_assoc]

theorem mass_succ {m K d : ℕ} (X : NativeMarkedCounterTrajectory m K d)
    (i : ℕ) (next : SourceCounters (i+1) K d) : X.mass (i+1) next = ∑ c, eraseCounterAttempt (X.joint i c) next := by
  symm
  let term (p : SourceCounters i K d × SourceAttempt) (x : Qubits m) :=
    if X.prior i x = p.1 ∧ X.attempt i x = p.2 ∧ X.counts (i+1) x = next then ‖X.state (i+1) x‖ ^ 2 else 0
  have hCombine : (∑ c, eraseCounterAttempt (X.joint i c) next) = ∑ p, ∑ x, term p x := by
    rw [Fintype.sum_prod_type]
    simp only [cvqcPrivate3_eraseCounterAttempt_as_sum, joint, term]
  rw [hCombine, Finset.sum_comm, mass]
  apply Finset.sum_congr rfl
  intro x _
  dsimp only [term]
  let seen := (X.prior i x, X.attempt i x)
  by_cases h : X.counts (i+1) x = next
  · simp only [h, and_true, if_true]
    rw [Finset.sum_eq_single seen]
    · simp [seen]
    · intro j _ hj
      apply if_neg
      rintro ⟨h₀, h₁⟩
      exact hj (Prod.ext h₀.symm h₁.symm)
    · simp
  · simp [h]

theorem mass_weighted {m K d : ℕ} (X : NativeMarkedCounterTrajectory m K d) (i : ℕ)
    (payoff : SourceCounters i K d → ℝ) :
    (∑ c, X.mass i c * payoff c) = ∑ x : Qubits m, ‖X.state i x‖ ^ 2 * payoff (X.counts i x) := by
  simp only [mass, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_eq_single (X.counts i x)]
  · simp only [if_true]
  · intro c _ hc
    exact if_neg hc.symm
  · simp

theorem mass_sum {m K d : ℕ} (X : NativeMarkedCounterTrajectory m K d) (i : ℕ) :
    (∑ c, X.mass i c) = bornWeight (X.state i) := by
  simpa only [bornWeight, mul_one] using X.mass_weighted i (fun _ => 1)

theorem initial_failure {m K d : ℕ} (X : NativeMarkedCounterTrajectory m K d)
    (hInit : ∀ x, X.state 0 x ≠ 0 → (X.counts 0 x).failures.val = 0)
    (c : SourceCounters 0 K d) (hc : X.mass 0 c ≠ 0) : c.failures.val = 0 := by
  by_contra hBad
  apply hc
  unfold mass
  apply Finset.sum_eq_zero
  intro x _
  split
  · rename_i h
    have hZero : X.state 0 x = 0 := by
      by_contra hn
      exact hBad (h ▸ hInit x hn)
    simp [hZero]
  · rfl

end NativeMarkedCounterTrajectory

/-- The native accepted exponential payoff is bounded by the weighted
moment of its exact physical counters. Shortage contributes zero to the
native accepted observable. -/
theorem nativeMarkedAcceptedPayoff_le_counter {m K d i : ℕ} (X : NativeMarkedCounterTrajectory m K d)
    (C₀ : ℕ) (s : ℝ) (hCal : 0 < rspCalibrationNumerator C₀ K d) :
    (∑ x : Qubits m, if rspMarkedAccepted C₀ K d (X.counts i x).keeps.val (X.counts i x).tests.val
      (X.counts i x).wins.val (X.counts i x).aborted then
      ‖X.state i x‖ ^ 2 * Real.exp (s * (X.counts i x).failures.val) else 0) ≤
      ∑ c, X.mass i c * sourceAcceptedPayoff ((22 + Real.sqrt 2) / 24) s
        (rspScoreTolerance C₀ K d * rspAttemptCount C₀ K d) c := by
  rw [X.mass_weighted]
  apply Finset.sum_le_sum
  intro x _
  let c := X.counts i x
  by_cases h : rspMarkedAccepted C₀ K d c.keeps.val c.tests.val c.wins.val c.aborted = true
  · have hParts := h
    simp only [rspMarkedAccepted, Bool.and_eq_true] at hParts
    obtain ⟨⟨hAbort, _⟩, hScore⟩ := hParts
    have ha : c.aborted = false := by cases hx : c.aborted <;> simp_all
    have hScore' := (rspScoreAccepted_iff C₀ K d c.tests.val c.wins.val hCal).mp hScore
    change (if rspMarkedAccepted C₀ K d c.keeps.val c.tests.val c.wins.val c.aborted then _ else _) ≤ _
    rw [if_pos h, sourceAcceptedPayoff, if_pos ⟨hScore', ha⟩]
  · change (if rspMarkedAccepted C₀ K d c.keeps.val c.tests.val c.wins.val c.aborted then _ else _) ≤ _
    rw [if_neg h]
    apply mul_nonneg (sq_nonneg _)
    unfold sourceAcceptedPayoff
    split <;> positivity

/-- The weighted accepted comparison for a coherently compiled source run.
The counter marginals in the moment estimate are the actual Born law of its
protected records, including every clipped first and second reply. -/
theorem nativeMarkedWeightedAcceptedMoment {m K d : ℕ} (X : NativeMarkedCounterTrajectory m K d)
    (C₀ : ℕ) (hCal : 0 < rspCalibrationNumerator C₀ K d)
    (w p : (i : ℕ) → SourceCounters i K d → ℝ)
    (q r drift slack gamma L s v : ℝ) (hq : q ∈ Set.Icc 0 1) (hr : r ∈ Set.Icc 0 1)
    (hDrift : 0 ≤ drift) (hSlack : 0 ≤ slack) (hGamma : 0 ≤ gamma)
    (hNorm : bornWeight (X.state 0) = 1)
    (hInit : ∀ x, X.state 0 x ≠ 0 → (X.counts 0 x).failures.val = 0)
    (hLegal : ∀ i < rspAttemptCount C₀ K d, ∀ x, X.state (i+1) x ≠ 0 →
      (X.prior i x).Lawful (X.attempt i x) (X.counts (i+1) x))
    (hw : ∀ i < rspAttemptCount C₀ K d, ∀ x, w i x ∈ Set.Icc 0 1)
    (hp : ∀ i < rspAttemptCount C₀ K d, ∀ x, p i x ∈ Set.Icc 0 1)
    (hRate : ∀ i < rspAttemptCount C₀ K d, ∀ x a,
      (∑ y, X.joint i x a y) = X.mass i x * counterAttemptRate q (w i x) (p i x) a)
    (hZero : ∀ i < rspAttemptCount C₀ K d, ∀ x, X.mass i x = 0 → w i x = 0 ∧ p i x = 0)
    (hs : 0 ≤ s) (hv : 0 ≤ v) (hvLog : v ≤ Real.log 2)
    (hCost : r * drift * (Real.exp s - 1) ≤ L) (hBalance : (1 - q) * v = 2 * q * L)
    (hK : K ≤ rspAttemptCount C₀ K d) (hd : d ≤ rspAttemptCount C₀ K d)
    (hApprox : ∀ i < rspAttemptCount C₀ K d, ∀ x, gamma ≤ X.mass i x →
      w i x ≤ (22 + Real.sqrt 2) / 24 + slack ∧
        p i x ≤ r * drift * ((22 + Real.sqrt 2) / 24 - w i x) + r * slack) :
    let N := rspAttemptCount C₀ K d
    let δ := rspScoreTolerance C₀ K d
    (∑ x : Qubits m, if rspMarkedAccepted C₀ K d (X.counts N x).keeps.val (X.counts N x).tests.val
        (X.counts N x).wins.val (X.counts N x).aborted then
      ‖X.state N x‖ ^ 2 * Real.exp (s * (X.counts N x).failures.val) else 0) ≤
      Real.exp (v * δ * N + N * v ^ 2 / 8) +
        Real.exp (s * d) * (((2 * (N + 1)^7 : ℕ) : ℝ) * gamma + 2 * N * slack) := by
  let N := rspAttemptCount C₀ K d
  let δ := rspScoreTolerance C₀ K d
  let ω := (22 + Real.sqrt 2) / 24
  have hω : ω ∈ Set.Icc 0 1 := by
    constructor
    · change 0 ≤ ω
      unfold ω
      positivity
    · change ω ≤ 1
      unfold ω
      nlinarith only [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  have hBound := recordedSourceWeightedAcceptedMoment_finite N hK hd X.mass X.joint
    (fun i _ => X.mass_nonneg i) ((X.mass_sum 0).trans hNorm) (X.initial_failure hInit)
    (fun i _ => X.joint_nonneg i) (fun i hi => X.joint_lawful i (hLegal i hi)) (fun i _ => X.mass_succ i)
    w p q ω r drift slack gamma L s v δ hq hω hr hDrift hSlack hGamma hw hp hRate hZero hApprox hs hv hvLog hCost hBalance
  exact (nativeMarkedAcceptedPayoff_le_counter (i := N) X C₀ s hCal).trans hBound

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeTapeProgramTargets


set_option autoImplicit false
set_option maxRecDepth 2700

namespace QSampVerif.NativeTapeTemplate

open QAlgorithms QAlgorithms.Complexity Turing BoundedStackExecution E261Clock
open HNTest (historyMixingWire)

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

/-- A native instruction placed by a wire embedding can only change a wire
in that embedding. -/
theorem embedded_target_mem {n m : ℕ} (e : Fin n ↪ Fin m) (c : Layered n)
    {l : List (Instr m)} (hl : l ∈ Steane.embedCircuit e c) {g : Instr m} (hg : g ∈ l)
    {u : Fin m} (hu : historyMixingWire g = some u) : u ∈ Set.range e := by
  rcases List.mem_map.mp hl with ⟨l, _, rfl⟩
  rcases List.mem_map.mp hg with ⟨g, _, rfl⟩
  cases g <;> simp only [Steane.embedInstr,historyMixingWire,Option.some.injEq] at hu <;>
    first | exact ⟨_,hu⟩ | cases hu

/-- A reversible gather only changes its output wires even when its
sources include a measured report or a quantum control. -/
theorem gather_target_mem {n inputs outputs : ℕ} (L : NativeWireGather.Layout n inputs outputs)
    {l : List (Instr n)} (hl : l ∈ NativeWireGather.circuit L) {g : Instr n} (hg : g ∈ l)
    {u : Fin n} (hu : historyMixingWire g = some u) : u ∈ Set.range L.output := by
  rw [NativeWireGather.circuit_eq_templates] at hl
  obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp hl
  cases hRoute : L.route j with
  | none => simp only [hRoute, List.not_mem_nil] at hj
  | some i =>
    simp only [hRoute, NativeWireGather.copyTemplate_embed, List.mem_singleton] at hj
    subst l
    rcases List.mem_singleton.mp hg with rfl
    exact ⟨j, Option.some.inj hu⟩

/-- Rendering a symbolic input preserves all wires outside its declared
destinations. -/
theorem circuit_target_mem {m tape slots : ℕ} (L : Layout m tape slots) (w : Template tape)
    {l : List (Instr m)} (hl : l ∈ circuit L w) {g : Instr m} (hg : g ∈ l)
    {u : Fin m} (hu : historyMixingWire g = some u) : u ∈ Set.range L.destination := by
  unfold circuit at hl
  rcases List.mem_append.mp hl with hl | hl
  · exact gather_target_mem _ hl hg hu
  · simp only [singletonLayers, List.flatten_cons, List.flatten_nil, List.append_nil] at hl
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hl
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hj
    obtain rfl := List.mem_singleton.mp hg
    change i ∈ (List.finRange slots).filterMap _ at hi
    obtain ⟨k, _, hk⟩ := List.mem_filterMap.mp hi
    split at hk
    · exact ⟨k, (Option.some.inj hk).trans (Option.some.inj hu)⟩
    · cases hk

/-- The complete padded formatter changes only its allocated workspace,
including initial symbolic input loading. -/
theorem programCircuit_target_mem {m tape : ℕ} {f : Str → Str}
    (M : TM2ComputableInPolyTime (id : Str → Str) id f)
    [∀ q, Fintype (M.tm.Γ q)] (cap t : ℕ)
    (L : ProgramLayout m tape (Padded.width M.toTM2ComputableAux cap t)) (w : Template tape)
    {l : List (Instr m)} (hl : l ∈ programCircuit M cap t L w) {g : Instr m} (hg : g ∈ l)
    {u : Fin m} (hu : historyMixingWire g = some u) : u ∈ Set.range L.work := by
  unfold programCircuit at hl
  rcases List.mem_append.mp hl with hl | hl
  · obtain ⟨j, hj⟩ := circuit_target_mem _ _ hl hg hu
    exact ⟨Padded.inputWire M.toTM2ComputableAux cap t j, hj⟩
  · exact embedded_target_mem L.work _ hl hg hu

/-- Running the complete private prepass targets only its program slots. -/
theorem programListCircuit_target_mem {m tape jobs : ℕ} {f : Str → Str}
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ q, Fintype (M.tm.Γ q)]
    (cap t : ℕ) (L : ProgramListLayout m tape jobs (Padded.width M.toTM2ComputableAux cap t))
    (w : Fin jobs → Template tape) {l : List (Instr m)} (hl : l ∈ programListCircuit M cap t L w)
    {g : Instr m} (hg : g ∈ l) {u : Fin m} (hu : historyMixingWire g = some u) :
    u ∈ Set.range L.workspace := by
  change l ∈ (List.finRange jobs).flatMap (fun i => programCircuit M cap t (L.slot i) (w i)) at hl
  obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hl
  obtain ⟨j, hj⟩ := programCircuit_target_mem M cap t (L.slot i) (w i) hi hg hu
  exact ⟨(i,j),hj⟩

end QSampVerif.NativeTapeTemplate

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativePublicReplyInstrument


set_option autoImplicit false
set_option maxRecDepth 6400
set_option maxHeartbeats 1200000

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity NativePacket NativeFixedTranscript
open scoped Classical

/-- Record the first response while retaining the entire opaque
challenge bank and giving the continuation access to the copied reply. -/
def publicReplyContinuation {m tape : ℕ} (out : List (Fin m))
    (body : Layered (m + out.length + tape)) : Layered (m + out.length + tape) :=
  Steane.embedCircuit (coreWire (m + out.length) tape) (copyReport (Function.Embedding.refl _) out) ++ body

/-- Read the original raw response from the protected copy bank,
independently of the current state of the original measured wires. -/
def publicReplyRead {m tape : ℕ} (out : List (Fin m))
    (x : Qubits (m + out.length + tape)) : Qubits out.length :=
  x ∘ coreWire (m + out.length) tape ∘ packetWire m out.length

private theorem cvqcPrivate5_copyFirstReply_sum {m : ℕ} (out : List (Fin m)) (ψ : QState m) :
    runLayered (copyReport (Function.Embedding.refl _) out) (withPacket ψ (fun _ => false)) =
      ∑ raw : Qubits out.length, withPacket (project out raw ψ) raw := by
  funext x
  rw [copyReport_withPacket,Finset.sum_apply]
  let a := x ∘ packetWire m out.length
  let data := x ∘ coreWire m out.length
  change (if ∀ j : Fin out.length, data (out.get j) = a j then ψ data else 0) =
    ∑ raw, if a = raw then project out raw ψ data else 0
  rw [Finset.sum_eq_single a]
  · simp [project]
  · intro r _ hr
    exact if_neg hr.symm
  · simp

/-- The copied raw reply is classical for a continuation that uses it
as a protected input. Its acceptance is the sum of the original
subnormalized first-response branches. All public challenge bits
remain available in each branch. -/
theorem publicReplyContinuation_event {m tape : ℕ} (out : List (Fin m)) (ψ : QState m)
    (payload : Qubits tape) (body : Layered (m + out.length + tape))
    (event : Qubits (m + out.length + tape) → Bool)
    (hRead : ∀ r x, runLayered body (withPacket (withPacket (project out r ψ) r) payload) x ≠ 0 →
      publicReplyRead (tape := tape) out x = r) :
    let input := withPacket (withPacket ψ (fun _ => false)) payload
    let branch (r : Qubits out.length) := runLayered body (withPacket (withPacket (project out r ψ) r) payload)
    (∑ x, if event x then ‖runLayered (publicReplyContinuation out body) input x‖^2 else 0) =
      ∑ r : Qubits out.length, ∑ x, if event x then ‖branch r x‖^2 else 0 := by
  intro input branch
  let before := runLayered (copyReport (Function.Embedding.refl _) out) (withPacket ψ (fun _ => false))
  let after := runLayered body (withPacket before payload)
  have hAfter : runLayered (publicReplyContinuation out body) input = after := by
    dsimp only [publicReplyContinuation,input,after,before]
    rw [show ∀ (a b : Layered (m + out.length + tape)) φ,
      runLayered (a ++ b) φ = runLayered b (runLayered a φ) from fun _ _ _ => List.foldl_append ..,
      withPacket_embed]
  have hPackets : withPacket before payload = ∑ r, withPacket (withPacket (project out r ψ) r) payload := by
    unfold before
    rw [cvqcPrivate5_copyFirstReply_sum]
    funext x
    simp only [withPacket,Finset.sum_apply]
    split <;> simp_all
  have hSum : after = ∑ r, branch r := by
    unfold after
    rw [hPackets,← nativeCircuitLinear_apply,map_sum]
    simp only [nativeCircuitLinear_apply,branch]
  have hZero (r : Qubits out.length) (x : Qubits (m + out.length + tape))
      (hr : r ≠ publicReplyRead (tape := tape) out x) : branch r x = 0 := by
    by_contra h
    exact hr (hRead r x h).symm
  have hOne (x : Qubits (m + out.length + tape)) : ‖after x‖^2 = ∑ r, ‖branch r x‖^2 := by
    rw [hSum,Finset.sum_apply,Finset.sum_eq_single (publicReplyRead (tape := tape) out x),
      Finset.sum_eq_single (publicReplyRead (tape := tape) out x)]
    · intro r _ hr
      rw [hZero r x hr,norm_zero,zero_pow (by decide : 2 ≠ 0)]
    · simp
    · intro r _ hr
      exact hZero r x hr
    · simp
  rw [hAfter]
  simp only [hOne,Finset.ite_sum_zero]
  exact Finset.sum_comm

/-- The original first response is placed on the live prover core.
Fresh native extraction and reply slots remain in its ambient chart. -/
abbrev nativePublicSourceBase {n m : ℕ} (first : RoundStep n) (prep : Layered n)
    (core : Fin n ↪ Fin m) (sink : Fin m) :=
  nativeEventPacketTest first prep core [] sink

/-- The per-key/ciphertext source test with exact first-reply projection
on the original measured wires. The packet bank remains an input to
the supplied extraction and continuation circuit. -/
noncomputable def nativePublicSourceBranchValue {n m : ℕ} (first : RoundStep n) (prep : Layered n)
    (core : Fin n ↪ Fin m) (sink : Fin m) (K C : ℕ)
    (body : Layered ((nativePublicSourceBase first prep core sink).dataSize K C))
    (readout : Fin ((nativePublicSourceBase first prep core sink).dataSize K C)) (ek ct : Str) : ℝ :=
  let T := nativePublicSourceBase first prep core sink
  let out := first.outW.map core
  let msg := padEnc (tup [ek,ct])
  let bank := Steane.replaceBits (outputWire K C T.first.inW.length) (initial K C T.first.inW.length ek ct)
    (fun j => msg.getD j.val false)
  let φ := runLayered first.circ (loadX first.inW msg (runLayered prep (zeroState n)))
  ∑ raw : Qubits out.length, ∑ x, if x readout then
    ‖runLayered body (withPacket (withPacket (project out raw (Steane.onRegister core φ)) raw) bank) x‖^2 else 0

/-- The exact input to the selected encrypted continuation on one raw
reply, with the supplied public packet and the original copied report
both available in their actual registers. -/
noncomputable def nativePublicSourceReplyInput {n m : ℕ} (first : RoundStep n) (prep : Layered n)
    (core : Fin n ↪ Fin m) (sink : Fin m) (K C : ℕ) (ek ct : Str)
    (raw : Qubits (first.outW.map core).length) :
    QState ((nativePublicSourceBase first prep core sink).dataSize K C) :=
  let T := nativePublicSourceBase first prep core sink
  let out := first.outW.map core
  let msg := padEnc (tup [ek,ct])
  let bank := Steane.replaceBits (outputWire K C T.first.inW.length) (initial K C T.first.inW.length ek ct)
    (fun j => msg.getD j.val false)
  let φ := runLayered first.circ (loadX first.inW msg (runLayered prep (zeroState n)))
  withPacket (withPacket (project out raw (Steane.onRegister core φ)) raw) bank

/-- An exact preserved raw record suffices for the comparison.
The native circuit may reversibly touch a raw bit during its work
provided each output fiber has its actual original raw report. -/
theorem nativePublicSourceBase_replyValue_of_support {n m : ℕ} (first : RoundStep n) (prep : Layered n)
    (core : Fin n ↪ Fin m) (sink : Fin m) (K C : ℕ)
    (body : Layered ((nativePublicSourceBase first prep core sink).dataSize K C))
    (readout : Fin ((nativePublicSourceBase first prep core sink).dataSize K C)) (ek ct : Str)
    (hSupport : ∀ raw x,
      runLayered body (nativePublicSourceReplyInput first prep core sink K C ek ct raw) x ≠ 0 →
        publicReplyRead (tape := (nativePublicSourceBase first prep core sink).packetSize K C)
          (first.outW.map core) x = raw) :
    let T := nativePublicSourceBase first prep core sink
    T.publicPacketValue K C (publicReplyContinuation (first.outW.map core) body) readout ek ct =
      nativePublicSourceBranchValue first prep core sink K C body readout ek ct := by
  intro T
  let out := first.outW.map core
  let p := T.packetSize K C
  let msg := padEnc (tup [ek,ct])
  let bank := Steane.replaceBits (outputWire K C T.first.inW.length) (initial K C T.first.inW.length ek ct)
    (fun j => msg.getD j.val false)
  let φ := runLayered first.circ (loadX first.inW msg (runLayered prep (zeroState n)))
  let start := Steane.onRegister core (runLayered prep (zeroState n))
  let ψ := Steane.onRegister core φ
  have hPrep : runLayered T.prepare (zeroState (m + out.length)) = withPacket start (fun _ : Fin out.length => false) := by
    change runLayered (Steane.embedCircuit (coreWire m out.length) (Steane.embedCircuit core prep)) (zeroState _) = _
    rw [← withPacket_zero m out.length,withPacket_embed,← Steane.onRegister_zero core,Steane.run_onRegister]
  have hResponse : runLayered T.first.circ (loadX T.first.inW msg (withPacket start (fun _ : Fin out.length => false))) =
      withPacket ψ (fun _ : Fin out.length => false) := by
    change runLayered (Steane.embedCircuit (coreWire m out.length) (Steane.embedCircuit core first.circ))
      (loadX ((first.inW.map core).map (coreWire m out.length)) msg
        (withPacket (Steane.onRegister core (runLayered prep (zeroState n))) (fun _ => false))) = _
    rw [withPacket_load_core,withPacket_embed,Steane.onRegister_loadX,Steane.run_onRegister]
  let stage (raw : Qubits out.length) := withPacket (withPacket (project out raw ψ) raw) bank
  have hOut (raw : Qubits out.length) (x : Qubits (m + out.length + p))
      (hx : runLayered body (stage raw) x ≠ 0) : publicReplyRead (tape := p) out x = raw :=
    hSupport raw x hx
  let run (v : QState (m + out.length)) := runLayered T.first.circ (loadX T.first.inW msg v)
  let accept (v : QState (m + out.length)) :=
    ∑ x, if x readout then ‖runLayered (publicReplyContinuation out body) (withPacket v bank) x‖^2 else 0
  have hRun : run (runLayered T.prepare (zeroState (m + out.length))) = withPacket ψ (fun _ => false) :=
    (congrArg run hPrep).trans hResponse
  change accept (run (runLayered T.prepare (zeroState (m + out.length)))) = _
  exact (congrArg accept hRun).trans (publicReplyContinuation_event out ψ bank body (fun x => x readout) hOut)

/-- Certify the exact native source detector that keeps the opaque
challenge packet and every original raw reply. Its continuation may
branch on that reply and on the packet. -/
theorem nativePublicSourceBase_replyValue {n m : ℕ} (first : RoundStep n) (prep : Layered n)
    (core : Fin n ↪ Fin m) (sink : Fin m) (K C : ℕ)
    (body : Layered ((nativePublicSourceBase first prep core sink).dataSize K C))
    (readout : Fin ((nativePublicSourceBase first prep core sink).dataSize K C)) (ek ct : Str)
    (hProtected : ∀ l ∈ body, ∀ g ∈ l, ∀ u, historyMixingWire g = some u →
      ∀ r : Fin (first.outW.map core).length,
        coreWire (m + (first.outW.map core).length)
          ((nativePublicSourceBase first prep core sink).packetSize K C)
          (packetWire m (first.outW.map core).length r) ≠ u) :
    let T := nativePublicSourceBase first prep core sink
    T.publicPacketValue K C (publicReplyContinuation (first.outW.map core) body) readout ek ct =
      nativePublicSourceBranchValue first prep core sink K C body readout ek ct := by
  intro T
  let out := first.outW.map core
  let p := T.packetSize K C
  let msg := padEnc (tup [ek,ct])
  let bank := Steane.replaceBits (outputWire K C T.first.inW.length) (initial K C T.first.inW.length ek ct)
    (fun j => msg.getD j.val false)
  let φ := runLayered first.circ (loadX first.inW msg (runLayered prep (zeroState n)))
  let ψ := Steane.onRegister core φ
  let stage (raw : Qubits out.length) := withPacket (withPacket (project out raw ψ) raw) bank
  let report (x : Qubits (m + out.length + p)) := publicReplyRead (tape := p) out x
  have hStage (raw : Qubits out.length) : markedHistoryFiber report raw (stage raw) = stage raw := by
    funext x
    by_cases hx : report x = raw
    · simp only [markedHistoryFiber,if_pos hx]
    · have hx0 : stage raw x = 0 := by
        unfold stage withPacket
        change (if (x ∘ packetWire (m + out.length) p) = bank then
          if (x ∘ coreWire (m + out.length) p ∘ packetWire m out.length) = raw then
            project out raw ψ (x ∘ coreWire (m + out.length) p ∘ coreWire m out.length) else 0 else 0) = _
        simp only [show ¬ (x ∘ coreWire (m + out.length) p ∘ packetWire m out.length) = raw from hx,if_false,ite_self]
      simp only [markedHistoryFiber,if_neg hx,hx0]
  have hRead (l : List (Instr (m + out.length + p))) (hl : l ∈ body)
      (g : Instr (m + out.length + p)) (hg : g ∈ l) (u : Fin (m + out.length + p))
      (hu : historyMixingWire g = some u) (x : Qubits (m + out.length + p)) (b : Bool) :
      report (Function.update x u b) = report x := by
    funext r
    exact Function.update_of_ne (hProtected l hl g hg u hu r) _ _
  have hOut (raw : Qubits out.length) (x : Qubits (m + out.length + p))
      (hx : runLayered body (stage raw) x ≠ 0) : report x = raw := by
    have h := runLayered_historyFiber report raw body hRead (stage raw)
    rw [hStage] at h
    by_cases hSame : report x = raw
    · exact hSame
    · have hVal := congrFun h x
      rw [markedHistoryFiber,if_neg hSame] at hVal
      exact (hx hVal.symm).elim
  exact nativePublicSourceBase_replyValue_of_support first prep core sink K C body readout ek ct hOut

private theorem cvqcPrivate5_nativePublicSourceBranchValue_eq_indcpa_of_value {n m : ℕ} (S : QFHEScheme) (κ L K C : ℕ)
    (first : RoundStep n) (prep : Layered n) (core : Fin n ↪ Fin m) (sink : Fin m)
    (body : Layered ((nativePublicSourceBase first prep core sink).dataSize K C))
    (readout : Fin ((nativePublicSourceBase first prep core sink).dataSize K C))
    (q : Bool → Question 9) (hQ : ∀ b, (q b).jointSize ≤ 3)
    (hCap : ∀ (b : Bool) (g : Qubits (S.genCoins κ L)) (e : Qubits (S.encCoins κ (Question.frameWidth 9))),
      let keys := S.gen κ L (List.ofFn g)
      keys.2.length ≤ K ∧ (S.enc κ keys.1 ((q b).fixedCode (Question.frameWidth 9)) (List.ofFn e)).length ≤ C)
    (hMatch : ∀ (ek ct : Str),
      (nativePublicSourceBase first prep core sink).publicPacketValue K C
        (publicReplyContinuation (first.outW.map core) body) readout ek ct =
        nativePublicSourceBranchValue first prep core sink K C body readout ek ct) :
    let ℓ := Question.frameWidth 9
    let value (b : Bool) :=
      ((2 : ℝ)^S.genCoins κ L)⁻¹ * ∑ g : Qubits (S.genCoins κ L),
        let keys := S.gen κ L (List.ofFn g)
        ((2 : ℝ)^S.encCoins κ ℓ)⁻¹ * ∑ e : Qubits (S.encCoins κ ℓ),
          nativePublicSourceBranchValue first prep core sink K C body readout keys.2
            (S.enc κ keys.1 ((q b).fixedCode ℓ) (List.ofFn e))
    |value false - value true| =
      indcpaAdvantage S κ L ((nativePublicSourceBase first prep core sink).publicCpaProver K C
        (publicReplyContinuation (first.outW.map core) body) readout
        (true :: (q false).fixedCode (Question.frameWidth 9) ++ (q true).fixedCode (Question.frameWidth 9))) := by
  intro ℓ value
  let T := nativePublicSourceBase first prep core sink
  let c := publicReplyContinuation (first.outW.map core) body
  let question (b : Bool) := (q b).fixedCode ℓ
  have hLen (b : Bool) : (question b).length = ℓ := sourceQuestion_frame_length (q b) (hQ b)
  have hValue (b : Bool) : T.publicEncryptedPacketValue K C c readout S κ L ℓ (question b) = value b := by
    unfold FixedPacketTest.publicEncryptedPacketValue
    simp only [c,T,question,value,hMatch]
  rw [← hValue false,← hValue true]
  rw [← T.publicCpaProver_accept K C c readout S κ L ℓ question hLen false (hCap false),
    ← T.publicCpaProver_accept K C c readout S κ L ℓ question hLen true (hCap true)]
  rfl

/-- The two actual physical challenge experiments give exactly the
IND-CPA advantage of their common native continuation. -/
theorem nativePublicSourceBranchValue_eq_indcpa {n m : ℕ} (S : QFHEScheme) (κ L K C : ℕ)
    (first : RoundStep n) (prep : Layered n) (core : Fin n ↪ Fin m) (sink : Fin m)
    (body : Layered ((nativePublicSourceBase first prep core sink).dataSize K C))
    (readout : Fin ((nativePublicSourceBase first prep core sink).dataSize K C))
    (q : Bool → Question 9) (hQ : ∀ b, (q b).jointSize ≤ 3)
    (hCap : ∀ (b : Bool) (g : Qubits (S.genCoins κ L)) (e : Qubits (S.encCoins κ (Question.frameWidth 9))),
      let keys := S.gen κ L (List.ofFn g)
      keys.2.length ≤ K ∧ (S.enc κ keys.1 ((q b).fixedCode (Question.frameWidth 9)) (List.ofFn e)).length ≤ C)
    (hProtected : ∀ l ∈ body, ∀ g ∈ l, ∀ u, historyMixingWire g = some u →
      ∀ r : Fin (first.outW.map core).length,
        coreWire (m + (first.outW.map core).length)
          ((nativePublicSourceBase first prep core sink).packetSize K C)
          (packetWire m (first.outW.map core).length r) ≠ u) :
    let ℓ := Question.frameWidth 9
    let value (b : Bool) :=
      ((2 : ℝ)^S.genCoins κ L)⁻¹ * ∑ g : Qubits (S.genCoins κ L),
        let keys := S.gen κ L (List.ofFn g)
        ((2 : ℝ)^S.encCoins κ ℓ)⁻¹ * ∑ e : Qubits (S.encCoins κ ℓ),
          nativePublicSourceBranchValue first prep core sink K C body readout keys.2
            (S.enc κ keys.1 ((q b).fixedCode ℓ) (List.ofFn e))
    |value false - value true| =
      indcpaAdvantage S κ L ((nativePublicSourceBase first prep core sink).publicCpaProver K C
        (publicReplyContinuation (first.outW.map core) body) readout
        (true :: (q false).fixedCode (Question.frameWidth 9) ++ (q true).fixedCode (Question.frameWidth 9))) := by
  exact cvqcPrivate5_nativePublicSourceBranchValue_eq_indcpa_of_value S κ L K C first prep core sink body readout q hQ hCap
    (fun ek ct => nativePublicSourceBase_replyValue first prep core sink K C body readout ek ct hProtected)

/-- Exact original record support gives the same IND-CPA experiment
without requiring pointwise gate restrictions on reversible work. -/
theorem nativePublicSourceBranchValue_eq_indcpa_of_support {n m : ℕ} (S : QFHEScheme) (κ L K C : ℕ)
    (first : RoundStep n) (prep : Layered n) (core : Fin n ↪ Fin m) (sink : Fin m)
    (body : Layered ((nativePublicSourceBase first prep core sink).dataSize K C))
    (readout : Fin ((nativePublicSourceBase first prep core sink).dataSize K C))
    (q : Bool → Question 9) (hQ : ∀ b, (q b).jointSize ≤ 3)
    (hCap : ∀ (b : Bool) (g : Qubits (S.genCoins κ L)) (e : Qubits (S.encCoins κ (Question.frameWidth 9))),
      let keys := S.gen κ L (List.ofFn g)
      keys.2.length ≤ K ∧ (S.enc κ keys.1 ((q b).fixedCode (Question.frameWidth 9)) (List.ofFn e)).length ≤ C)
    (hSupport : ∀ (ek ct : Str) raw x,
      runLayered body (nativePublicSourceReplyInput first prep core sink K C ek ct raw) x ≠ 0 →
        publicReplyRead (tape := (nativePublicSourceBase first prep core sink).packetSize K C)
          (first.outW.map core) x = raw) :
    let ℓ := Question.frameWidth 9
    let value (b : Bool) :=
      ((2 : ℝ)^S.genCoins κ L)⁻¹ * ∑ g : Qubits (S.genCoins κ L),
        let keys := S.gen κ L (List.ofFn g)
        ((2 : ℝ)^S.encCoins κ ℓ)⁻¹ * ∑ e : Qubits (S.encCoins κ ℓ),
          nativePublicSourceBranchValue first prep core sink K C body readout keys.2
            (S.enc κ keys.1 ((q b).fixedCode ℓ) (List.ofFn e))
    |value false - value true| =
      indcpaAdvantage S κ L ((nativePublicSourceBase first prep core sink).publicCpaProver K C
        (publicReplyContinuation (first.outW.map core) body) readout
        (true :: (q false).fixedCode (Question.frameWidth 9) ++ (q true).fixedCode (Question.frameWidth 9))) := by
  exact cvqcPrivate5_nativePublicSourceBranchValue_eq_indcpa_of_value S κ L K C first prep core sink body readout q hQ hCap
    (fun ek ct => nativePublicSourceBase_replyValue_of_support first prep core sink K C body readout ek ct (hSupport ek ct))

/-- The IND-CPA bound applies to the actual outcome-forgotten
first-response sum, with the original opaque challenge and raw reply
available to one common admissible continuation. -/
theorem nativePublicSourceBranchValue_hiding {n m : ℕ} (S : QFHEScheme) (κ L K C : ℕ)
    (first : RoundStep n) (prep : Layered n) (core : Fin n ↪ Fin m) (sink : Fin m)
    (body : Layered ((nativePublicSourceBase first prep core sink).dataSize K C))
    (readout : Fin ((nativePublicSourceBase first prep core sink).dataSize K C))
    (q : Bool → Question 9) (hQ : ∀ b, (q b).jointSize ≤ 3) (σ η : ℝ)
    (hCap : ∀ (b : Bool) (g : Qubits (S.genCoins κ L)) (e : Qubits (S.encCoins κ (Question.frameWidth 9))),
      let keys := S.gen κ L (List.ofFn g)
      keys.2.length ≤ K ∧ (S.enc κ keys.1 ((q b).fixedCode (Question.frameWidth 9)) (List.ofFn e)).length ≤ C)
    (hSize : ((nativePublicSourceBase first prep core sink).publicCpaProver K C
      (publicReplyContinuation (first.outW.map core) body) readout
      (true :: (q false).fixedCode (Question.frameWidth 9) ++ (q true).fixedCode (Question.frameWidth 9))).size ≤ σ)
    (hSecure : ∀ P : Prover, P.Valid → (P.size : ℝ) ≤ σ → indcpaAdvantage S κ L P ≤ η)
    (hProtected : ∀ l ∈ body, ∀ g ∈ l, ∀ u, historyMixingWire g = some u →
      ∀ r : Fin (first.outW.map core).length,
        coreWire (m + (first.outW.map core).length)
          ((nativePublicSourceBase first prep core sink).packetSize K C)
          (packetWire m (first.outW.map core).length r) ≠ u) :
    let ℓ := Question.frameWidth 9
    let value (b : Bool) :=
      ((2 : ℝ)^S.genCoins κ L)⁻¹ * ∑ g : Qubits (S.genCoins κ L),
        let keys := S.gen κ L (List.ofFn g)
        ((2 : ℝ)^S.encCoins κ ℓ)⁻¹ * ∑ e : Qubits (S.encCoins κ ℓ),
          nativePublicSourceBranchValue first prep core sink K C body readout keys.2
            (S.enc κ keys.1 ((q b).fixedCode ℓ) (List.ofFn e))
    |value false - value true| ≤ η := by
  have h := nativePublicSourceBranchValue_eq_indcpa S κ L K C first prep core sink body readout q hQ hCap hProtected
  exact h.trans_le (hSecure _ ((nativePublicSourceBase first prep core sink).publicCpaProver_valid K C _ _ _) hSize)

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativePublicRetainedResponse


set_option autoImplicit false
set_option maxRecDepth 6200
set_option maxHeartbeats 1250000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativePacket NativeFixedTranscript NativeFiniteChoice
open scoped Matrix Classical

/-- Reindex the ordered first report when its readout is embedded in a larger register. -/
def placedFirstReplyEquiv {n m : ℕ} (out : List (Fin n)) (core : Fin n ↪ Fin m) :
    Qubits out.length ≃ Qubits (out.map core).length :=
  Equiv.arrowCongr (finCongr (List.length_map (as := out) core).symm) (Equiv.refl Bool)

/-- Measuring the embedded report preserves initialized spectator coordinates. -/
theorem project_placedFirstReply {n m : ℕ} (out : List (Fin n)) (core : Fin n ↪ Fin m)
    (r : Qubits out.length) (ψ : QState n) :
    project (out.map core) (placedFirstReplyEquiv out core r) (Steane.onRegister core ψ) =
      Steane.onRegister core (project out r ψ) := by
  funext x
  have hBits : (∀ j : Fin (out.map core).length, x ((out.map core).get j) = placedFirstReplyEquiv out core r j) ↔
      ∀ j : Fin out.length, (x ∘ core) (out.get j) = r j := by
    let f := finCongr (List.length_map (as := out) core)
    have hg j : (out.map core).get j = core (out.get (f j)) := by
      simp [f,List.get_eq_getElem,finCongr,Fin.cast]
    have hr j : placedFirstReplyEquiv out core r j = r (f j) := rfl
    simp only [hg,hr]
    constructor
    · intro h j
      simpa only [Function.comp_apply,f.apply_symm_apply] using h (f.symm j)
    · intro h j
      exact h (f j)
  unfold project Steane.onRegister
  by_cases hx : Steane.outsideZero core x <;> simp only [hBits,hx,if_true,if_false,ite_self]

abbrev nativePublicRetainedBase {n : ℕ} (first : RoundStep n) (prep : Layered n) :=
  nativePublicSourceBase first prep (regularTagInputWire n) (retainedFlagWire n)

/-- Extract the physical chart while leaving the original public
challenge envelope and first raw response in separate registers. The
rest of the test can read both as classical controls. -/
def publicSourceChartBody {n : ℕ} (first : RoundStep n) (prep : Layered n) (K C : ℕ)
    (chart : Layered (regularTagWidth n))
    (body : Layered ((nativePublicRetainedBase first prep).dataSize K C)) :
    Layered ((nativePublicRetainedBase first prep).dataSize K C) :=
  let m := regularTagWidth n
  let r := (first.outW.map (regularTagInputWire n)).length
  let p := (nativePublicRetainedBase first prep).packetSize K C
  let tail : Layered (m+r+p) := body
  Steane.embedCircuit (coreWire (m+r) p) (Steane.embedCircuit (coreWire m r) chart) ++ tail

/-- The standard extracted chart before any forced twirl or suffix. -/
def retainedPublicExtractionBody {n : ℕ} (first B : RoundStep n) (prep : Layered n) (anchor : Fin 9) (K C : ℕ)
    (body : Layered ((nativePublicRetainedBase first prep).dataSize K C)) :
    Layered ((nativePublicRetainedBase first prep).dataSize K C) :=
  publicSourceChartBody first prep K C (nativeMarkedExtraction B anchor) body

/-- After the actual original first response, the public/private
division of the packet is unchanged by extraction. The raw reply
fiber is exactly the signed retained-source dilation on the original
projected response. -/
theorem nativePublicRetainedResponse_value {n : ℕ} (first B : RoundStep n) (prep : Layered n) (anchor : Fin 9) (K C : ℕ)
    (body : Layered ((nativePublicRetainedBase first prep).dataSize K C))
    (readout : Fin ((nativePublicRetainedBase first prep).dataSize K C)) (ek ct : Str) :
    let T := nativePublicRetainedBase first prep
    let msg := padEnc (tup [ek,ct])
    let bank := Steane.replaceBits (outputWire K C T.first.inW.length) (initial K C T.first.inW.length ek ct)
      (fun j => msg.getD j.val false)
    let φ := runLayered first.circ (loadX first.inW msg (runLayered prep (zeroState n)))
    nativePublicSourceBranchValue first prep (regularTagInputWire n) (retainedFlagWire n) K C
        (retainedPublicExtractionBody first B prep anchor K C body) readout ek ct =
      ∑ raw : Qubits first.outW.length, ∑ x, if x readout then
        ‖runLayered body (withPacket (withPacket
          (retainedSignedDataChart n (sourceSignedDilation B anchor *ᵥ project first.outW raw φ))
          (placedFirstReplyEquiv first.outW (regularTagInputWire n) raw)) bank) x‖^2 else 0 := by
  intro T msg bank φ
  let core := regularTagInputWire n
  let out := first.outW.map core
  let tape := T.packetSize K C
  let m := regularTagWidth n
  let area := m + out.length + tape
  let chart := nativeMarkedExtraction B anchor
  let e := placedFirstReplyEquiv first.outW core
  let step := retainedPublicExtractionBody first B prep anchor K C body
  let result (a : Qubits out.length) :=
    ∑ x : Qubits area, if x readout then ‖runLayered step (withPacket
      (withPacket (project out a (Steane.onRegister core φ)) a) bank) x‖^2 else 0
  change (∑ a, result a) = _
  rw [← e.sum_comp result]
  apply Finset.sum_congr rfl
  intro a _
  let state := project first.outW a φ
  unfold result
  rw [show project out (e a) (Steane.onRegister core φ) = Steane.onRegister core state from
    project_placedFirstReply first.outW core a φ]
  change (∑ x : Qubits area, if x readout then ‖runLayered
    (Steane.embedCircuit (coreWire (m+out.length) tape) (Steane.embedCircuit (coreWire m out.length) chart) ++
      (show Layered area from body))
    (withPacket (withPacket (Steane.onRegister core state) (e a)) bank) x‖^2 else 0) = _
  have hAppend (d e : Layered area) (ψ : QState area) : runLayered (d ++ e) ψ = runLayered e (runLayered d ψ) :=
    List.foldl_append ..
  rw [hAppend,withPacket_embed,withPacket_embed,nativeMarkedExtraction_apply]
  rfl

private theorem cvqcPrivate6_publicExtraction_target {n m : ℕ} (e : Fin n ↪ Fin m) (c : Layered n)
    (l : List (Instr m)) (hl : l ∈ Steane.embedCircuit e c) (g : Instr m) (hg : g ∈ l)
    (u : Fin m) (hu : historyMixingWire g = some u) : u ∈ Set.range e := by
  rcases List.mem_map.mp hl with ⟨w,_,rfl⟩
  rcases List.mem_map.mp hg with ⟨a,_,rfl⟩
  cases a <;> simp only [Steane.embedInstr,historyMixingWire,Option.some.injEq] at hu <;>
    first | exact ⟨_,hu⟩ | cases hu

private theorem cvqcPrivate6_readoutAlt_ne_data (m r tape : ℕ) (a : Fin r) (j : Fin m) :
    coreWire (m+r) tape (packetWire m r a) ≠ coreWire (m+r) tape (coreWire m r j) := by
  intro h
  have he := congrArg Fin.val ((coreWire (m+r) tape).injective h)
  change m+a.val = j.val at he
  have hJ := j.isLt
  omega

/-- Using the retained chart does not alter the copied first reply,
even when the original prover measures repeated report wires. -/
theorem publicSourceChartBody_protected {n : ℕ} (first : RoundStep n) (prep : Layered n) (K C : ℕ)
    (chart : Layered (regularTagWidth n)) (body : Layered ((nativePublicRetainedBase first prep).dataSize K C))
    (hBody : ∀ l ∈ body, ∀ g ∈ l, ∀ u, historyMixingWire g = some u →
      ∀ r : Fin (first.outW.map (regularTagInputWire n)).length,
        coreWire (regularTagWidth n + (first.outW.map (regularTagInputWire n)).length)
          ((nativePublicRetainedBase first prep).packetSize K C)
          (packetWire (regularTagWidth n) (first.outW.map (regularTagInputWire n)).length r) ≠ u) :
    ∀ l ∈ publicSourceChartBody first prep K C chart body,
      ∀ g ∈ l, ∀ u, historyMixingWire g = some u →
        ∀ r : Fin (first.outW.map (regularTagInputWire n)).length,
          coreWire (regularTagWidth n + (first.outW.map (regularTagInputWire n)).length)
            ((nativePublicRetainedBase first prep).packetSize K C)
            (packetWire (regularTagWidth n) (first.outW.map (regularTagInputWire n)).length r) ≠ u := by
  intro l hl g hg u hu a
  let m := regularTagWidth n
  let r := (first.outW.map (regularTagInputWire n)).length
  let p := (nativePublicRetainedBase first prep).packetSize K C
  let e := coreWire (m+r) p
  let c := Steane.embedCircuit (coreWire m r) chart
  have hParts : l ∈ Steane.embedCircuit e c ∨ l ∈ body := List.mem_append.mp hl
  rcases hParts with hExtract | hRest
  · rcases List.mem_map.mp hExtract with ⟨word,hWord,rfl⟩
    rcases List.mem_map.mp hg with ⟨t,hT,rfl⟩
    have hEmbedded : historyMixingWire (Steane.embedInstr e t) = (historyMixingWire t).map e := by cases t <;> rfl
    have hMapped : (historyMixingWire t).map e = some u := hEmbedded.symm.trans hu
    cases he : historyMixingWire t with
    | none => rw [he] at hMapped; cases hMapped
    | some j =>
      have hu' : e j = u := Option.some.inj
        ((congrArg (Option.map (e : Fin (m+r) → Fin (m+r+p))) he).symm.trans hMapped)
      obtain ⟨k,hk⟩ := cvqcPrivate6_publicExtraction_target (coreWire m r) chart word hWord t hT j he
      intro hBad
      exact cvqcPrivate6_readoutAlt_ne_data m r p a k (hBad.trans (hu'.symm.trans (congrArg e hk.symm)))
  · exact hBody l hRest g hg u hu a

end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativePublicSourceResidual


set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 1350000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativePacket
open scoped Matrix Classical

/-- The common continuation inserts only one of the physical words
used in the source residual. Both queries in a switch use that same
word. -/
inductive PublicSourceResidualWord where
  | reconstruct (phase : Qubits 9)
  | twirl (i : Fin 19) (pauli : Bool) (coins : Qubits i.val) (phase : Qubits 9)

def PublicSourceResidualWord.circuit (n : ℕ) (axes : SourceAxisRequest) :
    PublicSourceResidualWord → Layered (regularTagWidth n)
  | .reconstruct phase => classicalReconstructionWord axes phase []
  | .twirl i pauli coins phase => nativeTwirlOuterWord n i pauli coins ++ classicalReconstructionWord axes phase []

private noncomputable def cvqcPrivate7_residueUniformMean {A : Type*} [Fintype A] (f : A → ℝ) : ℝ :=
  (Fintype.card A : ℝ)⁻¹ * ∑ a, f a

private theorem cvqcPrivate7_residueUniformMean_sub {A : Type*} [Fintype A] (f g : A → ℝ) :
    cvqcPrivate7_residueUniformMean f - cvqcPrivate7_residueUniformMean g = cvqcPrivate7_residueUniformMean (fun a => f a - g a) := by
  simp only [cvqcPrivate7_residueUniformMean,Finset.sum_sub_distrib,mul_sub]

private theorem cvqcPrivate7_residueUniformMean_const {A : Type*} [Fintype A] [Nonempty A] (v : ℝ) :
    cvqcPrivate7_residueUniformMean (fun _ : A => v) = v := by
  have h : (Fintype.card A : ℝ) ≠ 0 := by exact_mod_cast (Fintype.card_pos (α := A)).ne'
  simp only [cvqcPrivate7_residueUniformMean,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← mul_assoc,inv_mul_cancel₀ h,one_mul]

private theorem cvqcPrivate7_residueUniformMean_abs_le {A : Type*} [Fintype A] [Nonempty A] (f : A → ℝ) (η : ℝ)
    (h : ∀ a, |f a| ≤ η) : |cvqcPrivate7_residueUniformMean f| ≤ η := by
  have hNonneg : 0 ≤ (Fintype.card A : ℝ)⁻¹ := by positivity
  rw [cvqcPrivate7_residueUniformMean,abs_mul,abs_of_nonneg hNonneg]
  calc
    _ ≤ (Fintype.card A : ℝ)⁻¹ * ∑ a, |f a| :=
      mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs f Finset.univ) hNonneg
    _ ≤ (Fintype.card A : ℝ)⁻¹ * ∑ _ : A, η :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => h a) hNonneg
    _ = η := cvqcPrivate7_residueUniformMean_const η

/-- The physical value of the source residual before any switch. Twirl
and report-dephasing records are privately averaged at their exact
weights. -/
noncomputable def publicSourceResidualScore (value : PublicSourceResidualWord → Question 9 → ℝ)
    (axes : SourceAxisRequest) (reference : Question 9) : ℝ :=
  let read (q : Question 9) := cvqcPrivate7_residueUniformMean (fun phase => value (.reconstruct phase) q)
  let twirl (i : Fin 19) (pauli : Bool) (q : Question 9) :=
    cvqcPrivate7_residueUniformMean (fun coins => cvqcPrivate7_residueUniformMean (fun phase => value (.twirl i pauli coins phase) q))
  let gap (i : Fin 19) (pauli : Bool) := twirl i pauli reference -
    cvqcPrivate7_residueUniformMean (fun W => twirl i pauli (forcedSourceQuestion i W))
  read (preparationQuestion 9 axes) - read reference +
    ∑ i : Fin 19, (1 / 2 : ℝ) * (gap i false - gap i true)

/-- The source residual uses twenty units of computational error,
including all original public records in each physical readout. -/
theorem publicSourceResidualScore_abs_le (value : PublicSourceResidualWord → Question 9 → ℝ)
    (axes : SourceAxisRequest) (reference : Question 9) (η : ℝ)
    (hRef : reference.jointSize ≤ 3)
    (hide : ∀ word q p, q.jointSize ≤ 3 → p.jointSize ≤ 3 → |value word q - value word p| ≤ η) :
    |publicSourceResidualScore value axes reference| ≤ 20 * η := by
  unfold publicSourceResidualScore
  let read (q : Question 9) := cvqcPrivate7_residueUniformMean (fun phase => value (.reconstruct phase) q)
  let twirl (i : Fin 19) (pauli : Bool) (q : Question 9) :=
    cvqcPrivate7_residueUniformMean (fun coins => cvqcPrivate7_residueUniformMean (fun phase => value (.twirl i pauli coins phase) q))
  let gap (i : Fin 19) (pauli : Bool) := twirl i pauli reference -
    cvqcPrivate7_residueUniformMean (fun W => twirl i pauli (forcedSourceQuestion i W))
  have hPrep (W : SourceAxisRequest) : (preparationQuestion 9 W).jointSize ≤ 3 := by
    change 0 ≤ 3
    decide
  have hRead : |read (preparationQuestion 9 axes) - read reference| ≤ η := by
    unfold read
    rw [cvqcPrivate7_residueUniformMean_sub]
    exact cvqcPrivate7_residueUniformMean_abs_le _ η (fun phase => hide (.reconstruct phase) _ _ (hPrep axes) hRef)
  have hGap (i : Fin 19) (b : Bool) : |gap i b| ≤ η := by
    have hMean : gap i b = cvqcPrivate7_residueUniformMean (fun W => twirl i b reference - twirl i b (forcedSourceQuestion i W)) := by
      rw [← cvqcPrivate7_residueUniformMean_sub,cvqcPrivate7_residueUniformMean_const]
    rw [hMean]
    apply cvqcPrivate7_residueUniformMean_abs_le
    intro W
    unfold twirl
    rw [cvqcPrivate7_residueUniformMean_sub]
    apply cvqcPrivate7_residueUniformMean_abs_le
    intro coins
    rw [cvqcPrivate7_residueUniformMean_sub]
    exact cvqcPrivate7_residueUniformMean_abs_le _ η (fun phase => hide (.twirl i b coins phase) _ _ hRef (hPrep (forcedSourceAxes i W)))
  let term (i : Fin 19) := (1 / 2 : ℝ) * (gap i false - gap i true)
  have hTerm (i : Fin 19) : |term i| ≤ η := by
    unfold term
    rw [abs_mul,abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have hTriangle := abs_sub_le (gap i false) (0 : ℝ) (gap i true)
    simp only [sub_zero,zero_sub,abs_neg] at hTriangle
    linarith only [hTriangle,hGap i false,hGap i true]
  have hSum : |∑ i, term i| ≤ 19 * η := by
    refine (Finset.abs_sum_le_sum_abs term Finset.univ).trans ?_
    calc
      _ ≤ ∑ _ : Fin 19, η := Finset.sum_le_sum (fun i _ => hTerm i)
      _ = _ := by simp [nsmul_eq_mul]
  change |read (preparationQuestion 9 axes) - read reference + ∑ i, term i| ≤ _
  exact (abs_add_le ..).trans (by linarith only [hRead,hSum])

/-- Insert the precise source extraction and one residual word before
the fixed public-record-aware suffix. -/
def nativePublicResidualBody {n : ℕ} (first B : RoundStep n) (prep : Layered n) (anchor : Fin 9)
    (axes : SourceAxisRequest) (K C : ℕ) (body : Layered ((nativePublicRetainedBase first prep).dataSize K C))
    (word : PublicSourceResidualWord) : Layered ((nativePublicRetainedBase first prep).dataSize K C) :=
  publicSourceChartBody first prep K C (nativeMarkedExtraction B anchor ++ word.circuit n axes) body

/-- The two-round adversary reads the challenge packet, the copied
first response and the reconstructed answer. -/
def nativePublicResidualAdversary {n : ℕ} (first B : RoundStep n) (prep : Layered n) (anchor : Fin 9)
    (axes : SourceAxisRequest) (K C : ℕ) (body : Layered ((nativePublicRetainedBase first prep).dataSize K C))
    (readout : Fin ((nativePublicRetainedBase first prep).dataSize K C))
    (word : PublicSourceResidualWord) (q p : Question 9) : Prover :=
  let T := nativePublicRetainedBase first prep
  let ℓ := Question.frameWidth 9
  T.publicCpaProver K C (publicReplyContinuation (first.outW.map (regularTagInputWire n))
    (nativePublicResidualBody first B prep anchor axes K C body word)) readout
    (true :: q.fixedCode ℓ ++ p.fixedCode ℓ)

/-- An accepted native source response with a fixed extraction, twirl
and label-reconstruction word. The ciphertext and the original raw
reply remain available to the suffix in every summand. -/
noncomputable def nativePublicResidualWordValue {n : ℕ} (S : QFHEScheme) (κ L K C : ℕ)
    (first B : RoundStep n) (prep : Layered n) (anchor : Fin 9) (axes : SourceAxisRequest)
    (body : Layered ((nativePublicRetainedBase first prep).dataSize K C))
    (readout : Fin ((nativePublicRetainedBase first prep).dataSize K C))
    (word : PublicSourceResidualWord) (q : Question 9) : ℝ :=
  let ℓ := Question.frameWidth 9
  ((2 : ℝ)^S.genCoins κ L)⁻¹ * ∑ g : Qubits (S.genCoins κ L),
    let keys := S.gen κ L (List.ofFn g)
    ((2 : ℝ)^S.encCoins κ ℓ)⁻¹ * ∑ e : Qubits (S.encCoins κ ℓ),
      nativePublicSourceBranchValue first prep (regularTagInputWire n) (retainedFlagWire n) K C
        (nativePublicResidualBody first B prep anchor axes K C body word) readout keys.2
        (S.enc κ keys.1 (q.fixedCode ℓ) (List.ofFn e))

/-- Under the binary IND-CPA guarantee at the actual adversary sizes,
the physical residual readout with the original public packet, raw
reply, and reconstructed label is bounded by twenty CPA errors. -/
theorem nativePublicSourceResidual_abs_le {n : ℕ} (S : QFHEScheme) (κ L K C : ℕ)
    (first B : RoundStep n) (prep : Layered n) (anchor : Fin 9) (axes : SourceAxisRequest)
    (reference : Question 9) (hRef : reference.jointSize ≤ 3)
    (body : Layered ((nativePublicRetainedBase first prep).dataSize K C))
    (readout : Fin ((nativePublicRetainedBase first prep).dataSize K C)) (σ η : ℝ)
    (hCap : ∀ (g : Qubits (S.genCoins κ L)) (e : Qubits (S.encCoins κ (Question.frameWidth 9))) (q : Str),
      q.length = Question.frameWidth 9 →
      let keys := S.gen κ L (List.ofFn g)
      keys.2.length ≤ K ∧ (S.enc κ keys.1 q (List.ofFn e)).length ≤ C)
    (hSize : ∀ word q p, q.jointSize ≤ 3 → p.jointSize ≤ 3 →
      ((nativePublicResidualAdversary first B prep anchor axes K C body readout word q p).size : ℝ) ≤ σ)
    (hSecure : ∀ P : Prover, P.Valid → (P.size : ℝ) ≤ σ → indcpaAdvantage S κ L P ≤ η)
    (hProtected : ∀ l ∈ body, ∀ g ∈ l, ∀ u, historyMixingWire g = some u →
      ∀ r : Fin (first.outW.map (regularTagInputWire n)).length,
        coreWire (regularTagWidth n + (first.outW.map (regularTagInputWire n)).length)
          ((nativePublicRetainedBase first prep).packetSize K C)
          (packetWire (regularTagWidth n) (first.outW.map (regularTagInputWire n)).length r) ≠ u) :
    |publicSourceResidualScore
      (nativePublicResidualWordValue S κ L K C first B prep anchor axes body readout) axes reference| ≤ 20 * η := by
  apply publicSourceResidualScore_abs_le _ axes reference η hRef
  intro word q p hq hp
  let challenge (b : Bool) := if b then p else q
  have hJoint (b : Bool) : (challenge b).jointSize ≤ 3 := by
    cases b
    · exact hq
    · exact hp
  have hFits (b : Bool) (g : Qubits (S.genCoins κ L)) (e : Qubits (S.encCoins κ (Question.frameWidth 9))) :
      let keys := S.gen κ L (List.ofFn g)
      keys.2.length ≤ K ∧ (S.enc κ keys.1 ((challenge b).fixedCode (Question.frameWidth 9)) (List.ofFn e)).length ≤ C :=
    hCap g e _ (sourceQuestion_frame_length (challenge b) (hJoint b))
  exact nativePublicSourceBranchValue_hiding S κ L K C first prep (regularTagInputWire n) (retainedFlagWire n)
    (nativePublicResidualBody first B prep anchor axes K C body word) readout challenge hJoint σ η hFits
    (hSize word q p hq hp) hSecure
    (publicSourceChartBody_protected first prep K C (nativeMarkedExtraction B anchor ++ word.circuit n axes) body hProtected)


private theorem cvqcPrivate7_residueCoinMean {k : ℕ} (f : Qubits k → ℝ) :
    cvqcPrivate7_residueUniformMean f = (1 / 2 : ℝ)^k * ∑ a, f a := by
  have h : Fintype.card (Qubits k) = 2^k := by simp [Qubits]
  simp only [cvqcPrivate7_residueUniformMean,h,Nat.cast_pow,Nat.cast_ofNat,one_div,inv_pow]

private theorem cvqcPrivate7_residualWord_reconstruct_average {n : ℕ} (axes : SourceAxisRequest) (v : Qubits 9)
    (finish : Matrix (RetainedBasis n) (RetainedBasis n) ℂ →ₗ[ℝ] ℝ) (X : RetainedDensity n) :
    cvqcPrivate7_residueUniformMean (fun phase => finish (markedAnswerRead v
      (nativeWordChannel (PublicSourceResidualWord.circuit n axes (.reconstruct phase)) X))) =
      finish (measureRetainedLabel n axes X v) := by
  rw [cvqcPrivate7_residueCoinMean]
  have h : ((1 / 2 : ℝ)^9) • ∑ phase : Qubits 9,
      nativeWordChannel (PublicSourceResidualWord.circuit n axes (.reconstruct phase)) X =
      classicalReconstruction axes X := by
    unfold classicalReconstruction
    rw [← reportPhaseWord_average]
    simp only [PublicSourceResidualWord.circuit,classicalReconstructionWord,List.append_nil,nativeWordChannel_append,
      LinearMap.comp_apply]
  change _ = finish (markedAnswerRead v (classicalReconstruction axes X))
  rw [← h,map_smul,map_sum,map_smul,map_sum,smul_eq_mul]

/-- The chosen physical residual words reconstruct exactly the signed
residual block in the stopped source expansion. Both the selected public
record and the final answer are available to the linear continuation. -/
theorem publicSourceResidualScore_eq_filtered {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (anchor : Fin 9) (axes : SourceAxisRequest) (reference : Question 9)
    (select : Question 9 → Finset (SourceRecord S κ L first)) (ρ : Matrix (Qubits n) (Qubits n) ℂ)
    (v : Qubits 9) (finish : Matrix (RetainedBasis n) (RetainedBasis n) ℂ →ₗ[ℝ] ℝ) :
    let X (q : Question 9) := nativeSourceFilteredQuestion S κ L first next anchor q (select q) ρ
    let value (w : PublicSourceResidualWord) (q : Question 9) :=
      finish (markedAnswerRead v (nativeWordChannel (w.circuit n axes) (X q)))
    publicSourceResidualScore value axes reference =
      finish (nativeSourceFilteredResidualMap S κ L first next anchor axes reference select ρ v) := by
  intro X value
  let J : RetainedDensity n →ₗ[ℝ] ℝ := finish.comp ((LinearMap.proj v).comp (measureRetainedLabel n axes))
  let E (i : Fin 19) (b : Bool) : RetainedDensity n →ₗ[ℝ] RetainedDensity n :=
    ((1 / 2 : ℝ)^i.val) • ∑ coins : Qubits i.val, nativeWordChannel (nativeTwirlOuterWord n i b coins)
  let alt (i : Fin 19) := sourceAxisMean (fun W => X (forcedSourceQuestion i W))
  let T (i : Fin 19) := sourceTwirlTerm (nativeTwirlGenerator n) i.val
  have hRead (q : Question 9) : cvqcPrivate7_residueUniformMean (fun phase => value (.reconstruct phase) q) = J (X q) :=
    cvqcPrivate7_residualWord_reconstruct_average axes v finish (X q)
  have hTwirl (i : Fin 19) (b : Bool) (q : Question 9) :
      cvqcPrivate7_residueUniformMean (fun coins => cvqcPrivate7_residueUniformMean (fun phase => value (.twirl i b coins phase) q)) = J (E i b (X q)) := by
    have h (coins : Qubits i.val) : cvqcPrivate7_residueUniformMean (fun phase => value (.twirl i b coins phase) q) =
        J (nativeWordChannel (nativeTwirlOuterWord n i b coins) (X q)) := by
      unfold value
      simp only [PublicSourceResidualWord.circuit,nativeWordChannel_append,LinearMap.comp_apply]
      exact cvqcPrivate7_residualWord_reconstruct_average axes v finish _
    simp only [h,cvqcPrivate7_residueCoinMean,E,LinearMap.smul_apply,LinearMap.sum_apply,map_smul,map_sum,smul_eq_mul]
  have hAxis (i : Fin 19) (b : Bool) :
      cvqcPrivate7_residueUniformMean (fun W => J (E i b (X (forcedSourceQuestion i W)))) = J (E i b (alt i)) := by
    simp only [alt,sourceAxisMean,cvqcPrivate7_residueUniformMean,map_smul,map_sum,smul_eq_mul]
  have hTerm (i : Fin 19) : ((1 / 2 : ℝ) *
      ((J (E i false (X reference)) - J (E i false (alt i))) -
       (J (E i true (X reference)) - J (E i true (alt i))))) = J (T i (X reference - alt i)) := by
    rw [← map_sub J,← map_sub J,← map_sub J,← smul_eq_mul,← map_smul,
      ← map_sub (E i false),← map_sub (E i true)]
    apply congrArg J
    simpa only [E,T,LinearMap.smul_apply,LinearMap.sum_apply] using (nativeSourceTwirlTerm_eq n i (X reference - alt i)).symm
  unfold publicSourceResidualScore
  simp only [hRead,hTwirl,hAxis,hTerm]
  rw [nativeSourceFilteredResidualMap_apply]
  change _ = J ((X (preparationQuestion 9 axes) - X reference) + ∑ i, T i (X reference - alt i))
  simp only [map_add,map_sub,map_sum]


/-- All evaluations of this residual use the fixed reference or a
preparation question with some sampled axes. -/
theorem publicSourceResidualScore_congr (axes : SourceAxisRequest) (reference : Question 9)
    (u w : PublicSourceResidualWord → Question 9 → ℝ)
    (h : ∀ word q, q = reference ∨ (∃ W, q = preparationQuestion 9 W) → u word q = w word q) :
    publicSourceResidualScore u axes reference = publicSourceResidualScore w axes reference := by
  have hRef (word : PublicSourceResidualWord) := h word reference (Or.inl rfl)
  have hAxis (word : PublicSourceResidualWord) (W : SourceAxisRequest) :=
    h word (preparationQuestion 9 W) (Or.inr ⟨W,rfl⟩)
  unfold publicSourceResidualScore
  simp only [forcedSourceQuestion,hRef,hAxis]

private theorem cvqcPrivate7_residueUniformMean_add {A : Type*} [Fintype A] (f g : A → ℝ) :
    cvqcPrivate7_residueUniformMean (fun a => f a + g a) = cvqcPrivate7_residueUniformMean f + cvqcPrivate7_residueUniformMean g := by
  simp only [cvqcPrivate7_residueUniformMean,Finset.sum_add_distrib,mul_add]

private theorem cvqcPrivate7_publicSourceResidualScore_add (axes : SourceAxisRequest) (reference : Question 9)
    (u w : PublicSourceResidualWord → Question 9 → ℝ) :
    publicSourceResidualScore (fun word q => u word q + w word q) axes reference =
      publicSourceResidualScore u axes reference + publicSourceResidualScore w axes reference := by
  unfold publicSourceResidualScore
  simp only [cvqcPrivate7_residueUniformMean_add,add_sub_add_comm,mul_add,Finset.sum_add_distrib]
  abel

/-- A common residual may retain any finite collection of original
public records as separate summands. -/
theorem publicSourceResidualScore_sum {I : Type*} (axes : SourceAxisRequest) (reference : Question 9)
    (T : Finset I) (value : I → PublicSourceResidualWord → Question 9 → ℝ) :
    publicSourceResidualScore (fun w q => ∑ j ∈ T, value j w q) axes reference =
      ∑ j ∈ T, publicSourceResidualScore (value j) axes reference := by
  induction T using Finset.induction_on with
  | empty => simp [publicSourceResidualScore,cvqcPrivate7_residueUniformMean]
  | @insert a s ha ih => simp only [Finset.sum_insert ha,cvqcPrivate7_publicSourceResidualScore_add,ih]

private theorem cvqcPrivate7_residueUniformMean_scale {I : Type*} [Fintype I] (weight : ℝ) (f : I → ℝ) :
    cvqcPrivate7_residueUniformMean (fun i => weight * f i) = weight * cvqcPrivate7_residueUniformMean f := by
  simp only [cvqcPrivate7_residueUniformMean,← Finset.mul_sum]
  ring

theorem publicSourceResidualScore_scale (axes : SourceAxisRequest) (reference : Question 9)
    (weight : ℝ) (value : PublicSourceResidualWord → Question 9 → ℝ) :
    publicSourceResidualScore (fun w q => weight * value w q) axes reference =
      weight * publicSourceResidualScore value axes reference := by
  unfold publicSourceResidualScore
  simp only [cvqcPrivate7_residueUniformMean_scale,← mul_sub,mul_left_comm (1/2 : ℝ) weight,← Finset.mul_sum,← mul_add]

/-- Averaging fixed choices of private nonchallenged advice commutes
with the complete signed source score, including its forced-axis and
twirl averages. -/
theorem publicSourceResidualScore_weighted (axes : SourceAxisRequest) (reference : Question 9)
    {A : Type*} [Fintype A] (weight : A → ℝ) (value : A → PublicSourceResidualWord → Question 9 → ℝ) :
    publicSourceResidualScore (fun w q => ∑ a, weight a * value a w q) axes reference =
      ∑ a, weight a * publicSourceResidualScore (value a) axes reference := by
  rw [publicSourceResidualScore_sum]
  exact Finset.sum_congr rfl (fun a _ => publicSourceResidualScore_scale axes reference (weight a) (value a))

/-- The physical challenge bound can be averaged over independent
advice without changing its constant or splitting any raw history. -/
theorem publicSourceResidualScore_weighted_abs_le (axes : SourceAxisRequest) (reference : Question 9)
    {A : Type*} [Fintype A] (weight : A → ℝ) (value : A → PublicSourceResidualWord → Question 9 → ℝ)
    (η : ℝ) (hNonneg : ∀ a, 0 ≤ weight a) (hTotal : ∑ a, weight a = 1)
    (hBound : ∀ a, |publicSourceResidualScore (value a) axes reference| ≤ η) :
    |publicSourceResidualScore (fun w q => ∑ a, weight a * value a w q) axes reference| ≤ η := by
  rw [publicSourceResidualScore_weighted]
  calc
    _ ≤ ∑ a, |weight a * publicSourceResidualScore (value a) axes reference| := Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑ a, weight a * η := by
      apply Finset.sum_le_sum
      intro a _
      rw [abs_mul,abs_of_nonneg (hNonneg a)]
      exact mul_le_mul_of_nonneg_left (hBound a) (hNonneg a)
    _ = η := by rw [← Finset.sum_mul,hTotal,one_mul]

end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeMarkedRealBranch


set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 6900

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript NativePacket
open scoped Matrix

/-- The idle marked module used by tests writes the unique blank sign
and label. It returns the unchanged original second-response branch
on the live prover register with its auxiliary chart initialized. -/
theorem nativeMarkedRoundBranch_of_real {n : ℕ} (B : RoundStep n) (anchor : Fin 9)
    (decoded : DefectSetting) (selected : MarkedContinuationSetting) (hReal : selected.policy = .real)
    (msg : Str) (ψ : QState n) (b : Bool) (label : Qubits 9) (raw : Qubits B.outW.length) :
    nativeMarkedRoundBranch B anchor decoded false b selected msg label raw ψ =
      if b = false ∧ label = (fun _ => false) then
        Steane.onRegister (regularTagInputWire n) (response (some B) msg ψ raw) else 0 := by
  classical
  cases b with
  | true =>
    rw [if_neg (fun h => Bool.false_ne_true h.1.symm),nativeMarkedRoundBranch_eq_second]
    have hZero : MarkedKeepLayout.signedBranch B anchor decoded false true ψ = 0 := by
      funext y
      simp [MarkedKeepLayout.signedBranch]
    rw [hZero,show runLayered (selected.word n) (0 : QState (regularTagWidth n)) = 0 from Steane.runLayered_zero _]
    have hReset : resetMarkedReport label (0 : QState (regularTagWidth n)) = 0 := by
      funext y
      simp [resetMarkedReport,reportSlice]
    rw [hReset,map_zero]
  | false =>
    by_cases hLabel : label = (fun _ => false)
    · subst label
      simp only [true_and,if_true]
      funext y
      let x : Qubits (regularTagWidth n+B.outW.length) := Fin.addCases y raw
      have hRaw : x ∘ packetWire (regularTagWidth n) B.outW.length = raw := by
        funext j
        exact Fin.addCases_right (motive := fun _ => Bool) j
      have hCore : x ∘ coreWire (regularTagWidth n) B.outW.length = y := by
        funext j
        exact Fin.addCases_left (motive := fun _ => Bool) j
      have hBranch := nativeMarkedRoundBranch_fiber B anchor decoded false false selected msg (fun _ => false) ψ x
      have hRead := run_realMarkedRound_reply B anchor decoded selected hReal msg ψ x
      dsimp only at hBranch hRead
      rw [hRaw,hCore] at hBranch hRead
      exact hBranch.symm.trans hRead
    · rw [if_neg (fun h => hLabel h.2),nativeMarkedRoundBranch_eq_second,selected.word_eq_nil_of_real n hReal]
      rw [show ∀ φ : QState (regularTagWidth n), runLayered [] φ = φ from fun _ => rfl,
        signedBranch_inactive_blank]
      have hReset : resetMarkedReport label (retainedSignedDataChart n (sourceSignedDilation B anchor *ᵥ ψ)) = 0 := by
        have hBit : ∃ j, label j = true := by
          by_contra h
          apply hLabel
          funext j
          cases hj : label j
          · rfl
          · exact (h ⟨j,hj⟩).elim
        obtain ⟨j,hj⟩ := hBit
        funext y
        change (if y ∘ (retainedLabelLayout n).report = (fun _ => false) then
          retainedSignedDataChart n (sourceSignedDilation B anchor *ᵥ ψ)
            (Steane.replaceBits (retainedLabelLayout n).report y label) else 0) = 0
        have hSelected : Steane.replaceBits (retainedLabelLayout n).report y label ((retainedLabelLayout n).report j) = true :=
          (Steane.replaceBits_inside (retainedLabelLayout n).report y label j).trans hj
        have hClean := retainedSignedDataChart_clean (sourceSignedDilation B anchor *ᵥ ψ)
          (Steane.replaceBits (retainedLabelLayout n).report y label)
          (Fin.castLE (by decide : 10 ≤ regularTagCount) j.succ) hSelected
        simp only [hClean,ite_self]
      rw [hReset,map_zero]

end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativePublicResidualRecordReplay


set_option autoImplicit false
set_option maxRecDepth 6200
set_option maxHeartbeats 1400000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativePacket
open scoped Matrix Classical

/-- Add the copied original raw reply and the public challenge packet to a
local retained ket. Its packet bank includes the exact outgoing padded
message. The private key and its generation coins are absent from it. -/
noncomputable def publicResidualRecordKet {n : ℕ} (first : RoundStep n) (prep : Layered n) (K C : ℕ)
    (ek ct : Str) (raw : Qubits first.outW.length) (ψ : QState (regularTagWidth n)) :
    QState ((nativePublicRetainedBase first prep).dataSize K C) :=
  let T := nativePublicRetainedBase first prep
  let bank := Steane.replaceBits (outputWire K C T.first.inW.length) (initial K C T.first.inW.length ek ct)
    (fun j => (padEnc (tup [ek,ct])).getD j.val false)
  withPacket (withPacket ψ (placedFirstReplyEquiv first.outW (regularTagInputWire n) raw)) bank

private theorem cvqcPrivate9_withPacket_scale {m p : ℕ} (ψ : QState m) (tape : Qubits p) (z : ℂ) :
    withPacket (z • ψ) tape = z • withPacket ψ tape := by
  funext x
  by_cases hx : x ∘ packetWire m p = tape <;>
    simp only [withPacket,hx,if_true,if_false,Pi.smul_apply,smul_eq_mul,mul_zero]

private theorem cvqcPrivate9_publicResidualRecordKet_smul {n : ℕ} (first : RoundStep n) (prep : Layered n) (K C : ℕ)
    (ek ct : Str) (raw : Qubits first.outW.length) (ψ : QState (regularTagWidth n)) (z : ℂ) :
    publicResidualRecordKet first prep K C ek ct raw (z • ψ) = z • publicResidualRecordKet first prep K C ek ct raw ψ := by
  let r := (first.outW.map (regularTagInputWire n)).length
  let p := (nativePublicRetainedBase first prep).packetSize K C
  let rawBits : Qubits r := placedFirstReplyEquiv first.outW (regularTagInputWire n) raw
  let T := nativePublicRetainedBase first prep
  let tape : Qubits p := Steane.replaceBits (outputWire K C T.first.inW.length) (initial K C T.first.inW.length ek ct)
    (fun j => (padEnc (tup [ek,ct])).getD j.val false)
  change withPacket (withPacket (z • ψ) rawBits) tape = z • withPacket (withPacket ψ rawBits) tape
  rw [cvqcPrivate9_withPacket_scale ψ,cvqcPrivate9_withPacket_scale]

private noncomputable def cvqcPrivate9_publicResidualRecordReadout {n : ℕ} (first : RoundStep n) (prep : Layered n) (K C : ℕ)
    (body : Layered ((nativePublicRetainedBase first prep).dataSize K C))
    (answer : Fin ((nativePublicRetainedBase first prep).dataSize K C))
    (ek ct : Str) (raw : Qubits first.outW.length) (ψ : QState (regularTagWidth n)) : ℝ :=
  ∑ x, if x answer then ‖runLayered body (publicResidualRecordKet first prep K C ek ct raw ψ) x‖^2 else 0

private theorem cvqcPrivate9_publicResidualRecordReadout_smul {n : ℕ} (first : RoundStep n) (prep : Layered n) (K C : ℕ)
    (body : Layered ((nativePublicRetainedBase first prep).dataSize K C))
    (answer : Fin ((nativePublicRetainedBase first prep).dataSize K C))
    (ek ct : Str) (raw : Qubits first.outW.length) (ψ : QState (regularTagWidth n)) (z : ℂ) :
    cvqcPrivate9_publicResidualRecordReadout first prep K C body answer ek ct raw (z • ψ) =
      ‖z‖^2 * cvqcPrivate9_publicResidualRecordReadout first prep K C body answer ek ct raw ψ := by
  unfold cvqcPrivate9_publicResidualRecordReadout
  rw [Finset.mul_sum]
  simp only [cvqcPrivate9_publicResidualRecordKet_smul,← nativeCircuitLinear_apply,map_smul,Pi.smul_apply,smul_eq_mul,norm_mul,mul_pow]
  apply Finset.sum_congr rfl
  intro x _
  cases x answer <;> simp

private theorem cvqcPrivate9_publicResidualBranchValue_extract {n : ℕ} (first B : RoundStep n) (prep : Layered n) (anchor : Fin 9)
    (K C : ℕ) (chart : Layered (regularTagWidth n))
    (body : Layered ((nativePublicRetainedBase first prep).dataSize K C))
    (answer : Fin ((nativePublicRetainedBase first prep).dataSize K C)) (ek ct : Str) :
    let message := padEnc (tup [ek,ct])
    let ψ := runLayered first.circ (loadX first.inW message (runLayered prep (zeroState n)))
    nativePublicSourceBranchValue first prep (regularTagInputWire n) (retainedFlagWire n) K C
      (publicSourceChartBody first prep K C (nativeMarkedExtraction B anchor ++ chart) body) answer ek ct =
      ∑ raw : Qubits first.outW.length, cvqcPrivate9_publicResidualRecordReadout first prep K C body answer ek ct raw
        (runLayered chart (retainedSignedDataChart n (sourceSignedDilation B anchor *ᵥ project first.outW raw ψ))) := by
  intro message ψ
  have hBody : publicSourceChartBody first prep K C (nativeMarkedExtraction B anchor ++ chart) body =
      retainedPublicExtractionBody first B prep anchor K C (publicSourceChartBody first prep K C chart body) := by
    simp only [publicSourceChartBody,retainedPublicExtractionBody,Steane.embedCircuit,List.map_append]
    exact List.append_assoc _ _ _
  rw [hBody,nativePublicRetainedResponse_value]
  apply Finset.sum_congr rfl
  intro raw _
  unfold cvqcPrivate9_publicResidualRecordReadout
  let γ := retainedSignedDataChart n (sourceSignedDilation B anchor *ᵥ project first.outW raw ψ)
  have hExtend : runLayered (publicSourceChartBody first prep K C chart body)
        (publicResidualRecordKet first prep K C ek ct raw γ) =
      runLayered body (publicResidualRecordKet first prep K C ek ct raw (runLayered chart γ)) := by
    let m := regularTagWidth n
    let r := (first.outW.map (regularTagInputWire n)).length
    let p := (nativePublicRetainedBase first prep).packetSize K C
    let tail : Layered (m+r+p) := body
    let localWord := Steane.embedCircuit (coreWire (m+r) p) (Steane.embedCircuit (coreWire m r) chart)
    let z : QState (m+r+p) := publicResidualRecordKet first prep K C ek ct raw γ
    change runLayered (localWord ++ tail) z = _
    have hAppend : runLayered (localWord ++ tail) z = runLayered tail (runLayered localWord z) :=
      List.foldl_append ..
    rw [hAppend]
    let σ : Qubits r := placedFirstReplyEquiv first.outW (regularTagInputWire n) raw
    let T := nativePublicRetainedBase first prep
    let tape : Qubits p := Steane.replaceBits (outputWire K C T.first.inW.length) (initial K C T.first.inW.length ek ct)
      (fun j => (padEnc (tup [ek,ct])).getD j.val false)
    change runLayered tail (runLayered localWord (withPacket (withPacket γ σ) tape)) =
      runLayered tail (withPacket (withPacket (runLayered chart γ) σ) tape)
    apply congrArg (runLayered tail)
    unfold localWord
    rw [withPacket_embed,withPacket_embed]
  change (∑ x, if x answer then ‖runLayered (publicSourceChartBody first prep K C chart body)
    (publicResidualRecordKet first prep K C ek ct raw γ) x‖^2 else 0) = _
  rw [hExtend]

/-- The physical CPA test and the selected-block instrument use the same
raw records and the same postselected retained ket, with exactly the two
private coin probabilities already included. The continuation can
inspect the original `(ek,ct)` packet and raw ciphertext answer. -/
theorem nativePublicResidualWordValue_eq_records {n : ℕ} (S : QFHEScheme) (κ L K C : ℕ)
    (first B : RoundStep n) (prep : Layered n) (anchor : Fin 9) (axes : SourceAxisRequest)
    (body : Layered ((nativePublicRetainedBase first prep).dataSize K C))
    (answer : Fin ((nativePublicRetainedBase first prep).dataSize K C))
    (word : PublicSourceResidualWord) (q : Question 9) :
    nativePublicResidualWordValue S κ L K C first B prep anchor axes body answer word q =
      ∑ r : SourceRecord S κ L first,
        let keys := S.gen κ L (List.ofFn r.1)
        let ct := S.enc κ keys.1 (q.fixedCode (Question.frameWidth 9)) (List.ofFn r.2.1)
        let ψ := compiledCHSHFirstState S κ L (Question.frameWidth 9) first (q.fixedCode (Question.frameWidth 9))
          (runLayered prep (zeroState n)) r
        let localState := runLayered (word.circuit n axes) (retainedSignedDataChart n (sourceSignedDilation B anchor *ᵥ ψ))
        nativeWordReadout body answer (Matrix.vecMulVec (publicResidualRecordKet first prep K C keys.2 ct r.2.2 localState)
          (star (publicResidualRecordKet first prep K C keys.2 ct r.2.2 localState))) := by
  unfold nativePublicResidualWordValue nativePublicResidualBody
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type,nativeWordReadout_dyad]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro g _
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  rw [cvqcPrivate9_publicResidualBranchValue_extract]
  let c := ((2 : ℝ)^S.genCoins κ L)⁻¹ * ((2 : ℝ)^S.encCoins κ (Question.frameWidth 9))⁻¹
  have hc : 0 ≤ c := by unfold c; positivity
  have hcSq : ‖(Real.sqrt c : ℂ)‖^2 = c := by
    rw [Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt hc]
  rw [← mul_assoc]
  change c * (∑ raw, _) = _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro raw _
  let keys := S.gen κ L (List.ofFn g)
  let ct := S.enc κ keys.1 (q.fixedCode (Question.frameWidth 9)) (List.ofFn e)
  let response := project first.outW raw (runLayered first.circ
    (loadX first.inW (padEnc (tup [keys.2,ct])) (runLayered prep (zeroState n))))
  let input := retainedSignedDataChart n (sourceSignedDilation B anchor *ᵥ response)
  let compiled := compiledCHSHFirstState S κ L (Question.frameWidth 9) first (q.fixedCode (Question.frameWidth 9))
    (runLayered prep (zeroState n)) (g,e,raw)
  let chart := word.circuit n axes
  let score := cvqcPrivate9_publicResidualRecordReadout first prep K C body answer keys.2 ct raw
  change c * score (runLayered chart input) =
    score (runLayered chart (retainedSignedDataChart n (sourceSignedDilation B anchor *ᵥ compiled)))
  have hCompiled : compiled = (Real.sqrt c : ℂ) • response := rfl
  have hInput : retainedSignedDataChart n (sourceSignedDilation B anchor *ᵥ compiled) = (Real.sqrt c : ℂ) • input := by
    rw [hCompiled,Matrix.mulVec_smul,map_smul]
  have hRun : runLayered chart ((Real.sqrt c : ℂ) • input) = (Real.sqrt c : ℂ) • runLayered chart input := calc
    _ = nativeCircuitLinear chart ((Real.sqrt c : ℂ) • input) := (nativeCircuitLinear_apply _ _).symm
    _ = (Real.sqrt c : ℂ) • runLayered chart input := by rw [map_smul,nativeCircuitLinear_apply]
  rw [hInput,hRun]
  unfold score
  rw [cvqcPrivate9_publicResidualRecordReadout_smul,hcSq]

end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativePublicResidualBlockJoin


set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 1500000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix Classical

noncomputable def nativePublicSourcePacketSupport {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first : RoundStep n) (ref : Question 9) : Finset (Str × Str) :=
  Finset.univ.image (fun p : Option SourceAxisRequest × SourceRecord S κ L first =>
    nativeSourceOriginalPacket S κ L first (p.1.elim ref (preparationQuestion 9)) p.2)

theorem nativePublicSourcePacketSupport_mem {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first : RoundStep n) (ref q : Question 9) (r : SourceRecord S κ L first)
    (hq : q = ref ∨ ∃ W, q = preparationQuestion 9 W) :
    nativeSourceOriginalPacket S κ L first q r ∈ nativePublicSourcePacketSupport S κ L first ref := by
  rcases hq with rfl | ⟨W,rfl⟩
  · exact Finset.mem_image.mpr ⟨(none,r),Finset.mem_univ _,rfl⟩
  · exact Finset.mem_image.mpr ⟨(some W,r),Finset.mem_univ _,rfl⟩

/-- The record-conditioned question density for a pure physical input
is the original preparation ket on exactly those raw records. -/
theorem nativeSourceFilteredQuestion_pure {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first B : RoundStep n) (anchor : Fin 9) (q : Question 9) (select : Finset (SourceRecord S κ L first)) (ψ : QState n) :
    nativeSourceFilteredQuestion S κ L first B anchor q select (Matrix.vecMulVec ψ (star ψ)) =
      ∑ r ∈ select,
        let φ := retainedSignedDataChart n (sourceSignedDilation B anchor *ᵥ
          compiledCHSHFirstState S κ L (Question.frameWidth 9) first (q.fixedCode (Question.frameWidth 9)) ψ r)
        Matrix.vecMulVec φ (star φ) := by
  unfold nativeSourceFilteredQuestion
  apply Finset.sum_congr rfl
  intro r _
  let K := retainedRecordOperator S κ L first B anchor q r
  change (K * Matrix.vecMulVec ψ (star ψ) * Kᴴ).submatrix (retainedLayoutBasis n) (retainedLayoutBasis n) = _
  rw [Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,← Matrix.star_mulVec,retainedRecordOperator_mulVec]
  ext x y
  simp only [Matrix.submatrix_apply,Matrix.vecMulVec_apply,Pi.star_apply,retainedLayoutState,LinearMap.coe_mk,
    AddHom.coe_mk,Equiv.symm_apply_apply]

/-- The relative readout of a fixed public native continuation on each
reconstructed-answer branch, including the original challenge packet
and raw reply copied to the physical record banks. -/
def PublicResidualSuffixMatches {n : ℕ} (S : QFHEScheme) (κ L K C : ℕ)
    (first B : RoundStep n) (prep : Layered n) (anchor : Fin 9) (axes : SourceAxisRequest)
    (body : Layered ((nativePublicRetainedBase first prep).dataSize K C))
    (answer : Fin ((nativePublicRetainedBase first prep).dataSize K C))
    (w : PublicSourceResidualWord) (q : Question 9)
    (finish : NativeSourcePublicRecord → Matrix (RetainedBasis n) (RetainedBasis n) ℂ →ₗ[ℝ] ℝ) : Prop :=
  ∀ r : SourceRecord S κ L first,
      let keys := S.gen κ L (List.ofFn r.1)
      let ct := S.enc κ keys.1 (q.fixedCode (Question.frameWidth 9)) (List.ofFn r.2.1)
      let ψ := compiledCHSHFirstState S κ L (Question.frameWidth 9) first (q.fixedCode (Question.frameWidth 9))
        (runLayered prep (zeroState n)) r
      let state := runLayered (w.circuit n axes) (retainedSignedDataChart n (sourceSignedDilation B anchor *ᵥ ψ))
      let packed := publicResidualRecordKet first prep K C keys.2 ct r.2.2 state
      nativeWordReadout body answer (Matrix.vecMulVec packed (star packed)) =
        ∑ v : Qubits 9, finish (tup [keys.2,ct],List.ofFn r.2.2,v)
          (markedAnswerRead v (Matrix.vecMulVec state (star state)))

/-- A physical suffix that reads the reconstructed answer through its
exact report instrument has the same public-record evaluation as the
selected-block readout. The premise specifies its literal record action
on the chart returned by the physical challenge and residual word. -/
theorem nativePublicResidualWordValue_eq_filteredRecords {n : ℕ} (S : QFHEScheme) (κ L K C : ℕ)
    (first B : RoundStep n) (prep : Layered n) (anchor : Fin 9) (axes : SourceAxisRequest)
    (body : Layered ((nativePublicRetainedBase first prep).dataSize K C))
    (answer : Fin ((nativePublicRetainedBase first prep).dataSize K C))
    (w : PublicSourceResidualWord) (ref q : Question 9) (hq : q = ref ∨ ∃ W, q = preparationQuestion 9 W)
    (finish : NativeSourcePublicRecord → Matrix (RetainedBasis n) (RetainedBasis n) ℂ →ₗ[ℝ] ℝ)
    (hSuffix : PublicResidualSuffixMatches S κ L K C first B prep anchor axes body answer w q finish) :
    let ψ := runLayered prep (zeroState n)
    nativePublicResidualWordValue S κ L K C first B prep anchor axes body answer w q =
      ∑ packet ∈ nativePublicSourcePacketSupport S κ L first ref,
        ∑ v : Qubits 9, finish (packet.1,packet.2,v)
          (markedAnswerRead v (nativeWordChannel (w.circuit n axes)
            (nativeSourceFilteredQuestion S κ L first B anchor q (nativeSourcePublicSelection S κ L first packet q)
              (Matrix.vecMulVec ψ (star ψ))))) := by
  intro ψ
  rw [nativePublicResidualWordValue_eq_records]
  unfold PublicResidualSuffixMatches at hSuffix
  simp only [hSuffix,nativeSourceFilteredQuestion_pure,map_sum,nativeWordChannel_dyad]
  let project := nativeSourceOriginalPacket S κ L first q
  let Z (r : SourceRecord S κ L first) :=
    let φ := compiledCHSHFirstState S κ L (Question.frameWidth 9) first (q.fixedCode (Question.frameWidth 9)) ψ r
    let state := runLayered (w.circuit n axes) (retainedSignedDataChart n (sourceSignedDilation B anchor *ᵥ φ))
    Matrix.vecMulVec state (star state)
  let F (packet : Str × Str) (r : SourceRecord S κ L first) :=
    ∑ v : Qubits 9, finish (packet.1,packet.2,v) (markedAnswerRead v (Z r))
  change (∑ r, F (project r) r) = ∑ packet ∈ nativePublicSourcePacketSupport S κ L first ref,
    ∑ v : Qubits 9, ∑ r ∈ (Finset.univ.filter fun r => project r = packet),
      finish (packet.1,packet.2,v) (markedAnswerRead v (Z r))
  have hm (r : SourceRecord S κ L first) (_ : r ∈ Finset.univ) :
      project r ∈ nativePublicSourcePacketSupport S κ L first ref :=
    nativePublicSourcePacketSupport_mem S κ L first ref q r hq
  calc
    _ = ∑ packet ∈ nativePublicSourcePacketSupport S κ L first ref,
        ∑ r ∈ Finset.univ.filter (fun r => project r = packet), F (project r) r :=
      (Finset.sum_fiberwise_of_maps_to hm (fun r => F (project r) r)).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro packet _
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ.filter fun r => project r = packet)]
      apply Finset.sum_congr rfl
      intro r hr
      have hp : project r = packet := (Finset.mem_filter.mp hr).2
      rw [hp]

/-- The actual public challenge score is exactly the sum of all signed
blocks retained by the continuation. The finite public support includes
every counterfactual packet the selected residual can send. -/
theorem nativePublicSourceResidual_eq_filteredSum {n : ℕ} (S : QFHEScheme) (κ L K C : ℕ)
    (first B : RoundStep n) (prep : Layered n) (anchor : Fin 9) (axes : SourceAxisRequest)
    (body : Layered ((nativePublicRetainedBase first prep).dataSize K C))
    (answer : Fin ((nativePublicRetainedBase first prep).dataSize K C)) (ref : Question 9)
    (finish : NativeSourcePublicRecord → Matrix (RetainedBasis n) (RetainedBasis n) ℂ →ₗ[ℝ] ℝ)
    (hSuffix : ∀ w q, q = ref ∨ (∃ W, q = preparationQuestion 9 W) →
      PublicResidualSuffixMatches S κ L K C first B prep anchor axes body answer w q finish) :
    let ψ := runLayered prep (zeroState n)
    publicSourceResidualScore (nativePublicResidualWordValue S κ L K C first B prep anchor axes body answer) axes ref =
      ∑ packet ∈ nativePublicSourcePacketSupport S κ L first ref, ∑ v : Qubits 9, finish (packet.1,packet.2,v)
        (nativeSourceFilteredResidualMap S κ L first B anchor axes ref (nativeSourcePublicSelection S κ L first packet)
          (Matrix.vecMulVec ψ (star ψ)) v) := by
  intro ψ
  let ρ := Matrix.vecMulVec ψ (star ψ)
  let value (packet : Str × Str) (v : Qubits 9) (w : PublicSourceResidualWord) (q : Question 9) :=
    finish (packet.1,packet.2,v) (markedAnswerRead v (nativeWordChannel (w.circuit n axes)
      (nativeSourceFilteredQuestion S κ L first B anchor q (nativeSourcePublicSelection S κ L first packet q) ρ)))
  let support := nativePublicSourcePacketSupport S κ L first ref
  calc
    _ = publicSourceResidualScore (fun w q => ∑ packet ∈ support, ∑ v, value packet v w q) axes ref :=
      publicSourceResidualScore_congr axes ref _ _ (fun w q hq =>
        nativePublicResidualWordValue_eq_filteredRecords S κ L K C first B prep anchor axes body answer w ref q hq finish
          (hSuffix w q hq))
    _ = _ := by
      rw [publicSourceResidualScore_sum]
      apply Finset.sum_congr rfl
      intro packet _
      rw [publicSourceResidualScore_sum]
      apply Finset.sum_congr rfl
      intro v _
      exact publicSourceResidualScore_eq_filtered S κ L first B anchor axes ref
        (nativeSourcePublicSelection S κ L first packet) ρ v (finish (packet.1,packet.2,v))

end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativePublicResidualProtectedReadout


set_option autoImplicit false
set_option maxRecDepth 5500
set_option maxHeartbeats 1200000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativePacket HonestSourceEval
open scoped Matrix Classical

/-- A native readout with an immutable classical history has exactly the
same probability when the history is projected at the input to the
readout. The circuit can use those bits as controls. -/
theorem nativeWordReadout_historyFiber_sum {m : ℕ} {H : Type*} [Fintype H] [DecidableEq H]
    (body : Layered m) (answer : Fin m) (read : Qubits m → H)
    (hRead : ∀ l ∈ body, ∀ g ∈ l, ∀ j, historyMixingWire g = some j →
      ∀ x b, read (Function.update x j b) = read x) (ψ : QState m) :
    nativeWordReadout body answer (Matrix.vecMulVec ψ (star ψ)) =
      ∑ h : H, nativeWordReadout body answer
        (Matrix.vecMulVec (markedHistoryFiber read h ψ) (star (markedHistoryFiber read h ψ))) := by
  simp only [nativeWordReadout_dyad]
  simp_rw [← runLayered_historyFiber read _ body hRead ψ]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_eq_single (read x)]
  · simp only [markedHistoryFiber,if_true]
  · intro h _ hn
    simp only [markedHistoryFiber,if_neg (Ne.symm hn),norm_zero,zero_pow (by decide : 2 ≠ 0),ite_self]
  · simp

private noncomputable def cvqcPrivate11_sourceReadoutRestoreLabel {n : ℕ} (v : Qubits 9) :
    QState (regularTagWidth n) →ₗ[ℂ] QState (regularTagWidth n) where
  toFun ψ x := if x ∘ (retainedLabelLayout n).report = v then
    ψ (Steane.replaceBits (retainedLabelLayout n).report x (fun _ => false)) else 0
  map_add' f g := by
    funext x
    by_cases hx : x ∘ (retainedLabelLayout n).report = v <;> simp only [hx,if_true,if_false,Pi.add_apply,add_zero]
  map_smul' c f := by
    funext x
    by_cases hx : x ∘ (retainedLabelLayout n).report = v <;>
      simp only [hx,if_true,if_false,Pi.smul_apply,smul_zero,RingHom.id_apply]

private theorem cvqcPrivate11_sourceReadoutRestoreLabel_reset {n : ℕ} (v : Qubits 9) (ψ : QState (regularTagWidth n)) :
    cvqcPrivate11_sourceReadoutRestoreLabel v (resetMarkedReport v ψ) =
      markedHistoryFiber (fun x => x ∘ (retainedLabelLayout n).report) v ψ := by
  funext x
  let e := (retainedLabelLayout n).report
  let y := Steane.replaceBits e x (fun _ => false)
  change (if x ∘ e = v then resetMarkedReport v ψ y else 0) = if x ∘ e = v then ψ x else 0
  by_cases hx : x ∘ e = v
  · rw [if_pos hx,if_pos hx]
    have hZero : y ∘ e = (fun _ => false) := funext (fun i => Steane.replaceBits_inside e x (fun _ : Fin 9 => false) i)
    rw [show resetMarkedReport v ψ y = reportSlice (retainedLabelLayout n) v ψ y from if_pos hZero]
    have hSet : Steane.replaceBits e y v = x := by
      funext i
      by_cases hi : i ∈ Set.range e
      · obtain ⟨j,rfl⟩ := hi
        exact (Steane.replaceBits_inside e y v j).trans (congrFun hx j).symm
      · exact (Steane.replaceBits_outside e y v i hi).trans (Steane.replaceBits_outside e x _ i hi)
    simp only [reportSlice,e,hSet]
  · rw [if_neg hx,if_neg hx]


private noncomputable def cvqcPrivate11_fixedPacketKetLinear {n p : ℕ} (tape : Qubits p) : QState n →ₗ[ℂ] QState (n+p) where
  toFun ψ := withPacket ψ tape
  map_add' f g := by
    funext x
    by_cases hx : x ∘ packetWire n p = tape <;> simp only [withPacket,hx,if_true,if_false,Pi.add_apply,add_zero]
  map_smul' c f := by
    funext x
    by_cases hx : x ∘ packetWire n p = tape <;>
      simp only [withPacket,hx,if_true,if_false,Pi.smul_apply,smul_zero,RingHom.id_apply]

private noncomputable def cvqcPrivate11_publicRecordKetLinear {n : ℕ} (first : RoundStep n) (prep : Layered n) (K C : ℕ)
    (ek ct : Str) (raw : Qubits first.outW.length) :
    QState (regularTagWidth n) →ₗ[ℂ] QState ((nativePublicRetainedBase first prep).dataSize K C) :=
  let T := nativePublicRetainedBase first prep
  let tape := Steane.replaceBits (outputWire K C T.first.inW.length) (initial K C T.first.inW.length ek ct)
    (fun j => (padEnc (tup [ek,ct])).getD j.val false)
  (cvqcPrivate11_fixedPacketKetLinear tape).comp (cvqcPrivate11_fixedPacketKetLinear (placedFirstReplyEquiv first.outW (regularTagInputWire n) raw))

/-- A retained chart wire in the complete two-round public CPA test. -/
def protectedSourceChartWire {n : ℕ} (first : RoundStep n) (prep : Layered n) (K C : ℕ)
    (j : Fin (regularTagWidth n)) : Fin ((nativePublicRetainedBase first prep).dataSize K C) :=
  let m := regularTagWidth n
  let r := (first.outW.map (regularTagInputWire n)).length
  let p := (nativePublicRetainedBase first prep).packetSize K C
  coreWire (m+r) p (coreWire m r j)

private theorem cvqcPrivate11_fixedPacket_historyFiber {m p : ℕ} {H : Type*} [DecidableEq H]
    (read : Qubits m → H) (h : H) (ψ : QState m) (tape : Qubits p) :
    markedHistoryFiber (fun x : Qubits (m+p) => read (x ∘ coreWire m p)) h (withPacket ψ tape) =
      withPacket (markedHistoryFiber read h ψ) tape := by
  funext x
  by_cases hTape : x ∘ packetWire m p = tape <;>
    simp only [markedHistoryFiber,withPacket,hTape,if_true,if_false,ite_self]

theorem publicRecordKet_labelFiber {n : ℕ} (first : RoundStep n) (prep : Layered n) (K C : ℕ)
    (ek ct : Str) (a : Qubits first.outW.length) (v : Qubits 9) (ψ : QState (regularTagWidth n)) :
    let localRead (x : Qubits (regularTagWidth n)) := x ∘ (retainedLabelLayout n).report
    let read (x : Qubits ((nativePublicRetainedBase first prep).dataSize K C)) :=
      localRead (x ∘ protectedSourceChartWire first prep K C)
    markedHistoryFiber read v (publicResidualRecordKet first prep K C ek ct a ψ) =
      publicResidualRecordKet first prep K C ek ct a (markedHistoryFiber localRead v ψ) := by
  intro localRead read
  let m := regularTagWidth n
  let r := (first.outW.map (regularTagInputWire n)).length
  let p := (nativePublicRetainedBase first prep).packetSize K C
  let raw : Qubits r := placedFirstReplyEquiv first.outW (regularTagInputWire n) a
  let T := nativePublicRetainedBase first prep
  let tape : Qubits p := Steane.replaceBits (outputWire K C T.first.inW.length) (initial K C T.first.inW.length ek ct)
    (fun j => (padEnc (tup [ek,ct])).getD j.val false)
  let intermediate (x : Qubits (m+r)) := localRead (x ∘ coreWire m r)
  have hOuter := cvqcPrivate11_fixedPacket_historyFiber intermediate v (withPacket ψ raw) tape
  have hInner := cvqcPrivate11_fixedPacket_historyFiber localRead v ψ raw
  exact hOuter.trans (congrArg (fun (φ : QState (m+r)) => withPacket φ tape) hInner)

private noncomputable def cvqcPrivate11_protectedSourceAttach {n : ℕ} (first : RoundStep n) (prep : Layered n) (K C : ℕ)
    (r : NativeSourcePublicRecord) : (RetainedBasis n → ℂ) →ₗ[ℂ]
      QState ((nativePublicRetainedBase first prep).dataSize K C) :=
  let chart : (RetainedBasis n → ℂ) →ₗ[ℂ] QState (regularTagWidth n) :=
    ⟨⟨fun v => v ∘ retainedLayoutBasis n, fun _ _ => rfl⟩,fun _ _ => rfl⟩
  let a : Qubits first.outW.length := fun i => r.2.1.getD i.val false
  (cvqcPrivate11_publicRecordKetLinear first prep K C (packetEvaluationKey r.1) (packetCiphertext r.1) a).comp
    ((cvqcPrivate11_sourceReadoutRestoreLabel r.2.2).comp chart)

/-- The record-conditioned effect of a native suffix. To replay a selected
branch, its measured label is restored and its original public packet
and raw reply are installed in the same input registers. -/
noncomputable def publicResidualProtectedFinish {n : ℕ} (first : RoundStep n) (prep : Layered n) (K C : ℕ)
    (body : Layered ((nativePublicRetainedBase first prep).dataSize K C))
    (answer : Fin ((nativePublicRetainedBase first prep).dataSize K C)) (r : NativeSourcePublicRecord) :
    Matrix (RetainedBasis n) (RetainedBasis n) ℂ →ₗ[ℝ] ℝ :=
  let M := (cvqcPrivate11_protectedSourceAttach first prep K C r).toMatrix'
  let extend : Matrix (RetainedBasis n) (RetainedBasis n) ℂ →ₗ[ℝ]
      Matrix (Qubits ((nativePublicRetainedBase first prep).dataSize K C))
        (Qubits ((nativePublicRetainedBase first prep).dataSize K C)) ℂ :=
    { toFun := fun ρ => M * ρ * Mᴴ
      map_add' := by intro ρ σ; simp only [Matrix.mul_add,Matrix.add_mul]
      map_smul' := by intro c ρ; simp only [RingHom.id_apply,Matrix.mul_smul,Matrix.smul_mul] }
  (nativeWordReadout body answer).comp extend

theorem publicResidualProtectedFinish_branch {n : ℕ} (first : RoundStep n) (prep : Layered n) (K C : ℕ)
    (body : Layered ((nativePublicRetainedBase first prep).dataSize K C))
    (answer : Fin ((nativePublicRetainedBase first prep).dataSize K C))
    (ek ct : Str) (a : Qubits first.outW.length) (v : Qubits 9) (ψ : QState (regularTagWidth n)) :
    let localRead := fun x : Qubits (regularTagWidth n) => x ∘ (retainedLabelLayout n).report
    let projected := publicResidualRecordKet first prep K C ek ct a (markedHistoryFiber localRead v ψ)
    publicResidualProtectedFinish first prep K C body answer (tup [ek,ct],List.ofFn a,v)
      (markedAnswerRead v (Matrix.vecMulVec ψ (star ψ))) =
    nativeWordReadout body answer (Matrix.vecMulVec projected (star projected)) := by
  intro localRead projected
  let e := retainedLayoutBasis n
  let reset : RetainedBasis n → ℂ := resetMarkedReport v ψ ∘ e.symm
  have hBlock : markedAnswerRead v (Matrix.vecMulVec ψ (star ψ)) = Matrix.vecMulVec reset (star reset) := by
    have hReset := markedReportReset_dyad v ψ ψ
    dsimp only at hReset
    ext x y
    have hxy := congrFun (congrFun hReset (e.symm x)) (e.symm y)
    simpa only [e,reset,Function.comp_apply,Matrix.submatrix_apply,Matrix.vecMulVec_apply,Pi.star_apply,Equiv.apply_symm_apply] using hxy
  have hA : cvqcPrivate11_protectedSourceAttach first prep K C (tup [ek,ct],List.ofFn a,v) reset = projected := by
    have ha : (fun i : Fin first.outW.length => (List.ofFn a).getD i.val false) = a := by
      funext i
      rw [List.getD_eq_getElem?_getD,List.getElem?_ofFn,dif_pos i.isLt]
      rfl
    have hPre : reset ∘ e = resetMarkedReport v ψ := by
      funext y
      simp only [reset,Function.comp_apply,Equiv.symm_apply_apply]
    change cvqcPrivate11_publicRecordKetLinear first prep K C (packetEvaluationKey (tup [ek,ct])) (packetCiphertext (tup [ek,ct]))
      (fun i => (List.ofFn a).getD i.val false) (cvqcPrivate11_sourceReadoutRestoreLabel v (reset ∘ e)) = projected
    rw [packetEvaluationKey_tup,packetCiphertext_tup,ha,hPre,cvqcPrivate11_sourceReadoutRestoreLabel_reset]
    rfl
  let M := (cvqcPrivate11_protectedSourceAttach first prep K C (tup [ek,ct],List.ofFn a,v)).toMatrix'
  have hApply : M *ᵥ reset = projected := (LinearMap.toMatrix'_mulVec _ _).trans hA
  change nativeWordReadout body answer (M * markedAnswerRead v (Matrix.vecMulVec ψ (star ψ)) * Mᴴ) = _
  rw [hBlock,Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,← Matrix.star_mulVec,hApply]

/-- The source readout criterion is automatic for any physical suffix
whose gate targets leave its reconstructed answer wires intact. Such a
suffix can use the entire measured answer and the opaque public packet. -/
theorem publicResidualSuffixMatches_of_protected {n : ℕ} (S : QFHEScheme) (κ L K C : ℕ)
    (first B : RoundStep n) (prep : Layered n) (anchor : Fin 9) (axes : SourceAxisRequest)
    (body : Layered ((nativePublicRetainedBase first prep).dataSize K C))
    (answer : Fin ((nativePublicRetainedBase first prep).dataSize K C))
    (hOff : ∀ l ∈ body, ∀ g ∈ l, ∀ j, historyMixingWire g = some j →
      ∀ i, protectedSourceChartWire first prep K C ((retainedLabelLayout n).report i) ≠ j)
    (w : PublicSourceResidualWord) (q : Question 9) :
    PublicResidualSuffixMatches S κ L K C first B prep anchor axes body answer w q
      (publicResidualProtectedFinish first prep K C body answer) := by
  intro r keys ct ψ state packed
  let wire (i : Fin 9) := protectedSourceChartWire first prep K C ((retainedLabelLayout n).report i)
  let read (x : Qubits ((nativePublicRetainedBase first prep).dataSize K C)) := x ∘ wire
  have hRead (l : List (Instr ((nativePublicRetainedBase first prep).dataSize K C))) (hl : l ∈ body)
      (g : Instr ((nativePublicRetainedBase first prep).dataSize K C)) (hg : g ∈ l)
      (j : Fin ((nativePublicRetainedBase first prep).dataSize K C)) (hj : historyMixingWire g = some j)
      (x : Qubits ((nativePublicRetainedBase first prep).dataSize K C)) (b : Bool) :
      read (Function.update x j b) = read x := by
    funext i
    exact Function.update_of_ne (hOff l hl g hg j hj i) b x
  rw [nativeWordReadout_historyFiber_sum body answer read hRead]
  apply Finset.sum_congr rfl
  intro v _
  have hFiber : markedHistoryFiber read v packed = publicResidualRecordKet first prep K C keys.2 ct r.2.2
      (markedHistoryFiber (fun x => x ∘ (retainedLabelLayout n).report) v state) :=
    publicRecordKet_labelFiber first prep K C keys.2 ct r.2.2 v state
  rw [hFiber]
  exact (publicResidualProtectedFinish_branch first prep K C body answer keys.2 ct r.2.2 v state).symm

/-- The concrete source residual is bounded by the twenty original
public-packet distinguishing errors when the acceptance continuation
preserves its classical raw and reconstructed records. -/
theorem nativePublicSourceResidual_filteredSum_abs_le {n : ℕ} (S : QFHEScheme) (κ L K C : ℕ)
    (first B : RoundStep n) (prep : Layered n) (anchor : Fin 9) (axes : SourceAxisRequest)
    (reference : Question 9) (hRef : reference.jointSize ≤ 3)
    (body : Layered ((nativePublicRetainedBase first prep).dataSize K C))
    (answer : Fin ((nativePublicRetainedBase first prep).dataSize K C)) (σ η : ℝ)
    (hCap : ∀ (g : Qubits (S.genCoins κ L)) (e : Qubits (S.encCoins κ (Question.frameWidth 9))) (q : Str),
      q.length = Question.frameWidth 9 →
      let keys := S.gen κ L (List.ofFn g)
      keys.2.length ≤ K ∧ (S.enc κ keys.1 q (List.ofFn e)).length ≤ C)
    (hSize : ∀ (word : PublicSourceResidualWord) (q p : Question 9), q.jointSize ≤ 3 → p.jointSize ≤ 3 →
      ((nativePublicResidualAdversary first B prep anchor axes K C body answer word q p).size : ℝ) ≤ σ)
    (hSecure : ∀ P : Prover, P.Valid → (P.size : ℝ) ≤ σ → indcpaAdvantage S κ L P ≤ η)
    (hProtectedRaw : ∀ l ∈ body, ∀ g ∈ l, ∀ u, historyMixingWire g = some u →
      ∀ r : Fin (first.outW.map (regularTagInputWire n)).length,
        coreWire (regularTagWidth n + (first.outW.map (regularTagInputWire n)).length)
          ((nativePublicRetainedBase first prep).packetSize K C)
          (packetWire (regularTagWidth n) (first.outW.map (regularTagInputWire n)).length r) ≠ u)
    (hProtectedLabel : ∀ l ∈ body, ∀ g ∈ l, ∀ j, historyMixingWire g = some j →
      ∀ i, protectedSourceChartWire first prep K C ((retainedLabelLayout n).report i) ≠ j) :
    let ψ := runLayered prep (zeroState n)
    let finish := publicResidualProtectedFinish first prep K C body answer
    |∑ packet ∈ nativePublicSourcePacketSupport S κ L first reference, ∑ v : Qubits 9, finish (packet.1,packet.2,v)
      (nativeSourceFilteredResidualMap S κ L first B anchor axes reference (nativeSourcePublicSelection S κ L first packet)
        (Matrix.vecMulVec ψ (star ψ)) v)| ≤ 20 * η := by
  intro ψ finish
  rw [← nativePublicSourceResidual_eq_filteredSum S κ L K C first B prep anchor axes body answer reference finish
    (fun word q _ => publicResidualSuffixMatches_of_protected S κ L K C first B prep anchor axes body answer hProtectedLabel word q)]
  exact nativePublicSourceResidual_abs_le S κ L K C first B prep anchor axes reference hRef body answer σ η hCap hSize hSecure hProtectedRaw

end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativePublicResidualBudget


set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 6500

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativePacket NativeFixedTranscript

private theorem cvqcPrivate12_append_numInstr {n : ℕ} (u v : Layered n) : numInstr (u++v) = numInstr u+numInstr v :=
  by simp [numInstr]

/-- A fixed local residual word uses a uniform number of native gates,
including phase randomization and dephasing of the reconstructed report. -/
theorem PublicSourceResidualWord.circuit_size_le {n : ℕ} (axes : SourceAxisRequest) (w : PublicSourceResidualWord) :
    numInstr (w.circuit n axes) ≤ 48904 := by
  cases w with
  | reconstruct phase =>
    change numInstr (classicalReconstructionWord axes phase ([] : Layered (regularTagWidth n))) ≤ _
    have h := classicalReconstructionWord_size axes phase ([] : Layered (regularTagWidth n))
    simp only [numInstr,List.map_nil,List.sum_nil,Nat.add_zero] at h
    exact h.trans (by decide)
  | twirl i pauli coins phase =>
    change numInstr (nativeTwirlOuterWord n i pauli coins++classicalReconstructionWord axes phase []) ≤ _
    rw [cvqcPrivate12_append_numInstr]
    have hTwirl := nativeTwirlOuterWord_size n i pauli coins
    have hReconstruct := classicalReconstructionWord_size axes phase ([] : Layered (regularTagWidth n))
    have hr : numInstr (classicalReconstructionWord axes phase ([] : Layered (regularTagWidth n))) ≤ 48771 := hReconstruct
    omega

/-- The challenge-independent size bound for the selected residual
adversary. All later stages contribute only their actual native gate count. -/
def nativePublicResidualAdversaryBudget {n : ℕ} (first B : RoundStep n) (prep : Layered n)
    (anchor : Fin 9) (K C continuation : ℕ) : ℕ :=
  let T := nativePublicRetainedBase first prep
  2*T.dataSize K C+2*(K+C)+3*(1+2*Question.frameWidth 9)+
    numInstr T.prepare+numInstr (responseAny T.first K C)+first.outW.length+
    numInstr (flaggedPauliDilation B anchor)+parityFactorBudget B+48936+continuation

set_option backward.isDefEq.respectTransparency false in
/-- The two-round residual CPA adversary's size is bounded by its
sequential continuation budget, original first response, and the explicit
packet, copy, and extraction costs. This includes the original encrypted
query envelope for both choices of challenge. -/
theorem nativePublicResidualAdversary_size_le {n : ℕ} (first B : RoundStep n) (prep : Layered n)
    (anchor : Fin 9) (axes : SourceAxisRequest) (K C : ℕ)
    (body : Layered ((nativePublicRetainedBase first prep).dataSize K C))
    (answer : Fin ((nativePublicRetainedBase first prep).dataSize K C))
    (w : PublicSourceResidualWord) (q p : Question 9) (hQ : q.jointSize ≤ 3) (hP : p.jointSize ≤ 3) :
    (nativePublicResidualAdversary first B prep anchor axes K C body answer w q p).size ≤
      nativePublicResidualAdversaryBudget first B prep anchor K C (numInstr body) := by
  let T := nativePublicRetainedBase first prep
  let ℓ := Question.frameWidth 9
  let reply := true :: q.fixedCode ℓ++p.fixedCode ℓ
  let out := first.outW.map (regularTagInputWire n)
  let residual := nativePublicResidualBody first B prep anchor axes K C body w
  let cont := publicReplyContinuation out residual
  have hReply : reply.length = 1+2*ℓ := by
    change ((true :: q.fixedCode ℓ)++p.fixedCode ℓ).length = _
    have hq : (q.fixedCode ℓ).length = ℓ := sourceQuestion_frame_length q hQ
    have hp : (p.fixedCode ℓ).length = ℓ := sourceQuestion_frame_length p hP
    rw [List.length_append,List.length_cons,hq,hp]
    omega
  have hExpr : numInstr residual = numInstr (nativeMarkedExtraction B anchor)+numInstr (w.circuit n axes)+numInstr body := by
    unfold residual nativePublicResidualBody publicSourceChartBody
    simp only [cvqcPrivate12_append_numInstr,NativeRoutedLookup.embedCircuit_numInstr]
  have hCopy : numInstr cont ≤ first.outW.length+numInstr residual := by
    unfold cont publicReplyContinuation
    simp only [cvqcPrivate12_append_numInstr,NativeRoutedLookup.embedCircuit_numInstr]
    have h := copyReport_numInstr_le (Function.Embedding.refl _) out
    simpa only [out,List.length_map] using Nat.add_le_add_right h (numInstr residual)
  have hSize := T.publicCpaProver_size_le K C cont answer reply
  change (nativePublicResidualAdversary first B prep anchor axes K C body answer w q p).size ≤ _ at hSize
  have hExtract := nativeMarkedExtraction_size_le B anchor
  have hResidual := w.circuit_size_le (n := n) axes
  change _ ≤ 2*(T.dataSize K C+reply.length)+2*(K+C)+reply.length+
    numInstr T.prepare+numInstr cont+numInstr (responseAny T.first K C)+1 at hSize
  change _ ≤ 2*T.dataSize K C+2*(K+C)+3*(1+2*ℓ)+numInstr T.prepare+
    numInstr (responseAny T.first K C)+first.outW.length+numInstr (flaggedPauliDilation B anchor)+
    parityFactorBudget B+48936+numInstr body
  omega

/-- All polarized terms use the same bounded
sequential test. The size bound is uniform in the encrypted questions. -/
theorem nativePublicSourceResidual_abs_le_of_budget {n : ℕ} (S : QFHEScheme) (κ L K C : ℕ)
    (first B : RoundStep n) (prep : Layered n) (anchor : Fin 9) (axes : SourceAxisRequest)
    (reference : Question 9) (hRef : reference.jointSize ≤ 3)
    (body : Layered ((nativePublicRetainedBase first prep).dataSize K C))
    (readout : Fin ((nativePublicRetainedBase first prep).dataSize K C)) (σ η : ℝ)
    (hCap : ∀ (g : Qubits (S.genCoins κ L)) (e : Qubits (S.encCoins κ (Question.frameWidth 9))) (q : Str),
      q.length = Question.frameWidth 9 →
      let keys := S.gen κ L (List.ofFn g)
      keys.2.length ≤ K ∧ (S.enc κ keys.1 q (List.ofFn e)).length ≤ C)
    (hBudget : (nativePublicResidualAdversaryBudget first B prep anchor K C (numInstr body) : ℝ) ≤ σ)
    (hSecure : ∀ P : Prover, P.Valid → (P.size : ℝ) ≤ σ → indcpaAdvantage S κ L P ≤ η)
    (hProtected : ∀ l ∈ body, ∀ g ∈ l, ∀ u, historyMixingWire g = some u →
      ∀ r : Fin (first.outW.map (regularTagInputWire n)).length,
        coreWire (regularTagWidth n + (first.outW.map (regularTagInputWire n)).length)
          ((nativePublicRetainedBase first prep).packetSize K C)
          (packetWire (regularTagWidth n) (first.outW.map (regularTagInputWire n)).length r) ≠ u) :
    |publicSourceResidualScore
      (nativePublicResidualWordValue S κ L K C first B prep anchor axes body readout) axes reference| ≤ 20 * η := by
  apply nativePublicSourceResidual_abs_le S κ L K C first B prep anchor axes reference hRef body readout σ η hCap
    _ hSecure hProtected
  intro w q p hq hp
  have h := nativePublicResidualAdversary_size_le first B prep anchor axes K C body readout w q p hq hp
  exact (by exact_mod_cast h : ((nativePublicResidualAdversary first B prep anchor axes K C body readout w q p).size : ℝ) ≤
    (nativePublicResidualAdversaryBudget first B prep anchor K C (numInstr body) : ℝ)).trans hBudget

end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativePublicResidualSavedLabel


set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 1400000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativePacket HonestSourceEval
open scoped Matrix Classical

/-- Move the history projection through a physical copy and preserve the
saved record through the downstream readout. The original record can
subsequently be reset or reused. -/
theorem nativeWordReadout_historyFiber_sum_copy {m : ℕ} {H : Type*} [Fintype H] [DecidableEq H]
    (copy body : Layered m) (answer : Fin m) (before saved : Qubits m → H) (ψ : QState m)
    (hCopy : ∀ h, markedHistoryFiber saved h (runLayered copy ψ) = runLayered copy (markedHistoryFiber before h ψ))
    (hRead : ∀ l ∈ body, ∀ g ∈ l, ∀ j, historyMixingWire g = some j →
      ∀ x b, saved (Function.update x j b) = saved x) :
    nativeWordReadout (copy ++ body) answer (Matrix.vecMulVec ψ (star ψ)) =
      ∑ h : H, nativeWordReadout (copy ++ body) answer
        (Matrix.vecMulVec (markedHistoryFiber before h ψ) (star (markedHistoryFiber before h ψ))) := by
  simp only [nativeWordReadout_append,LinearMap.comp_apply,nativeWordChannel_dyad]
  rw [nativeWordReadout_historyFiber_sum body answer saved hRead]
  simp only [hCopy]

private theorem cvqcPrivate13_nativeGather_historyFiber_copy {m k : ℕ} (L : NativeWireGather.Layout m k k)
    (hRoute : ∀ i, L.route i = some i) (ψ : QState m)
    (hFresh : ∀ x, ψ x ≠ 0 → x ∘ L.output = (fun _ => false)) (v : Qubits k) :
    markedHistoryFiber (fun x => x ∘ L.output) v (runLayered (NativeWireGather.circuit L) ψ) =
      runLayered (NativeWireGather.circuit L) (markedHistoryFiber (fun x => x ∘ L.input) v ψ) := by
  funext x
  simp only [markedHistoryFiber,NativeWireGather.run_circuit]
  let y := NativeWireGather.gatherBasis L x
  change (if x ∘ L.output = v then ψ y else 0) = if y ∘ L.input = v then ψ y else 0
  by_cases hy : ψ y = 0
  · simp [hy]
  · have hInput : y ∘ L.input = x ∘ L.input := by
      funext i
      exact NativeWireGather.gatherBasis_outside _ _ _ (fun ⟨j, h⟩ => L.disjoint i j h.symm)
    have hCopy : x ∘ L.output = y ∘ L.input := by
      funext i
      have hBit := NativeWireGather.gatherBasis_output L x i
      have hZero := congrFun (hFresh y hy) i
      simp [NativeWireGather.gathered,hRoute] at hBit
      have hX := hBit.symm.trans hZero
      have hEq : x (L.output i) = x (L.input i) := by
        cases hO : x (L.output i) <;> cases hI : x (L.input i) <;> simp [hO,hI] at hX ⊢
      exact hEq.trans (congrFun hInput i).symm
    rw [hCopy]

/-- Use nine clean interpreter scratch slots in the physical CPA packet
bank. The proof uses only the exact initialized packet state. -/
def publicResidualSavedLabelBank {n : ℕ} (first : RoundStep n) (prep : Layered n) (K C : ℕ) :
    Fin 9 ↪ Fin ((nativePublicRetainedBase first prep).dataSize K C) :=
  let m := regularTagWidth n
  let r := (first.outW.map (regularTagInputWire n)).length
  let T := nativePublicRetainedBase first prep
  let out := T.first.inW.length
  let p := T.packetSize K C
  let work : Fin 9 ↪ Fin p := ⟨fun j => ⟨inputs K C + out + out*5 + j.val, by
    change inputs K C + out + out*5 + j.val < inputs K C + NativeProgramInterpreter.width out out 5
    unfold NativeProgramInterpreter.width
    omega⟩,fun i j h => Fin.ext (by have hs := congrArg Fin.val h; dsimp only at hs; omega)⟩
  work.trans (packetWire (m+r) p)

private theorem cvqcPrivate13_publicResidualRecordKet_savedLabel_blank {n : ℕ} (first : RoundStep n) (prep : Layered n) (K C : ℕ)
    (ek ct : Str) (a : Qubits first.outW.length) (ψ : QState (regularTagWidth n))
    (x : Qubits ((nativePublicRetainedBase first prep).dataSize K C))
    (hx : publicResidualRecordKet first prep K C ek ct a ψ x ≠ 0) :
    x ∘ publicResidualSavedLabelBank first prep K C = (fun _ => false) := by
  let m := regularTagWidth n
  let r := (first.outW.map (regularTagInputWire n)).length
  let T := nativePublicRetainedBase first prep
  let out := T.first.inW.length
  let p := T.packetSize K C
  let raw : Qubits r := placedFirstReplyEquiv first.outW (regularTagInputWire n) a
  let tape := Steane.replaceBits (outputWire K C out) (initial K C out ek ct)
    (fun j => (padEnc (tup [ek,ct])).getD j.val false)
  let y : Qubits (m+r+p) := x
  have hTape : y ∘ packetWire (m+r) p = tape := by
    by_contra hn
    apply hx
    change withPacket (withPacket ψ raw) tape y = 0
    exact if_neg hn
  funext i
  let slot : Fin p := ⟨inputs K C + out + out*5 + i.val, by
    change inputs K C + out + out*5 + i.val < inputs K C + NativeProgramInterpreter.width out out 5
    unfold NativeProgramInterpreter.width
    omega⟩
  change (y ∘ packetWire (m+r) p) slot = false
  rw [hTape]
  have hData : slot ∉ Set.range (outputWire K C out) := by
    rintro ⟨j, hj⟩
    have h := congrArg Fin.val hj
    change inputs K C + j.val = inputs K C + out + out*5 + i.val at h
    omega
  have hInput : slot ∉ Set.range (inputWire K C out) := by
    rintro ⟨j, hj⟩
    have h := congrArg Fin.val hj
    change j.val = inputs K C + out + out*5 + i.val at h
    omega
  unfold tape initial
  rw [Steane.replaceBits_outside _ _ _ _ hData,Steane.replaceBits_outside _ _ _ _ hInput]

private def cvqcPrivate13_residualSavedLabelLayout {n : ℕ} (first : RoundStep n) (prep : Layered n) (K C : ℕ) :
    NativeWireGather.Layout ((nativePublicRetainedBase first prep).dataSize K C) 9 9 where
  input := (retainedLabelLayout n).report.trans ⟨protectedSourceChartWire first prep K C,by
    intro i j h
    exact (coreWire _ _).injective ((coreWire _ _).injective (show coreWire _ _ (coreWire _ _ i) =
      coreWire _ _ (coreWire _ _ j) from h))⟩
  output := publicResidualSavedLabelBank first prep K C
  disjoint := by
    intro i j h
    have hv := congrArg Fin.val h
    have hi := ((retainedLabelLayout n).report i).isLt
    change ((retainedLabelLayout n).report i).val = regularTagWidth n +
      (first.outW.map (regularTagInputWire n)).length +
      (inputs K C + (nativePublicRetainedBase first prep).first.inW.length +
       (nativePublicRetainedBase first prep).first.inW.length * 5 + j.val) at hv
    omega
  route := some

/-- Copy the reconstructed answer before any later circuit can recycle
its old wires. The saved copy is in the original public experiment's
clean work bank, with no expansion of its address space. -/
def publicResidualCopyLabel {n : ℕ} (first : RoundStep n) (prep : Layered n) (K C : ℕ) :
    Layered ((nativePublicRetainedBase first prep).dataSize K C) :=
  NativeWireGather.circuit (cvqcPrivate13_residualSavedLabelLayout first prep K C)

theorem publicResidualCopyLabel_size {n : ℕ} (first : RoundStep n) (prep : Layered n) (K C : ℕ) :
    numInstr (publicResidualCopyLabel first prep K C) ≤ 9 := NativeWireGather.circuit_numInstr_le _

/-- The copied label supports the same residual identity while allowing
the original work wires to be reset, reused, or returned to the core. -/
theorem publicResidualSuffixMatches_of_savedLabel {n : ℕ} (S : QFHEScheme) (κ L K C : ℕ)
    (first B : RoundStep n) (prep : Layered n) (anchor : Fin 9) (axes : SourceAxisRequest)
    (body : Layered ((nativePublicRetainedBase first prep).dataSize K C))
    (answer : Fin ((nativePublicRetainedBase first prep).dataSize K C))
    (hOff : ∀ l ∈ body, ∀ g ∈ l, ∀ j, historyMixingWire g = some j →
      ∀ i, publicResidualSavedLabelBank first prep K C i ≠ j)
    (w : PublicSourceResidualWord) (q : Question 9) :
    let complete := publicResidualCopyLabel first prep K C ++ body
    PublicResidualSuffixMatches S κ L K C first B prep anchor axes complete answer w q
      (publicResidualProtectedFinish first prep K C complete answer) := by
  intro complete r keys ct ψ state packed
  let L := cvqcPrivate13_residualSavedLabelLayout first prep K C
  let before (x : Qubits ((nativePublicRetainedBase first prep).dataSize K C)) := x ∘ L.input
  let saved (x : Qubits ((nativePublicRetainedBase first prep).dataSize K C)) := x ∘ L.output
  have hCopy (v : Qubits 9) : markedHistoryFiber saved v (runLayered (publicResidualCopyLabel first prep K C) packed) =
      runLayered (publicResidualCopyLabel first prep K C) (markedHistoryFiber before v packed) :=
    cvqcPrivate13_nativeGather_historyFiber_copy L (fun _ => rfl) packed
      (cvqcPrivate13_publicResidualRecordKet_savedLabel_blank first prep K C keys.2 ct r.2.2 state) v
  have hSaved (l : List (Instr ((nativePublicRetainedBase first prep).dataSize K C))) (hl : l ∈ body)
      (g : Instr ((nativePublicRetainedBase first prep).dataSize K C)) (hg : g ∈ l)
      (j : Fin ((nativePublicRetainedBase first prep).dataSize K C)) (hj : historyMixingWire g = some j)
      (x : Qubits ((nativePublicRetainedBase first prep).dataSize K C)) (b : Bool) :
      saved (Function.update x j b) = saved x := by
    funext i
    exact Function.update_of_ne (hOff l hl g hg j hj i) b x
  have hSum := nativeWordReadout_historyFiber_sum_copy (publicResidualCopyLabel first prep K C) body answer before saved packed hCopy hSaved
  rw [hSum]
  apply Finset.sum_congr rfl
  intro v _
  have hFiber : markedHistoryFiber before v packed = publicResidualRecordKet first prep K C keys.2 ct r.2.2
      (markedHistoryFiber (fun x => x ∘ (retainedLabelLayout n).report) v state) :=
    publicRecordKet_labelFiber first prep K C keys.2 ct r.2.2 v state
  rw [hFiber]
  exact (publicResidualProtectedFinish_branch first prep K C complete answer keys.2 ct r.2.2 v state).symm

theorem publicResidualCopyLabel_preserves_raw {n : ℕ} (first : RoundStep n) (prep : Layered n) (K C : ℕ)
    (l : List (Instr ((nativePublicRetainedBase first prep).dataSize K C))) (hl : l ∈ publicResidualCopyLabel first prep K C)
    (g : Instr ((nativePublicRetainedBase first prep).dataSize K C)) (hg : g ∈ l)
    (u : Fin ((nativePublicRetainedBase first prep).dataSize K C)) (hMix : historyMixingWire g = some u)
    (i : Fin (first.outW.map (regularTagInputWire n)).length) :
    coreWire (regularTagWidth n + (first.outW.map (regularTagInputWire n)).length)
      ((nativePublicRetainedBase first prep).packetSize K C)
      (packetWire (regularTagWidth n) (first.outW.map (regularTagInputWire n)).length i) ≠ u := by
  let L := cvqcPrivate13_residualSavedLabelLayout first prep K C
  change l ∈ NativeWireGather.circuit L at hl
  rw [NativeWireGather.circuit_eq_templates] at hl
  rcases List.mem_flatMap.mp hl with ⟨j,_,hj⟩
  simp only [show L.route j = some j from rfl, NativeWireGather.copyTemplate_embed,List.mem_singleton] at hj
  subst l
  have hG := List.mem_singleton.mp hg
  subst g
  have hU : L.output j = u := Option.some.inj hMix
  rw [← hU]
  intro hEq
  have hVal := congrArg Fin.val hEq
  change regularTagWidth n + i.val = regularTagWidth n + (first.outW.map (regularTagInputWire n)).length +
    (inputs K C + (nativePublicRetainedBase first prep).first.inW.length +
      (nativePublicRetainedBase first prep).first.inW.length * 5 + j.val) at hVal
  omega

/-- The actual protected-copy continuation realizes the literal signed
residual bound and can reuse the chart's old report wires after copying. -/
theorem nativePublicSourceResidual_savedLabel_filteredSum_abs_le {n : ℕ} (S : QFHEScheme) (κ L K C : ℕ)
    (first B : RoundStep n) (prep : Layered n) (anchor : Fin 9) (axes : SourceAxisRequest)
    (reference : Question 9) (hRef : reference.jointSize ≤ 3)
    (body : Layered ((nativePublicRetainedBase first prep).dataSize K C))
    (answer : Fin ((nativePublicRetainedBase first prep).dataSize K C)) (σ η : ℝ)
    (hCap : ∀ (g : Qubits (S.genCoins κ L)) (e : Qubits (S.encCoins κ (Question.frameWidth 9))) (q : Str),
      q.length = Question.frameWidth 9 →
      let keys := S.gen κ L (List.ofFn g)
      keys.2.length ≤ K ∧ (S.enc κ keys.1 q (List.ofFn e)).length ≤ C)
    (hSize : ∀ (word : PublicSourceResidualWord) (q p : Question 9), q.jointSize ≤ 3 → p.jointSize ≤ 3 →
      ((nativePublicResidualAdversary first B prep anchor axes K C (publicResidualCopyLabel first prep K C ++ body)
        answer word q p).size : ℝ) ≤ σ)
    (hSecure : ∀ P : Prover, P.Valid → (P.size : ℝ) ≤ σ → indcpaAdvantage S κ L P ≤ η)
    (hProtectedRaw : ∀ l ∈ body, ∀ g ∈ l, ∀ u, historyMixingWire g = some u →
      ∀ r : Fin (first.outW.map (regularTagInputWire n)).length,
        coreWire (regularTagWidth n + (first.outW.map (regularTagInputWire n)).length)
          ((nativePublicRetainedBase first prep).packetSize K C)
          (packetWire (regularTagWidth n) (first.outW.map (regularTagInputWire n)).length r) ≠ u)
    (hSaved : ∀ l ∈ body, ∀ g ∈ l, ∀ j, historyMixingWire g = some j →
      ∀ i, publicResidualSavedLabelBank first prep K C i ≠ j) :
    let ψ := runLayered prep (zeroState n)
    let complete := publicResidualCopyLabel first prep K C ++ body
    let finish := publicResidualProtectedFinish first prep K C complete answer
    |∑ packet ∈ nativePublicSourcePacketSupport S κ L first reference, ∑ v : Qubits 9, finish (packet.1,packet.2,v)
      (nativeSourceFilteredResidualMap S κ L first B anchor axes reference (nativeSourcePublicSelection S κ L first packet)
        (Matrix.vecMulVec ψ (star ψ)) v)| ≤ 20 * η := by
  intro ψ complete finish
  rw [← nativePublicSourceResidual_eq_filteredSum S κ L K C first B prep anchor axes complete answer reference finish
    (fun word q _ => publicResidualSuffixMatches_of_savedLabel S κ L K C first B prep anchor axes body answer hSaved word q)]
  apply nativePublicSourceResidual_abs_le S κ L K C first B prep anchor axes reference hRef complete answer σ η hCap hSize hSecure
  intro l hl g hg u hu i
  rcases List.mem_append.mp hl with hl | hl
  · exact publicResidualCopyLabel_preserves_raw first prep K C l hl g hg u hu i
  · exact hProtectedRaw l hl g hg u hu i

end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativePublicResidualPlacedSuffix


set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8200

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativePacket
open scoped Classical Matrix

/-- Embedding the physical continuation uses only its declared wires.
In particular it cannot mix the saved original raw records. -/
theorem embeddedSuffix_mixing_mem {m d : ℕ} (e : Fin d ↪ Fin m) (G : Layered d)
    (l : List (Instr m)) (hl : l ∈ Steane.embedCircuit e G) (g : Instr m) (hg : g ∈ l)
    (j : Fin m) (hj : historyMixingWire g = some j) : j ∈ Set.range e := by
  unfold Steane.embedCircuit at hl
  obtain ⟨old,_,rfl⟩ := List.mem_map.mp hl
  obtain ⟨gate,_,rfl⟩ := List.mem_map.mp hg
  cases gate with
  | h i => exact ⟨i,Option.some.inj hj⟩
  | x i => exact ⟨i,Option.some.inj hj⟩
  | cnot i k hk => exact ⟨k,Option.some.inj hj⟩
  | s i => cases hj
  | t i => cases hj

/-- The same protected continuation works for all twenty signed queries
of a selected residual. Wires carrying the copied raw reply and saved
label stay outside the physical continuation's layout. -/
theorem nativePublicSourceResidual_placedSuffix_abs_le {n : ℕ} (S : QFHEScheme) (κ L K C : ℕ)
    (first B : RoundStep n) (prep : Layered n) (anchor : Fin 9) (axes : SourceAxisRequest)
    (reference : Question 9) (hRef : reference.jointSize ≤ 3)
    {d : ℕ} (e : Fin d ↪ Fin ((nativePublicRetainedBase first prep).dataSize K C))
    (G : Layered d) (readout : Fin d) (σ η : ℝ)
    (hCap : ∀ (g : Qubits (S.genCoins κ L)) (k : Qubits (S.encCoins κ (Question.frameWidth 9))) (q : Str),
      q.length = Question.frameWidth 9 →
      let keys := S.gen κ L (List.ofFn g)
      keys.2.length ≤ K ∧ (S.enc κ keys.1 q (List.ofFn k)).length ≤ C)
    (hBudget : (nativePublicResidualAdversaryBudget first B prep anchor K C (9+numInstr G) : ℝ) ≤ σ)
    (hSecure : ∀ P : Prover, P.Valid → (P.size : ℝ) ≤ σ → indcpaAdvantage S κ L P ≤ η)
    (hRaw : ∀ r : Fin (first.outW.map (regularTagInputWire n)).length,
      coreWire (regularTagWidth n + (first.outW.map (regularTagInputWire n)).length)
        ((nativePublicRetainedBase first prep).packetSize K C)
        (packetWire (regularTagWidth n) (first.outW.map (regularTagInputWire n)).length r) ∉ Set.range e)
    (hSaved : ∀ i, publicResidualSavedLabelBank first prep K C i ∉ Set.range e)
    (test : NativeSourcePublicRecord → Matrix (RetainedBasis n) (RetainedBasis n) ℂ →ₗ[ℝ] ℝ) :
    let ψ := runLayered prep (zeroState n)
    let body := publicResidualCopyLabel first prep K C ++ Steane.embedCircuit e G
    let finish := publicResidualProtectedFinish first prep K C body (e readout)
    let ρ (packet : Str × Str) (v : Qubits 9) := nativeSourceFilteredResidualMap S κ L first B anchor axes reference
      (nativeSourcePublicSelection S κ L first packet) (Matrix.vecMulVec ψ (star ψ)) v
    (∀ packet ∈ nativePublicSourcePacketSupport S κ L first reference, ∀ v : Qubits 9,
      finish (packet.1,packet.2,v) (ρ packet v) = test (packet.1,packet.2,v) (ρ packet v)) →
    |∑ packet ∈ nativePublicSourcePacketSupport S κ L first reference, ∑ v : Qubits 9,
      test (packet.1,packet.2,v) (ρ packet v)| ≤ 20*η := by
  intro ψ body finish ρ hMatch
  have hGates : numInstr body ≤ 9+numInstr G := by
    have hAppend {m : ℕ} (a b : Layered m) : numInstr (a++b) = numInstr a+numInstr b := by simp [numInstr]
    simp only [body,hAppend,NativeRoutedLookup.embedCircuit_numInstr]
    exact Nat.add_le_add_right (publicResidualCopyLabel_size first prep K C) _
  have hSize (w : PublicSourceResidualWord) (q p : Question 9) (hq : q.jointSize ≤ 3) (hp : p.jointSize ≤ 3) :
      ((nativePublicResidualAdversary first B prep anchor axes K C body (e readout) w q p).size : ℝ) ≤ σ := by
    have h := nativePublicResidualAdversary_size_le first B prep anchor axes K C body (e readout) w q p hq hp
    have he : nativePublicResidualAdversaryBudget first B prep anchor K C (numInstr body) ≤
      nativePublicResidualAdversaryBudget first B prep anchor K C (9+numInstr G) := by
      unfold nativePublicResidualAdversaryBudget
      exact Nat.add_le_add_left hGates _
    exact (by exact_mod_cast h.trans he : _ ≤ _).trans hBudget
  have hOffRaw (l : List (Instr ((nativePublicRetainedBase first prep).dataSize K C)))
      (hl : l ∈ Steane.embedCircuit e G) (g : Instr ((nativePublicRetainedBase first prep).dataSize K C))
      (hg : g ∈ l) (j : Fin ((nativePublicRetainedBase first prep).dataSize K C)) (hj : historyMixingWire g = some j)
      (r : Fin (first.outW.map (regularTagInputWire n)).length) :
      coreWire (regularTagWidth n + (first.outW.map (regularTagInputWire n)).length)
        ((nativePublicRetainedBase first prep).packetSize K C)
        (packetWire (regularTagWidth n) (first.outW.map (regularTagInputWire n)).length r) ≠ j := by
    intro he
    exact hRaw r (he ▸ embeddedSuffix_mixing_mem e G l hl g hg j hj)
  have hOffSaved (l : List (Instr ((nativePublicRetainedBase first prep).dataSize K C)))
      (hl : l ∈ Steane.embedCircuit e G) (g : Instr ((nativePublicRetainedBase first prep).dataSize K C))
      (hg : g ∈ l) (j : Fin ((nativePublicRetainedBase first prep).dataSize K C)) (hj : historyMixingWire g = some j)
      (i : Fin 9) : publicResidualSavedLabelBank first prep K C i ≠ j := by
    intro he
    exact hSaved i (he ▸ embeddedSuffix_mixing_mem e G l hl g hg j hj)
  have hBound := nativePublicSourceResidual_savedLabel_filteredSum_abs_le S κ L K C first B prep anchor axes reference hRef
    (Steane.embedCircuit e G) (e readout) σ η hCap hSize hSecure hOffRaw hOffSaved
  have hEq : (∑ packet ∈ nativePublicSourcePacketSupport S κ L first reference, ∑ v : Qubits 9,
      finish (packet.1,packet.2,v) (ρ packet v)) =
    ∑ packet ∈ nativePublicSourcePacketSupport S κ L first reference, ∑ v : Qubits 9,
      test (packet.1,packet.2,v) (ρ packet v) := by
    apply Finset.sum_congr rfl
    intro packet hp
    exact Finset.sum_congr rfl (fun v _ => hMatch packet hp v)
  change |(∑ packet ∈ nativePublicSourcePacketSupport S κ L first reference, ∑ v : Qubits 9,
      finish (packet.1,packet.2,v) (ρ packet v))| ≤ 20*η at hBound
  exact hEq ▸ hBound

end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativePublicResidualSubexponentialBudget


set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 8000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativePacket

private theorem cvqcPrivate15_regularTagWidth_exact (n : ℕ) : regularTagWidth n = n+117 := by
  have h (p k : ℕ) : NativeFiniteChoice.width p k = p+2*k := by
    induction k with
    | zero => rfl
    | succ k ih => simp only [NativeFiniteChoice.width,ih]; omega
  change NativeFiniteChoice.width (n+1) 58 = n+117
  rw [h]

/-- Uniform polynomial cost for a selected original ciphertext challenge,
including the full protected native continuation and measured branches.
No factor proportional to the number of possible reply histories occurs. -/
theorem nativePublicResidualBudget_polynomial : ∃ p : Polynomial ℕ,
    ∀ {n : ℕ} (first B : RoundStep n) (prep : Layered n) (anchor : Fin 9) (K C gates M : ℕ),
      nativeTwirlLocalSize first B prep gates ≤ M → K ≤ M → C ≤ M →
      nativePublicResidualAdversaryBudget first B prep anchor K C gates ≤ p.eval M := by
  let X : Polynomial ℕ := Polynomial.X
  let W := (12*X+127)
  let selector : ℕ := 152^58
  let D := 58+Polynomial.C selector*(6*X+3)+3
  let response := (X+1)*(X+1)*(X*1902058)+X*(3+35*(126*(X+1)+92))+X
  let p := 2*W+2*(X+X)+Polynomial.C (3*(1+2*Question.frameWidth 9))+X+response+X+D+X+48936+X
  refine ⟨p,?_⟩
  intro n first B prep anchor K C gates M hLocal hK hC
  unfold nativeTwirlLocalSize at hLocal
  have hn : n ≤ M := by omega
  have hIn : first.inW.length ≤ M := by omega
  have hOut : first.outW.length ≤ M := by omega
  have hFirst : numInstr first.circ ≤ M := by omega
  have hPrep : numInstr prep ≤ M := by omega
  have hB : parityFactorBudget B ≤ M := by omega
  have hGates : gates ≤ M := by omega
  let T := nativePublicRetainedBase first prep
  have hInput : T.first.inW.length = first.inW.length := by
    change ((first.inW.map (regularTagInputWire n)).map _).length = _
    simp only [List.length_map]
  have hWidth : T.dataSize K C ≤ 12*M+127 := by
    change regularTagWidth n+(first.outW.map (regularTagInputWire n)).length+NativePacket.width K C T.first.inW.length ≤ _
    rw [List.length_map,hInput,cvqcPrivate15_regularTagWidth_exact]
    simp only [NativePacket.width,NativePacket.inputs,NativeProgramInterpreter.width]
    omega
  have hCompiled : numInstr T.prepare = numInstr prep :=
    (NativeRoutedLookup.embedCircuit_numInstr _ _).trans (NativeRoutedLookup.embedCircuit_numInstr _ _)
  have hCirc : numInstr T.first.circ = numInstr first.circ :=
    (NativeRoutedLookup.embedCircuit_numInstr _ _).trans (NativeRoutedLookup.embedCircuit_numInstr _ _)
  have hLoader : responseLoadCost T.first.inW ≤ M*(3+35*(126*(M+1)+92)) := by
    refine (responseLoadCost_le T.first.inW).trans ?_
    rw [hInput]
    gcongr
  have hResp : numInstr (responseAny T.first K C) ≤ (M+1)*(M+1)*(M*1902058)+M*(3+35*(126*(M+1)+92))+M := by
    have h := responseAny_numInstr_le T.first K C
    dsimp only at h
    have hTin := hInput.le.trans hIn
    have hTc := hCirc.le.trans hFirst
    apply h.trans
    gcongr
  have hFlag : numInstr (flaggedPauliDilation B anchor) ≤ 58+selector*(6*M+3)+3 := by
    have hc := flaggedPauliDilation_size B anchor
    change _ ≤ 58+selector*(6*parityFactorBudget B+3)+3 at hc
    have hm := Nat.mul_le_mul_left selector (show 6*parityFactorBudget B+3 ≤ 6*M+3 by omega)
    exact hc.trans (Nat.add_le_add_right (Nat.add_le_add_left hm 58) 3)
  unfold nativePublicResidualAdversaryBudget
  change 2*T.dataSize K C+2*(K+C)+3*(1+2*Question.frameWidth 9)+numInstr T.prepare+
    numInstr (responseAny T.first K C)+first.outW.length+numInstr (flaggedPauliDilation B anchor)+parityFactorBudget B+48936+gates ≤ _
  simp only [p,X,W,D,response,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_C,Polynomial.eval_one,Polynomial.eval_ofNat]
  rw [hCompiled]
  gcongr

/-- Security of the selected physical ciphertext tests, with the given
coefficient of the stopped source expansion at scale `μ` and grid `K`. -/
def NativePublicResidualSecurityWith (S : QFHEScheme) (b : ℕ) (η : ℕ → ℝ) (key cipher : Polynomial ℕ)
    (coefficient : ℕ → ℕ → ℝ) : Prop :=
      (∀ κ L (g : Qubits (S.genCoins κ L)) (e : Qubits (S.encCoins κ (Question.frameWidth 9))) (q : Str),
        q.length = Question.frameWidth 9 →
        let keys := S.gen κ L (List.ofFn g)
        keys.2.length ≤ key.eval (κ+L) ∧ (S.enc κ keys.1 q (List.ofFn e)).length ≤ cipher.eval (κ+L)) ∧
      ∀ (gridScale timeScale : ℝ), 0 ≤ timeScale → ∃ μ₀ : ℕ, ∀ μ ≥ μ₀,
        (∀ K : ℕ, 1 ≤ K → (K : ℝ) ≤ Real.exp (gridScale*μ) →
          coefficient μ K * η μ ≤ Real.exp (-(μ : ℝ))) ∧
        ∀ {n d : ℕ} (first B : RoundStep n) (prep : Layered n) (anchor : Fin 9) (axes : SourceAxisRequest)
          (L M : ℕ) (G : Layered d)
          (embed : Fin d ↪ Fin ((nativePublicRetainedBase first prep).dataSize (key.eval (μ^b+L)) (cipher.eval (μ^b+L))))
          (out : Fin d) (w : PublicSourceResidualWord) (q r : Question 9),
          μ^b+L ≤ M → (M : ℝ) ≤ Real.exp (timeScale*(μ : ℝ)^2) →
          nativeTwirlLocalSize first B prep (9+numInstr G) ≤ M → q.jointSize ≤ 3 → r.jointSize ≤ 3 →
          let complete := publicResidualCopyLabel first prep (key.eval (μ^b+L)) (cipher.eval (μ^b+L)) ++ Steane.embedCircuit embed G
          indcpaAdvantage S (μ^b) L (nativePublicResidualAdversary first B prep anchor axes
            (key.eval (μ^b+L)) (cipher.eval (μ^b+L)) complete (embed out) w q r) ≤ η μ

abbrev NativePublicResidualSecurity (S : QFHEScheme) (b : ℕ) (η : ℕ → ℝ) (key cipher : Polynomial ℕ) : Prop :=
  NativePublicResidualSecurityWith S b η key cipher (fun μ K => sourceCpaSwitchCoefficient K (8*μ))

/-- Allow polynomial packet lengths and the physical runtime overhead of
each selected ciphertext test. -/
theorem nativePublicResidualSecurity_of_switch {S : QFHEScheme} (hS : S.Efficient)
    {b : ℕ} {η : ℕ → ℝ} {coefficient : ℕ → ℕ → ℝ}
    (hSecurity : ∀ (B budget : ℝ), ∃ μ₀ : ℕ, ∀ μ ≥ μ₀,
      (∀ L A, Prover.Valid A → (Prover.size A : ℝ) ≤ Real.exp (budget * (μ : ℝ)^2) →
        indcpaAdvantage S (μ^b) L A ≤ η μ) ∧
      ∀ K : ℕ, 1 ≤ K → (K : ℝ) ≤ Real.exp (B*μ) → coefficient μ K * η μ ≤ Real.exp (-(μ : ℝ))) :
    ∃ key cipher : Polynomial ℕ, NativePublicResidualSecurityWith S b η key cipher coefficient := by
  obtain ⟨key,cipher,hCap⟩ := sourcePacketLengths_polynomial hS
  obtain ⟨p,hP⟩ := nativePublicResidualBudget_polynomial
  let total := p.comp (Polynomial.X+key+cipher)
  refine ⟨key,cipher,hCap,?_⟩
  intro gridScale timeScale hTime
  let scale : ℝ := ((total.eval 1 : ℕ) : ℝ)+(total.natDegree : ℝ)*(timeScale+1)
  obtain ⟨threshold,hSecure⟩ := hSecurity gridScale scale
  refine ⟨max 1 threshold,?_⟩
  intro μ hμ
  obtain ⟨hHide,hLoss⟩ := hSecure μ ((le_max_right _ _).trans hμ)
  refine ⟨hLoss,?_⟩
  intro n d first B prep anchor axes L M G embed out w q r hInput hExp hLocal hq hr complete
  let K := key.eval (μ^b+L)
  let C := cipher.eval (μ^b+L)
  let adv := nativePublicResidualAdversary first B prep anchor axes K C complete (embed out) w q r
  have hSize : numInstr complete ≤ 9+numInstr G := by
    have hPlus {j : ℕ} (u v : Layered j) : numInstr (u++v) = numInstr u+numInstr v := by simp [numInstr]
    simp only [complete,hPlus,NativeRoutedLookup.embedCircuit_numInstr]
    exact Nat.add_le_add_right (publicResidualCopyLabel_size first prep K C) _
  let bound := (Polynomial.X+key+cipher).eval M
  have hBoundEq : bound = M+key.eval M+cipher.eval M := by
    simp only [bound,Polynomial.eval_add,Polynomial.eval_X]
  have hKeyEval : K ≤ key.eval M := evalNat_monotone key hInput
  have hCipherEval : C ≤ cipher.eval M := evalNat_monotone cipher hInput
  have hKey : K ≤ bound := by omega
  have hCipher : C ≤ bound := by omega
  have hPhysical : nativeTwirlLocalSize first B prep (numInstr complete) ≤ bound := by
    unfold nativeTwirlLocalSize at hLocal ⊢
    omega
  have hA := (nativePublicResidualAdversary_size_le first B prep anchor axes K C complete (embed out) w q r hq hr).trans
    (hP first B prep anchor K C (numInstr complete) bound hPhysical hKey hCipher)
  have hTotal : total.eval M = p.eval bound := by simp only [total,bound,Polynomial.eval_comp]
  have hTop := natPolynomial_eval_le_exp total ((le_max_left _ _).trans hμ) hTime hExp
  rw [hTotal] at hTop
  have hs : (adv.size : ℝ) ≤ Real.exp (scale*(μ : ℝ)^2) :=
    (show (adv.size : ℝ) ≤ p.eval bound by exact_mod_cast hA).trans hTop
  exact hHide L adv ((nativePublicRetainedBase first prep).publicCpaProver_valid K C _ _ _) hs

/-- A fixed QFHE security exponent and error bound control the selected
tests after the polynomial packet and runtime overhead. -/
theorem nativePublicResidualSecurity_of_power {S : QFHEScheme} (hS : S.Efficient)
    {b : ℕ} {η : ℕ → ℝ} (hη : ∀ μ, 0 < η μ)
    (hSecurity : ∀ (budget loss : ℝ), ∃ μ₀ : ℕ, ∀ μ : ℕ, μ₀ ≤ μ →
      (∀ L A, Prover.Valid A → (Prover.size A : ℝ) ≤ Real.exp (budget * (μ : ℝ)^2) →
        indcpaAdvantage S (μ^b) L A ≤ η μ) ∧
      Real.exp (loss * (μ : ℝ)^2) * η μ ≤ Real.exp (-(μ : ℝ))) :
    ∃ key cipher : Polynomial ℕ, NativePublicResidualSecurity S b η key cipher :=
  nativePublicResidualSecurity_of_switch hS (sourceCpaSwitch_of_power hη hSecurity)

/-- The selected physical ciphertext tests and the complete stopped
expansion admit a uniform subexponential security instantiation. -/
theorem nativePublicResidualSecurity_of_subexp {S : QFHEScheme} (hS : IsSubexpQFHE S) :
    ∃ (b : ℕ) (η : ℕ → ℝ) (key cipher : Polynomial ℕ),
      0 < b ∧ (∀ μ, 0 < η μ) ∧ NativePublicResidualSecurity S b η key cipher := by
  obtain ⟨b,η,hb,hη,hA⟩ := hS.powerSecurityWithLoss
  obtain ⟨key,cipher,h⟩ := nativePublicResidualSecurity_of_power hS.1 hη (by
    intro budget loss
    obtain ⟨threshold,hThreshold⟩ := hA budget loss
    exact ⟨threshold,fun μ hμ => ⟨(hThreshold μ hμ).1,(hThreshold μ hμ).2.2⟩⟩)
  exact ⟨b,η,key,cipher,hb,hη,h⟩

end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeWeightedSourceTapePaths


set_option autoImplicit false
set_option maxRecDepth 5500
set_option maxHeartbeats 850000

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity HNTest
open scoped Matrix BigOperators Classical

/-- Reindex the actual fixed-tape source paths into the unchanged suffix
tape, source setup, independent cipher choices, and the two original
responses per attempt. The original cipher weight is exactly absorbed
into the state’s chronological first-response amplitudes. -/
theorem nativeWeightedSourceTapePaths (S : QFHEScheme) (κ L bits N W : ℕ) (P : Prover)
    (message : Qubits (N*rspAttemptCoinWidth S κ L bits + W) → ℕ → Str)
    (effect : Qubits (N*rspAttemptCoinWidth S κ L bits + W) → Transcript → Matrix (Qubits P.n) (Qubits P.n) ℂ)
    (ψ : QState P.n) :
    let width := N*rspAttemptCoinWidth S κ L bits
    let setupWidth := bits+(bits+120)+tagSampleBits bits+2
    let cipher := rspCoinTapeSections S κ L bits N
    let all := qubitsAppendEquiv width W
    let seed (setup : Fin N → RSPAttemptSetupCoins bits) (crypto : Fin N → RSPAttemptCipherCoins S κ L)
        (extra : Qubits W) := all.symm (cipher.symm (setup,crypto),extra)
    rspFairAverage (fun tape : Qubits (width+W) =>
      ∑ a : Path P 0 (2*N),
        let u := pathState P (message tape) 0 (2*N) a ψ
        ((effect tape (pathTranscript P (message tape) 0 (2*N) a))*Matrix.vecMulVec u (star u)).trace.re) =
      (((2 : ℝ)^W)⁻¹ * ((2 : ℝ)^(N*setupWidth))⁻¹) *
        ∑ extra : Qubits W, ∑ setup : Fin N → RSPAttemptSetupCoins bits,
          ∑ crypto : Fin N → RSPAttemptCipherCoins S κ L, ∑ a : AttemptPath P 0 N,
            let tape := seed setup crypto extra
            let u := weightedAttemptPathState P (message tape) (fun i => sourceCipherAmplitude S κ L (2*i)) 0 N a ψ
            ((effect tape (attemptPathTranscript P (message tape) 0 N a))*Matrix.vecMulVec u (star u)).trace.re := by
  intro width setupWidth cipher all seed
  let G (tape : Qubits (width+W)) :=
    ∑ a : Path P 0 (2*N), let u := pathState P (message tape) 0 (2*N) a ψ
      ((effect tape (pathTranscript P (message tape) 0 (2*N) a))*Matrix.vecMulVec u (star u)).trace.re
  let F (extra : Qubits W) (setup : Fin N → RSPAttemptSetupCoins bits)
      (crypto : Fin N → RSPAttemptCipherCoins S κ L) := G (seed setup crypto extra)
  let w : ℝ := (((2 : ℝ)^S.genCoins κ L)⁻¹ * ((2 : ℝ)^S.encCoins κ (Question.frameWidth 9))⁻¹)^N
  have hSeparate : rspFairAverage G =
      ((2 : ℝ)^W)⁻¹ * ∑ extra : Qubits W, rspFairAverage (fun source : Qubits width => G (all.symm (source,extra))) := by
    rw [rspFairAverage]
    have hs : (∑ tape, G tape) = ∑ source : Qubits width, ∑ extra : Qubits W, G (all.symm (source,extra)) := by
      simpa only [all.symm_apply_apply] using
        (all.sum_comp (fun p => G (all.symm p))).trans (Fintype.sum_prod_type _)
    rw [hs,Finset.sum_comm,pow_add,mul_inv_rev,mul_assoc,Finset.mul_sum]
    rfl
  have hCipher (extra : Qubits W) : rspFairAverage (fun source : Qubits width => G (all.symm (source,extra))) =
      ((2 : ℝ)^(N*setupWidth))⁻¹ * ∑ setup : Fin N → RSPAttemptSetupCoins bits,
        ∑ crypto : Fin N → RSPAttemptCipherCoins S κ L, w * F extra setup crypto := by
    have h : (fun source : Qubits width => G (all.symm (source,extra))) =
        fun source => F extra (cipher source).1 (cipher source).2 := by
      funext source
      change G (all.symm (source,extra)) = G (all.symm (cipher.symm (cipher source),extra))
      rw [cipher.symm_apply_apply]
    rw [h]
    exact sourceCipherWeightedTapeExpectation S κ L bits N (F extra)
  change rspFairAverage G = _
  rw [hSeparate]
  simp_rw [hCipher]
  rw [← Finset.mul_sum,← mul_assoc]
  congr 1
  apply Finset.sum_congr rfl
  intro extra _
  apply Finset.sum_congr rfl
  intro setup _
  apply Finset.sum_congr rfl
  intro crypto _
  let tape := seed setup crypto extra
  unfold F G
  rw [Finset.mul_sum]
  let T (a : AttemptPath P 0 N) :=
    let u := weightedAttemptPathState P (message tape) (fun i => sourceCipherAmplitude S κ L (2*i)) 0 N a ψ
    ((effect tape (attemptPathTranscript P (message tape) 0 N a))*Matrix.vecMulVec u (star u)).trace.re
  change _ = ∑ a, T a
  rw [← (pathAttemptEquiv P 0 N).sum_comp T]
  apply Finset.sum_congr rfl
  intro a _
  have hState := weightedAttemptPathState_cipher P S κ L (message tape) 0 N a ψ
  have hTrace := attemptPathTranscript_eq P (message tape) 0 N a
  dsimp only [T]
  rw [hState,hTrace,sourceCipherWeightedPath_density S κ L 0 N P (message tape),Matrix.mul_smul,Matrix.trace_smul]
  simp only [Complex.real_smul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,w,tape,Nat.mul_zero]

end QSampVerif.NativeFixedTranscript

end


