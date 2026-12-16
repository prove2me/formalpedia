-- Prove2me | Definitions.hex_3b.hex_56.Def_CVQC_QuantumCircuits_2b9cc2fa15
-- name    : CVQC_QuantumCircuits_2b9cc2fa15
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-16T19:27:43.75905+00:00
-- url     : https://prove2.me/theorems/3b56d2aa-1fd3-5191-b910-2c282daad522
-- title:
--   First-success tape programs and dependent distillation schedules
-- statement:
--   - **First Success.** Each independent trial has an acceptance bit and payload. The initial output is the fallback, and the two sets of marker wires start at zero.
--   - **First Success Effects.** An embedded operator sums only over the local payload, holding every wire outside the embedding fixed.
--   - **Tape Template.** An arbitrary mixed template of constants and private tape coordinates.
--   - **Tape Program.** A read-only private tape and a clean workspace for a reversible bounded classical machine. Other quantum or classical registers may be interleaved.
--
--   The corresponding formal source files are [Lem_QSampVerif_NativeFirstSuccess](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeFirstSuccess.lean), [Lem_QSampVerif_NativeFirstSuccessEffects](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeFirstSuccessEffects.lean), [Lem_QSampVerif_NativeTapeTemplate](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeTapeTemplate.lean), [Lem_QSampVerif_NativeTapeProgram](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeTapeProgram.lean), [Lem_QSampVerif_NativeIndependentPrefixes](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeIndependentPrefixes.lean), [Lem_QSampVerif_NativeTapeProgramList](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeTapeProgramList.lean), [Lem_QSampVerif_CutAndChooseColors](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CutAndChooseColors.lean), [Lem_QSampVerif_TerminalDecoupling](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_TerminalDecoupling.lean), [Lem_QSampVerif_NativeTapeProgramFiber](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeTapeProgramFiber.lean), [Lem_QSampVerif_LowWeightHistory](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_LowWeightHistory.lean), [Lem_QSampVerif_DistillationDependentOuterSchedule](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_DistillationDependentOuterSchedule.lean), [Lem_QSampVerif_MinoritySourceOrientation](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_MinoritySourceOrientation.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeFirstSuccess.lean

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

import Definitions.hex_62.hex_17.Def_CVQC_QuantumCircuits_6d59aec5c0
import Definitions.hex_01.hex_fc.Def_CVQC_QuantumCircuits_803603fc35
import Definitions.hex_63.hex_59.Def_CVQC_QuantumCircuits_0e8aa9c30b
import Definitions.hex_dc.hex_78.Def_QAlgorithms_Defs_Circuit
import Definitions.hex_11.hex_da.Def_CVQC_Compiler_9a003403a2
import Definitions.hex_9e.hex_3e.Def_CVQC_Authentication_38f8c303ce
import Definitions.hex_8e.hex_06.Def_CVQC_QuantumCircuits_f14e465ba9
import Definitions.hex_0d.hex_28.Def_CVQC_QuantumCircuits_9e0cbfc7d6
import Definitions.hex_c7.hex_2a.Def_CVQC_Authentication_61dbfc4990
import Definitions.hex_5f.hex_f7.Def_CVQC_ExistingTheory_d25d2fb5c8


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeFirstSuccess


set_option autoImplicit false

namespace QSampVerif.NativeFirstSuccess

open QAlgorithms QAlgorithms.Complexity NativeControlledGates

/-- Each independent trial has an acceptance bit and payload. The initial output
is the fallback, and the two sets of marker wires start at zero. -/
inductive Wire (trials width : ℕ) where
  | accept (i : Fin trials)
  | seen (i : Fin (trials + 1))
  | selected (i : Fin trials)
  | candidate (i : Fin trials) (j : Fin width)
  | output (j : Fin width)
  deriving DecidableEq

abbrev Layout (n trials width : ℕ) := Wire trials width ↪ Fin n

private theorem cvqcPrivate1_separate {n r k : ℕ} (L : Layout n r k) {a b : Wire r k} (h : a ≠ b) :
    L a ≠ L b := fun e => h (L.injective e)

private theorem cvqcPrivate1_append_run {n : ℕ} (u v : List (Instr n)) (ψ : QState n) :
    runLayer (u ++ v) ψ = runLayer v (runLayer u ψ) := List.foldl_append ..

private theorem cvqcPrivate1_cnot_run {n : ℕ} (a t : Fin n) (h : a ≠ t) (ψ : QState n) (x : Qubits n) :
    runLayer [.cnot a t h] ψ x = ψ (Function.update x t (xor (x t) (x a))) := rfl

private theorem cvqcPrivate1_x_run {n : ℕ} (a : Fin n) (ψ : QState n) (x : Qubits n) :
    runLayer [.x a] ψ x = ψ (Function.update x a (!x a)) :=
  x_apply_update a ψ x

private def cvqcPrivate1_xorOr {n : ℕ} (a b t : Fin n) (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t) :
    List (Instr n) :=
  [.cnot a t hat] ++ [.cnot b t hbt] ++ toffoli a b t hab hat hbt

private theorem cvqcPrivate1_xorOr_run {n : ℕ} (a b t : Fin n) (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t)
    (ψ : QState n) (x : Qubits n) :
    runLayer (cvqcPrivate1_xorOr a b t hab hat hbt) ψ x = ψ (Function.update x t (xor (x t) (x a || x b))) := by
  simp only [cvqcPrivate1_xorOr, cvqcPrivate1_append_run, cvqcPrivate1_cnot_run, run_toffoli, Function.update_of_ne hat,
    Function.update_of_ne hbt, Function.update_self, Function.update_idem]
  congr 1
  cases x a <;> cases x b <;> cases x t <;> rfl

private def cvqcPrivate1_xorFresh {n : ℕ} (a b t : Fin n) (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t) :
    List (Instr n) :=
  [.x a] ++ toffoli a b t hab hat hbt ++ [.x a]

private theorem cvqcPrivate1_xorFresh_run {n : ℕ} (a b t : Fin n) (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t)
    (ψ : QState n) (x : Qubits n) :
    runLayer (cvqcPrivate1_xorFresh a b t hab hat hbt) ψ x =
      ψ (Function.update x t (xor (x t) ((!x a) && x b))) := by
  simp only [cvqcPrivate1_xorFresh, cvqcPrivate1_append_run, cvqcPrivate1_x_run, run_toffoli, Function.update_of_ne hab.symm,
    Function.update_of_ne hat, Function.update_of_ne hat.symm, Function.update_self, Bool.not_not]
  apply congrArg ψ
  funext j
  by_cases ha : j = a
  · subst j
    simp [Function.update_of_ne hat]
  · by_cases ht : j = t
    · subst j
      simp [Function.update_of_ne hat.symm]
    · simp [Function.update_of_ne ha, Function.update_of_ne ht]

private def cvqcPrivate1_toggle {n : ℕ} (t : Fin n) (enable : Qubits n → Bool) (x : Qubits n) : Qubits n :=
  Function.update x t (xor (x t) (enable x))

private theorem cvqcPrivate1_toggle_involutive {n : ℕ} (t : Fin n) (enable : Qubits n → Bool)
    (hEnable : ∀ x b, enable (Function.update x t b) = enable x) :
    Function.Involutive (cvqcPrivate1_toggle t enable) := by
  intro x
  unfold cvqcPrivate1_toggle
  rw [Function.update_self, hEnable, Function.update_idem, Bool.xor_assoc, Bool.xor_self,
    Bool.xor_false, Function.update_eq_self]

private theorem cvqcPrivate1_basis_run_of_involutive {n : ℕ} (word : List (Instr n)) (act : Qubits n → Qubits n)
    (hInv : Function.Involutive act)
    (hRun : ∀ ψ x, runLayer word ψ x = ψ (act x)) (x : Qubits n) :
    runLayer word (basisAmplitudes x) = basisAmplitudes (act x) := by
  funext y
  have he : act y = x ↔ y = act x := ⟨fun h => (hInv y).symm.trans (congrArg act h),
    fun h => (congrArg act h).trans (hInv x)⟩
  simp only [hRun, basisAmplitudes, he]

/-- Whether any earlier independent attempt was accepted. -/
def seenBefore (accepted : ℕ → Bool) : ℕ → Bool
  | 0 => false
  | i + 1 => seenBefore accepted i || accepted i

/-- The acceptance word has at most one first successful trial. -/
def firstAt (accepted : ℕ → Bool) (i : ℕ) : Bool := !seenBefore accepted i && accepted i

theorem seenBefore_eq_true (accepted : ℕ → Bool) (i : ℕ) :
    seenBefore accepted i = true ↔ ∃ j < i, accepted j = true := by
  induction i with
  | zero => simp [seenBefore]
  | succ i ih =>
    simp only [seenBefore, Bool.or_eq_true, ih]
    constructor
    · rintro (⟨j, hj, he⟩ | hi)
      · exact ⟨j, by omega, he⟩
      · exact ⟨i, by omega, hi⟩
    · rintro ⟨j, hj, he⟩
      by_cases h : j = i
      · exact .inr (h ▸ he)
      · exact .inl ⟨j, by omega, he⟩

theorem firstAt_eq_true (accepted : ℕ → Bool) (i : ℕ) :
    firstAt accepted i = true ↔ accepted i = true ∧ ∀ j < i, accepted j = false := by
  simp only [firstAt, Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff]
  constructor
  · rintro ⟨hn, hi⟩
    exact ⟨hi, fun j hj hb => hn ((seenBefore_eq_true accepted i).mpr ⟨j, hj, hb⟩)⟩
  · rintro ⟨hi, hn⟩
    exact ⟨fun hb => by
      obtain ⟨j, hj, ht⟩ := (seenBefore_eq_true accepted i).mp hb
      exact hn j hj ht, hi⟩

/-- Read valid flags from the input registers. Values beyond the last trial are zero. -/
def readAccepted {n r k : ℕ} (L : Layout n r k) (x : Qubits n) (i : ℕ) : Bool :=
  if h : i < r then x (L (.accept ⟨i, h⟩)) else false

private def cvqcPrivate1_markRow {n r k : ℕ} (L : Layout n r k) (i : Fin r) : List (Instr n) :=
  cvqcPrivate1_xorFresh (L (.seen i.castSucc)) (L (.accept i)) (L (.selected i))
    (cvqcPrivate1_separate L (by simp)) (cvqcPrivate1_separate L (by simp)) (cvqcPrivate1_separate L (by simp)) ++
  cvqcPrivate1_xorOr (L (.seen i.castSucc)) (L (.accept i)) (L (.seen i.succ))
    (cvqcPrivate1_separate L (by simp)) (cvqcPrivate1_separate L (by
      intro h
      have hi := congrArg Fin.val (Wire.seen.inj h)
      simp at hi))
    (cvqcPrivate1_separate L (by simp))

private def cvqcPrivate1_markBasis {n r k : ℕ} (L : Layout n r k) (i : Fin r) (x : Qubits n) : Qubits n :=
  let y := cvqcPrivate1_toggle (L (.selected i)) (fun z => !z (L (.seen i.castSucc)) && z (L (.accept i))) x
  cvqcPrivate1_toggle (L (.seen i.succ)) (fun z => z (L (.seen i.castSucc)) || z (L (.accept i))) y

private theorem cvqcPrivate1_markRow_run {n r k : ℕ} (L : Layout n r k) (i : Fin r) (x : Qubits n) :
    runLayer (cvqcPrivate1_markRow L i) (basisAmplitudes x) = basisAmplitudes (cvqcPrivate1_markBasis L i x) := by
  have hPrevNext : L (.seen i.castSucc) ≠ L (.seen i.succ) := by
    apply cvqcPrivate1_separate L
    intro h
    have hi := congrArg Fin.val (Wire.seen.inj h)
    simp at hi
  have hFirst : ∀ ψ, ∀ y : Qubits n, runLayer
      (cvqcPrivate1_xorFresh (L (.seen i.castSucc)) (L (.accept i)) (L (.selected i))
        (cvqcPrivate1_separate L (by simp)) (cvqcPrivate1_separate L (by simp)) (cvqcPrivate1_separate L (by simp))) ψ y =
      ψ (cvqcPrivate1_toggle (L (.selected i)) (fun z => !z (L (.seen i.castSucc)) && z (L (.accept i))) y) :=
    fun ψ y => cvqcPrivate1_xorFresh_run _ _ _ _ _ _ ψ y
  have hRest : ∀ ψ, ∀ y : Qubits n, runLayer
      (cvqcPrivate1_xorOr (L (.seen i.castSucc)) (L (.accept i)) (L (.seen i.succ))
        (cvqcPrivate1_separate L (by simp)) hPrevNext (cvqcPrivate1_separate L (by simp))) ψ y =
      ψ (cvqcPrivate1_toggle (L (.seen i.succ)) (fun z => z (L (.seen i.castSucc)) || z (L (.accept i))) y) :=
    fun ψ y => cvqcPrivate1_xorOr_run _ _ _ _ _ _ ψ y
  have hInvSel : Function.Involutive (cvqcPrivate1_toggle (L (.selected i))
      (fun z => !z (L (.seen i.castSucc)) && z (L (.accept i)))) := by
    apply cvqcPrivate1_toggle_involutive
    intro y b
    rw [Function.update_of_ne (cvqcPrivate1_separate L (by simp : Wire.seen i.castSucc ≠ .selected i)),
      Function.update_of_ne (cvqcPrivate1_separate L (by simp : Wire.accept i ≠ .selected i))]
  have hInvPrev : Function.Involutive (cvqcPrivate1_toggle (L (.seen i.succ))
      (fun z => z (L (.seen i.castSucc)) || z (L (.accept i)))) := by
    apply cvqcPrivate1_toggle_involutive
    intro y b
    rw [Function.update_of_ne hPrevNext,
      Function.update_of_ne (cvqcPrivate1_separate L (by simp : Wire.accept i ≠ .seen i.succ))]
  rw [cvqcPrivate1_markRow, cvqcPrivate1_append_run, cvqcPrivate1_basis_run_of_involutive _ _ hInvSel hFirst,
    cvqcPrivate1_basis_run_of_involutive _ _ hInvPrev hRest]
  rfl


private theorem cvqcPrivate1_markBasis_off {n r k : ℕ} (L : Layout n r k) (i : Fin r) (x : Qubits n)
    (j : Fin n) (hs : j ≠ L (.selected i)) (ht : j ≠ L (.seen i.succ)) :
    cvqcPrivate1_markBasis L i x j = x j := by
  simp only [cvqcPrivate1_markBasis, cvqcPrivate1_toggle, Function.update_of_ne hs, Function.update_of_ne ht]

private theorem cvqcPrivate1_markBasis_selected {n r k : ℕ} (L : Layout n r k) (i : Fin r) (x : Qubits n) :
    cvqcPrivate1_markBasis L i x (L (.selected i)) =
      xor (x (L (.selected i))) ((!x (L (.seen i.castSucc))) && x (L (.accept i))) := by
  simp only [cvqcPrivate1_markBasis, cvqcPrivate1_toggle, Function.update_of_ne (cvqcPrivate1_separate L (by simp :
    Wire.selected i ≠ .seen i.succ)), Function.update_self]

private theorem cvqcPrivate1_markBasis_seen {n r k : ℕ} (L : Layout n r k) (i : Fin r) (x : Qubits n) :
    cvqcPrivate1_markBasis L i x (L (.seen i.succ)) =
      xor (x (L (.seen i.succ))) (x (L (.seen i.castSucc)) || x (L (.accept i))) := by
  simp only [cvqcPrivate1_markBasis, cvqcPrivate1_toggle, Function.update_self,
    Function.update_of_ne (cvqcPrivate1_separate L (by simp : Wire.seen i.castSucc ≠ .selected i)),
    Function.update_of_ne (cvqcPrivate1_separate L (by simp : Wire.seen i.succ ≠ .selected i)),
    Function.update_of_ne (cvqcPrivate1_separate L (by simp : Wire.accept i ≠ .selected i))]

private def cvqcPrivate1_markerWord {n r k : ℕ} (L : Layout n r k) : (t : ℕ) → t ≤ r → List (Instr n)
  | 0, _ => []
  | t + 1, h => cvqcPrivate1_markerWord L t (by omega) ++ cvqcPrivate1_markRow L ⟨t, by omega⟩

private def cvqcPrivate1_markerBasis {n r k : ℕ} (L : Layout n r k) (x : Qubits n) : (t : ℕ) → t ≤ r → Qubits n
  | 0, _ => x
  | t + 1, h => cvqcPrivate1_markBasis L ⟨t, by omega⟩ (cvqcPrivate1_markerBasis L x t (by omega))

private theorem cvqcPrivate1_markerWord_run {n r k : ℕ} (L : Layout n r k) (x : Qubits n) (t : ℕ) (h : t ≤ r) :
    runLayer (cvqcPrivate1_markerWord L t h) (basisAmplitudes x) = basisAmplitudes (cvqcPrivate1_markerBasis L x t h) := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [cvqcPrivate1_markerWord, cvqcPrivate1_markerBasis, cvqcPrivate1_append_run, ih, cvqcPrivate1_markRow_run]

private theorem cvqcPrivate1_markerBasis_off {n r k : ℕ} (L : Layout n r k) (x : Qubits n) (t : ℕ) (h : t ≤ r)
    (j : Fin n) (hs : ∀ i, j ≠ L (.selected i)) (ht : ∀ i, j ≠ L (.seen i)) :
    cvqcPrivate1_markerBasis L x t h j = x j := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [cvqcPrivate1_markerBasis, cvqcPrivate1_markBasis_off L _ _ j (hs _) (ht _), ih]

private theorem cvqcPrivate1_markerBasis_accept {n r k : ℕ} (L : Layout n r k) (x : Qubits n) (t : ℕ) (h : t ≤ r)
    (i : Fin r) : cvqcPrivate1_markerBasis L x t h (L (.accept i)) = x (L (.accept i)) :=
  cvqcPrivate1_markerBasis_off L x t h _ (fun _ => cvqcPrivate1_separate L (by simp)) (fun _ => cvqcPrivate1_separate L (by simp))

/-- Clean markers produce exactly the prefix OR and first-success bits. -/
private theorem cvqcPrivate1_markerBasis_values {n r k : ℕ} (L : Layout n r k) (x : Qubits n)
    (hSeen : ∀ j, x (L (.seen j)) = false) (hSelected : ∀ j, x (L (.selected j)) = false)
    (t : ℕ) (h : t ≤ r) :
    (∀ j : Fin (r + 1), cvqcPrivate1_markerBasis L x t h (L (.seen j)) =
      if j.val ≤ t then seenBefore (readAccepted L x) j.val else false) ∧
    (∀ j : Fin r, cvqcPrivate1_markerBasis L x t h (L (.selected j)) =
      if j.val < t then firstAt (readAccepted L x) j.val else false) := by
  induction t with
  | zero =>
    constructor
    · intro j
      rw [cvqcPrivate1_markerBasis, hSeen]
      by_cases hj : j.val ≤ 0
      · have hz : j.val = 0 := by omega
        simp [hz, seenBefore]
      · simp [hj]
    · intro j
      simp [cvqcPrivate1_markerBasis, hSelected]
  | succ t ih =>
    let i : Fin r := ⟨t, by omega⟩
    have ht : t ≤ r := by omega
    let y := cvqcPrivate1_markerBasis L x t ht
    have hPrev : y (L (.seen i.castSucc)) = seenBefore (readAccepted L x) t := by
      have ht0 : i.castSucc.val ≤ t := le_rfl
      exact (ih ht).1 i.castSucc |>.trans (if_pos ht0)
    have hAccept : y (L (.accept i)) = readAccepted L x t := by
      dsimp only [y]
      rw [cvqcPrivate1_markerBasis_accept]
      simp [readAccepted, i, show t < r by omega]
    constructor
    · intro j
      change cvqcPrivate1_markBasis L i y (L (.seen j)) = _
      by_cases hj : j = i.succ
      · subst j
        have hOld : y (L (.seen i.succ)) = false :=
          ((ih ht).1 i.succ).trans (if_neg (show ¬i.succ.val ≤ t by change ¬ t + 1 ≤ t; omega))
        rw [cvqcPrivate1_markBasis_seen, hOld, hPrev, hAccept, Bool.false_xor]
        change (seenBefore (readAccepted L x) t || readAccepted L x t) =
          (if t + 1 ≤ t + 1 then seenBefore (readAccepted L x) (t + 1) else false)
        simp [seenBefore]
      · rw [cvqcPrivate1_markBasis_off L i y _ (cvqcPrivate1_separate L (by simp))
            (cvqcPrivate1_separate L (fun he => hj (Wire.seen.inj he)))]
        dsimp only [y]
        rw [(ih ht).1 j]
        have hval : j.val ≠ t + 1 := fun he => hj (Fin.ext he)
        have hiff : j.val ≤ t + 1 ↔ j.val ≤ t := by omega
        simp only [hiff]
    · intro j
      change cvqcPrivate1_markBasis L i y (L (.selected j)) = _
      by_cases hj : j = i
      · subst j
        have hOld : y (L (.selected i)) = false :=
          ((ih ht).2 i).trans (if_neg (show ¬i.val < t by change ¬ t < t; omega))
        rw [cvqcPrivate1_markBasis_selected, hOld, hPrev, hAccept, Bool.false_xor]
        change (!seenBefore (readAccepted L x) t && readAccepted L x t) =
          (if t < t + 1 then firstAt (readAccepted L x) t else false)
        simp [firstAt]
      · rw [cvqcPrivate1_markBasis_off L i y _ (cvqcPrivate1_separate L (fun he => hj (Wire.selected.inj he)))
            (cvqcPrivate1_separate L (by simp))]
        dsimp only [y]
        rw [(ih ht).2 j]
        have hval : j.val ≠ t := fun he => hj (Fin.ext he)
        have hiff : j.val < t + 1 ↔ j.val < t := by omega
        simp only [hiff]


private def cvqcPrivate1_swapPair {n r k : ℕ} (L : Layout n r k) (i : Fin r) (j : Fin k) : List (Instr n) :=
  controlledSwap (L (.selected i)) (L (.candidate i j)) (L (.output j))
    (cvqcPrivate1_separate L (by simp)) (cvqcPrivate1_separate L (by simp)) (cvqcPrivate1_separate L (by simp))

private def cvqcPrivate1_swapPairBasis {n r k : ℕ} (L : Layout n r k) (i : Fin r) (x : Qubits n) (j : Fin k) : Qubits n :=
  controlledSwapBasis (L (.selected i)) (L (.candidate i j)) (L (.output j)) x

private def cvqcPrivate1_bankWord {n r k : ℕ} (L : Layout n r k) (i : Fin r) (js : List (Fin k)) : List (Instr n) :=
  js.flatMap (cvqcPrivate1_swapPair L i)

private def cvqcPrivate1_bankBasis {n r k : ℕ} (L : Layout n r k) (i : Fin r)
    (js : List (Fin k)) (x : Qubits n) : Qubits n :=
  js.foldl (cvqcPrivate1_swapPairBasis L i) x

private theorem cvqcPrivate1_bankWord_run {n r k : ℕ} (L : Layout n r k) (i : Fin r)
    (js : List (Fin k)) (x : Qubits n) :
    runLayer (cvqcPrivate1_bankWord L i js) (basisAmplitudes x) = basisAmplitudes (cvqcPrivate1_bankBasis L i js x) := by
  induction js generalizing x with
  | nil => rfl
  | cons j js ih =>
    have hs : runLayer (cvqcPrivate1_swapPair L i j) (basisAmplitudes x) =
        basisAmplitudes (cvqcPrivate1_swapPairBasis L i x j) := by
      apply cvqcPrivate1_basis_run_of_involutive
      · exact controlledSwapBasis_involutive _ _ _
          (cvqcPrivate1_separate L (by simp)) (cvqcPrivate1_separate L (by simp)) (cvqcPrivate1_separate L (by simp))
      · exact run_controlledSwap _ _ _ _ _ _
    rw [cvqcPrivate1_bankWord, List.flatMap_cons, cvqcPrivate1_append_run, hs]
    exact ih _

private theorem cvqcPrivate1_bankBasis_off {n r k : ℕ} (L : Layout n r k) (i : Fin r)
    (js : List (Fin k)) (x : Qubits n) (z : Fin n)
    (hCandidate : ∀ j ∈ js, z ≠ L (.candidate i j)) (hOutput : ∀ j ∈ js, z ≠ L (.output j)) :
    cvqcPrivate1_bankBasis L i js x z = x z := by
  induction js generalizing x with
  | nil => rfl
  | cons j js ih =>
    change cvqcPrivate1_bankBasis L i js (cvqcPrivate1_swapPairBasis L i x j) z = _
    rw [ih _ (fun a ha => hCandidate a (List.mem_cons_of_mem _ ha))
      (fun a ha => hOutput a (List.mem_cons_of_mem _ ha))]
    exact controlledSwapBasis_off _ _ _ _ _ (hCandidate _ (by simp)) (hOutput _ (by simp))

private theorem cvqcPrivate1_bankBasis_output {n r k : ℕ} (L : Layout n r k) (i : Fin r)
    (js : List (Fin k)) (hNodup : js.Nodup) (x : Qubits n) (j : Fin k) :
    cvqcPrivate1_bankBasis L i js x (L (.output j)) =
      if j ∈ js then (if x (L (.selected i)) then x (L (.candidate i j)) else x (L (.output j)))
      else x (L (.output j)) := by
  induction js generalizing x with
  | nil => simp [cvqcPrivate1_bankBasis]
  | cons a js ih =>
    let y := cvqcPrivate1_swapPairBasis L i x a
    change cvqcPrivate1_bankBasis L i js y (L (.output j)) = _
    rw [ih (List.nodup_cons.mp hNodup).2 y]
    have hSel : y (L (.selected i)) = x (L (.selected i)) :=
      controlledSwapBasis_off _ _ _ _ _ (cvqcPrivate1_separate L (by simp)) (cvqcPrivate1_separate L (by simp))
    by_cases hja : j = a
    · subst j
      rw [if_neg (List.nodup_cons.mp hNodup).1]
      simpa only [List.mem_cons, true_or, if_true, y, cvqcPrivate1_swapPairBasis] using
        controlledSwapBasis_right (L (.selected i)) (L (.candidate i a)) (L (.output a)) x
    · have hyOut : y (L (.output j)) = x (L (.output j)) :=
        controlledSwapBasis_off _ _ _ _ _ (cvqcPrivate1_separate L (by simp))
          (cvqcPrivate1_separate L (fun h => hja (Wire.output.inj h)))
      have hyCand : y (L (.candidate i j)) = x (L (.candidate i j)) :=
        controlledSwapBasis_off _ _ _ _ _ (cvqcPrivate1_separate L (fun h => hja (Wire.candidate.inj h).2))
          (cvqcPrivate1_separate L (by simp))
      simp only [hSel, hyOut, hyCand, List.mem_cons, hja, false_or]

private def cvqcPrivate1_swapsWord {n r k : ℕ} (L : Layout n r k) : (t : ℕ) → t ≤ r → List (Instr n)
  | 0, _ => []
  | t + 1, h => cvqcPrivate1_swapsWord L t (by omega) ++ cvqcPrivate1_bankWord L ⟨t, by omega⟩ (List.finRange k)

private def cvqcPrivate1_swapsBasis {n r k : ℕ} (L : Layout n r k) (x : Qubits n) : (t : ℕ) → t ≤ r → Qubits n
  | 0, _ => x
  | t + 1, h => cvqcPrivate1_bankBasis L ⟨t, by omega⟩ (List.finRange k) (cvqcPrivate1_swapsBasis L x t (by omega))

private theorem cvqcPrivate1_swapsWord_run {n r k : ℕ} (L : Layout n r k) (x : Qubits n) (t : ℕ) (h : t ≤ r) :
    runLayer (cvqcPrivate1_swapsWord L t h) (basisAmplitudes x) = basisAmplitudes (cvqcPrivate1_swapsBasis L x t h) := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [cvqcPrivate1_swapsWord, cvqcPrivate1_swapsBasis, cvqcPrivate1_append_run, ih, cvqcPrivate1_bankWord_run]

private theorem cvqcPrivate1_swapsBasis_selected {n r k : ℕ} (L : Layout n r k) (x : Qubits n)
    (t : ℕ) (ht : t ≤ r) (i : Fin r) :
    cvqcPrivate1_swapsBasis L x t ht (L (.selected i)) = x (L (.selected i)) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [cvqcPrivate1_swapsBasis, cvqcPrivate1_bankBasis_off, ih]
    · intro j _
      exact cvqcPrivate1_separate L (by simp)
    · intro j _
      exact cvqcPrivate1_separate L (by simp)

private theorem cvqcPrivate1_swapsBasis_future {n r k : ℕ} (L : Layout n r k) (x : Qubits n)
    (t : ℕ) (ht : t ≤ r) (i : Fin r) (hi : t ≤ i.val) (j : Fin k) :
    cvqcPrivate1_swapsBasis L x t ht (L (.candidate i j)) = x (L (.candidate i j)) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [cvqcPrivate1_swapsBasis, cvqcPrivate1_bankBasis_off, ih (by omega) (by omega)]
    · intro a _
      apply cvqcPrivate1_separate L
      intro h
      have he := congrArg Fin.val (Wire.candidate.inj h).1
      change i.val = t at he
      omega
    · intro a _
      exact cvqcPrivate1_separate L (by simp)

private theorem cvqcPrivate1_swapsBasis_output_succ {n r k : ℕ} (L : Layout n r k) (x : Qubits n)
    (t : ℕ) (ht : t + 1 ≤ r) (j : Fin k) :
    let i : Fin r := ⟨t, by omega⟩
    cvqcPrivate1_swapsBasis L x (t + 1) ht (L (.output j)) =
      if x (L (.selected i)) then x (L (.candidate i j))
      else cvqcPrivate1_swapsBasis L x t (by omega) (L (.output j)) := by
  simp only [cvqcPrivate1_swapsBasis, cvqcPrivate1_bankBasis_output L _ _ (List.nodup_finRange _),
    List.mem_finRange, if_true, cvqcPrivate1_swapsBasis_selected]
  rw [cvqcPrivate1_swapsBasis_future]
  rfl

private theorem cvqcPrivate1_swapsBasis_no_success {n r k : ℕ} (L : Layout n r k) (x : Qubits n)
    (t : ℕ) (ht : t ≤ r) (hNone : ∀ i : Fin r, i.val < t → x (L (.selected i)) = false) (j : Fin k) :
    cvqcPrivate1_swapsBasis L x t ht (L (.output j)) = x (L (.output j)) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [cvqcPrivate1_swapsBasis_output_succ]
    have hLast := hNone ⟨t, by omega⟩ (Nat.lt_succ_self t)
    simp only [hLast, Bool.false_eq_true, if_false]
    exact ih (by omega) (fun i hi => hNone i (by omega))

private theorem cvqcPrivate1_swapsBasis_one_success {n r k : ℕ} (L : Layout n r k) (x : Qubits n)
    (t : ℕ) (ht : t ≤ r) (i : Fin r) (hi : i.val < t)
    (hSelect : x (L (.selected i)) = true)
    (hOthers : ∀ a : Fin r, a ≠ i → x (L (.selected a)) = false) (j : Fin k) :
    cvqcPrivate1_swapsBasis L x t ht (L (.output j)) = x (L (.candidate i j)) := by
  induction t with
  | zero => omega
  | succ t ih =>
    rw [cvqcPrivate1_swapsBasis_output_succ]
    let last : Fin r := ⟨t, by omega⟩
    change (if x (L (.selected last)) then x (L (.candidate last j)) else _) = _
    by_cases h : last = i
    · simp only [h, hSelect, if_true]
    · rw [hOthers last h]
      simp only [Bool.false_eq_true, if_false]
      apply ih (by omega)
      have he : i.val ≠ t := fun e => h (Fin.ext e.symm)
      omega


theorem firstAt_unique (accepted : ℕ → Bool) {i j : ℕ}
    (hi : firstAt accepted i = true) (hj : firstAt accepted j = true) : i = j := by
  have hi' := (firstAt_eq_true accepted i).mp hi
  have hj' := (firstAt_eq_true accepted j).mp hj
  by_contra h
  rcases lt_or_gt_of_ne h with h | h
  · exact Bool.false_ne_true ((hj'.2 i h).symm.trans hi'.1)
  · exact Bool.false_ne_true ((hi'.2 j h).symm.trans hj'.1)

/-- Compute the first accepted trial from read-only flags and move its
quantum payload to the output bank. The output initially holds a fallback. -/
def circuit {n r k : ℕ} (L : Layout n r k) : Layered n :=
  singletonLayers [cvqcPrivate1_markerWord L r le_rfl ++ cvqcPrivate1_swapsWord L r le_rfl]

/-- The underlying permutation on basis assignments. -/
def selectBasis {n r k : ℕ} (L : Layout n r k) (x : Qubits n) : Qubits n :=
  cvqcPrivate1_swapsBasis L (cvqcPrivate1_markerBasis L x r le_rfl) r le_rfl

theorem circuit_basis {n r k : ℕ} (L : Layout n r k) (x : Qubits n) :
    runLayered (circuit L) (basisAmplitudes x) = basisAmplitudes (selectBasis L x) := by
  rw [circuit, singletonLayers_run]
  change runLayer (cvqcPrivate1_markerWord L r le_rfl ++ cvqcPrivate1_swapsWord L r le_rfl) (basisAmplitudes x) = _
  rw [cvqcPrivate1_append_run, cvqcPrivate1_markerWord_run, cvqcPrivate1_swapsWord_run]
  rfl

theorem selectBasis_selected {n r k : ℕ} (L : Layout n r k) (x : Qubits n)
    (hSeen : ∀ j, x (L (.seen j)) = false) (hSelected : ∀ j, x (L (.selected j)) = false)
    (i : Fin r) :
    selectBasis L x (L (.selected i)) = firstAt (readAccepted L x) i.val := by
  unfold selectBasis
  rw [cvqcPrivate1_swapsBasis_selected, (cvqcPrivate1_markerBasis_values L x hSeen hSelected r le_rfl).2 i, if_pos i.isLt]

/-- If the acceptance flag at `i` is the first true flag, the entire original
payload at `i` is moved to the output. -/
theorem selectBasis_output_first {n r k : ℕ} (L : Layout n r k) (x : Qubits n)
    (hSeen : ∀ j, x (L (.seen j)) = false) (hSelected : ∀ j, x (L (.selected j)) = false)
    (i : Fin r) (hFirst : firstAt (readAccepted L x) i.val = true) (j : Fin k) :
    selectBasis L x (L (.output j)) = x (L (.candidate i j)) := by
  let y := cvqcPrivate1_markerBasis L x r le_rfl
  have hFlag (a : Fin r) : y (L (.selected a)) = firstAt (readAccepted L x) a.val :=
    ((cvqcPrivate1_markerBasis_values L x hSeen hSelected r le_rfl).2 a).trans (if_pos a.isLt)
  have hOther (a : Fin r) (ha : a ≠ i) : y (L (.selected a)) = false := by
    rw [hFlag, Bool.eq_false_iff]
    intro hTrue
    exact ha (Fin.ext (firstAt_unique (readAccepted L x) hTrue hFirst))
  change cvqcPrivate1_swapsBasis L y r le_rfl (L (.output j)) = _
  rw [cvqcPrivate1_swapsBasis_one_success L y r le_rfl i i.isLt ((hFlag i).trans hFirst) hOther]
  exact cvqcPrivate1_markerBasis_off L x r le_rfl _ (fun _ => cvqcPrivate1_separate L (by simp)) (fun _ => cvqcPrivate1_separate L (by simp))

/-- If all flags are false, the output retains its original fallback. -/
theorem selectBasis_output_fallback {n r k : ℕ} (L : Layout n r k) (x : Qubits n)
    (hSeen : ∀ j, x (L (.seen j)) = false) (hSelected : ∀ j, x (L (.selected j)) = false)
    (hNone : ∀ i : Fin r, x (L (.accept i)) = false) (j : Fin k) :
    selectBasis L x (L (.output j)) = x (L (.output j)) := by
  let y := cvqcPrivate1_markerBasis L x r le_rfl
  have hFlag (a : Fin r) : y (L (.selected a)) = firstAt (readAccepted L x) a.val :=
    ((cvqcPrivate1_markerBasis_values L x hSeen hSelected r le_rfl).2 a).trans (if_pos a.isLt)
  have hOther (a : Fin r) : y (L (.selected a)) = false := by
    rw [hFlag]
    have ha : readAccepted L x a.val = false := by simp [readAccepted, a.isLt, hNone]
    simp [firstAt, ha]
  change cvqcPrivate1_swapsBasis L y r le_rfl (L (.output j)) = _
  rw [cvqcPrivate1_swapsBasis_no_success L y r le_rfl (fun i _ => hOther i)]
  exact cvqcPrivate1_markerBasis_off L x r le_rfl _ (fun _ => cvqcPrivate1_separate L (by simp)) (fun _ => cvqcPrivate1_separate L (by simp))

private theorem cvqcPrivate1_markRow_length {n r k : ℕ} (L : Layout n r k) (i : Fin r) :
    (cvqcPrivate1_markRow L i).length = 78 := by
  simp [cvqcPrivate1_markRow, cvqcPrivate1_xorOr, cvqcPrivate1_xorFresh, toffoli_length]

private theorem cvqcPrivate1_markerWord_length {n r k : ℕ} (L : Layout n r k) (t : ℕ) (ht : t ≤ r) :
    (cvqcPrivate1_markerWord L t ht).length = t * 78 := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [cvqcPrivate1_markerWord, List.length_append, ih, cvqcPrivate1_markRow_length, Nat.succ_mul]

private theorem cvqcPrivate1_bankWord_length {n r k : ℕ} (L : Layout n r k) (i : Fin r) (js : List (Fin k)) :
    (cvqcPrivate1_bankWord L i js).length = js.length * 39 := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    change (cvqcPrivate1_swapPair L i j ++ cvqcPrivate1_bankWord L i js).length = _
    simp only [List.length_append, cvqcPrivate1_swapPair, controlledSwap_length, ih, List.length_cons, Nat.succ_mul]
    omega

private theorem cvqcPrivate1_swapsWord_length {n r k : ℕ} (L : Layout n r k) (t : ℕ) (ht : t ≤ r) :
    (cvqcPrivate1_swapsWord L t ht).length = t * (k * 39) := by
  induction t with
  | zero => simp [cvqcPrivate1_swapsWord]
  | succ t ih =>
    simp only [cvqcPrivate1_swapsWord, List.length_append, ih, cvqcPrivate1_bankWord_length, List.length_finRange, Nat.succ_mul]

theorem circuit_numInstr {n r k : ℕ} (L : Layout n r k) :
    numInstr (circuit L) = r * (78 + k * 39) := by
  rw [circuit, singletonLayers_numInstr]
  change (cvqcPrivate1_markerWord L r le_rfl ++ cvqcPrivate1_swapsWord L r le_rfl).length + 0 = _
  rw [Nat.add_zero, List.length_append, cvqcPrivate1_markerWord_length, cvqcPrivate1_swapsWord_length, Nat.mul_add]

theorem circuit_valid {n r k : ℕ} (L : Layout n r k) : ∀ l ∈ circuit L, LayerOk l :=
  singletonLayers_layerOk _


/-- Every true acceptance flag is preceded by a unique first successful trial. -/
theorem firstAt_exists_lt (accepted : ℕ → Bool) (t : ℕ) :
    (∃ i < t, firstAt accepted i = true) ↔ seenBefore accepted t = true := by
  induction t with
  | zero => simp [seenBefore]
  | succ t ih =>
    constructor
    · rintro ⟨i, hi, h⟩
      exact (seenBefore_eq_true accepted (t + 1)).mpr
        ⟨i, hi, ((firstAt_eq_true accepted i).mp h).1⟩
    · intro hs
      by_cases h : seenBefore accepted t
      · obtain ⟨i, hi, hFirst⟩ := ih.mpr h
        exact ⟨i, by omega, hFirst⟩
      · have hFlag : accepted t = true := by simpa [seenBefore, h] using hs
        exact ⟨t, Nat.lt_succ_self _, by simp [firstAt, h, hFlag]⟩

theorem selectBasis_injective {n r k : ℕ} (L : Layout n r k) :
    Function.Injective (selectBasis L) := by
  intro x y h
  have hRun : runLayered (circuit L) (basisAmplitudes x) =
      runLayered (circuit L) (basisAmplitudes y) := by rw [circuit_basis, circuit_basis, h]
  have hInv := congrArg (runLayered (inverseNativeCircuit (circuit L))) hRun
  simp only [inverseNativeCircuit_run] at hInv
  by_contra hxy
  have he := congrFun hInv x
  simp [basisAmplitudes, hxy] at he

/-- The basis-level selector also specifies the exact coherent amplitude
on every output reached from an arbitrary superposition of inputs. -/
theorem circuit_apply {n r k : ℕ} (L : Layout n r k) (ψ : QState n) (x : Qubits n) :
    runLayered (circuit L) ψ (selectBasis L x) = ψ x := by
  classical
  have hExpand : ψ = ∑ y : Qubits n, ψ y • basisAmplitudes y := by
    funext z
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, basisAmplitudes, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single z]
    · simp
    · intro y _ hy
      simp [Ne.symm hy]
    · simp
  let U := nativeCircuitLinear (circuit L)
  have hU (v : QState n) : U v = runLayered (circuit L) v := nativeCircuitLinear_apply _ _
  have hMap : runLayered (circuit L) ψ =
      ∑ y : Qubits n, ψ y • basisAmplitudes (selectBasis L y) := calc
    _ = U ψ := (hU ψ).symm
    _ = U (∑ y : Qubits n, ψ y • basisAmplitudes y) := congrArg U hExpand
    _ = _ := by
      rw [map_sum]
      simp only [map_smul]
      simp only [hU, circuit_basis]
  rw [hMap, Finset.sum_apply]
  rw [Finset.sum_eq_single x]
  · simp [basisAmplitudes]
  · intro y _ hy
    simp [basisAmplitudes, show selectBasis L x ≠ selectBasis L y from fun h =>
      hy ((selectBasis_injective L h).symm)]
  · simp


private theorem cvqcPrivate1_swapsBasis_off {n r k : ℕ} (L : Layout n r k) (x : Qubits n)
    (t : ℕ) (ht : t ≤ r) (z : Fin n)
    (hCandidate : ∀ i j, z ≠ L (.candidate i j)) (hOutput : ∀ j, z ≠ L (.output j)) :
    cvqcPrivate1_swapsBasis L x t ht z = x z := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [cvqcPrivate1_swapsBasis, cvqcPrivate1_bankBasis_off, ih]
    · intro j _
      exact hCandidate _ j
    · intro j _
      exact hOutput j

theorem selectBasis_accept {n r k : ℕ} (L : Layout n r k) (x : Qubits n) (i : Fin r) :
    selectBasis L x (L (.accept i)) = x (L (.accept i)) := by
  unfold selectBasis
  rw [cvqcPrivate1_swapsBasis_off L _ _ _ _ (fun _ _ => cvqcPrivate1_separate L (by simp)) (fun _ => cvqcPrivate1_separate L (by simp))]
  exact cvqcPrivate1_markerBasis_accept L x r le_rfl i

theorem selectBasis_seen {n r k : ℕ} (L : Layout n r k) (x : Qubits n)
    (hSeen : ∀ j, x (L (.seen j)) = false) (hSelected : ∀ j, x (L (.selected j)) = false)
    (i : Fin (r + 1)) :
    selectBasis L x (L (.seen i)) = seenBefore (readAccepted L x) i.val := by
  unfold selectBasis
  rw [cvqcPrivate1_swapsBasis_off L _ _ _ _ (fun _ _ => cvqcPrivate1_separate L (by simp)) (fun _ => cvqcPrivate1_separate L (by simp))]
  have hi : i.val ≤ r := Nat.le_of_lt_succ i.isLt
  exact ((cvqcPrivate1_markerBasis_values L x hSeen hSelected r le_rfl).1 i).trans (if_pos hi)

theorem selectBasis_off_layout {n r k : ℕ} (L : Layout n r k) (x : Qubits n) (j : Fin n)
    (h : ∀ a, j ≠ L a) : selectBasis L x j = x j := by
  unfold selectBasis
  rw [cvqcPrivate1_swapsBasis_off L _ _ _ _ (fun _ _ => h _) (fun _ => h _)]
  exact cvqcPrivate1_markerBasis_off L x r le_rfl j (fun _ => h _) (fun _ => h _)

/-- Number of wires in the standalone selector, including the trial payloads,
acceptance flags, scratch markers and fallback output. -/
def width (trials payload : ℕ) : ℕ :=
  trials + ((trials + 1) + (trials + (trials * payload + payload)))

private def cvqcPrivate1_wireSum (r k : ℕ) :
    Wire r k ≃ Fin r ⊕ (Fin (r + 1) ⊕ (Fin r ⊕ ((Fin r × Fin k) ⊕ Fin k))) where
  toFun
    | .accept i => .inl i
    | .seen i => .inr (.inl i)
    | .selected i => .inr (.inr (.inl i))
    | .candidate i j => .inr (.inr (.inr (.inl (i, j))))
    | .output j => .inr (.inr (.inr (.inr j)))
  invFun
    | .inl i => .accept i
    | .inr (.inl i) => .seen i
    | .inr (.inr (.inl i)) => .selected i
    | .inr (.inr (.inr (.inl (i, j)))) => .candidate i j
    | .inr (.inr (.inr (.inr j))) => .output j
  left_inv := by intro w; cases w <;> rfl
  right_inv := by rintro (i | (i | (i | (⟨i, j⟩ | j)))) <;> rfl

/-- A concrete contiguous layout; the same word can also be placed using any
injective layout inside the prefix simulator's ambient register. -/
def compactLayout (r k : ℕ) : Layout (width r k) r k :=
  let tail := (Equiv.sumCongr finProdFinEquiv (Equiv.refl (Fin k))).trans finSumFinEquiv
  let votes := (Equiv.sumCongr (Equiv.refl (Fin r)) tail).trans finSumFinEquiv
  let history := (Equiv.sumCongr (Equiv.refl (Fin (r + 1))) votes).trans finSumFinEquiv
  let all := (Equiv.sumCongr (Equiv.refl (Fin r)) history).trans finSumFinEquiv
  ((cvqcPrivate1_wireSum r k).trans all).toEmbedding


private theorem cvqcPrivate1_bankBasis_idle {n r k : ℕ} (L : Layout n r k) (i : Fin r)
    (js : List (Fin k)) (x : Qubits n) (h : x (L (.selected i)) = false) :
    cvqcPrivate1_bankBasis L i js x = x := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    change cvqcPrivate1_bankBasis L i js (cvqcPrivate1_swapPairBasis L i x j) = x
    have hx : cvqcPrivate1_swapPairBasis L i x j = x := by simp [cvqcPrivate1_swapPairBasis, controlledSwapBasis, h]
    rw [hx, ih]

private theorem cvqcPrivate1_swapsBasis_idle {n r k : ℕ} (L : Layout n r k) (x : Qubits n)
    (t : ℕ) (ht : t ≤ r) (hNone : ∀ i : Fin r, i.val < t → x (L (.selected i)) = false) :
    cvqcPrivate1_swapsBasis L x t ht = x := by
  induction t with
  | zero => rfl
  | succ t ih =>
    let i : Fin r := ⟨t, by omega⟩
    change cvqcPrivate1_bankBasis L i (List.finRange k) (cvqcPrivate1_swapsBasis L x t (by omega)) = x
    rw [ih (by omega) (fun a ha => hNone a (by omega))]
    exact cvqcPrivate1_bankBasis_idle L i _ x (hNone i (Nat.lt_succ_self t))

private theorem cvqcPrivate1_swapsBasis_only {n r k : ℕ} (L : Layout n r k) (x : Qubits n)
    (t : ℕ) (ht : t ≤ r) (i : Fin r) (hi : i.val < t)
    (hOthers : ∀ a : Fin r, a ≠ i → x (L (.selected a)) = false) :
    cvqcPrivate1_swapsBasis L x t ht = cvqcPrivate1_bankBasis L i (List.finRange k) x := by
  induction t with
  | zero => omega
  | succ t ih =>
    let last : Fin r := ⟨t, by omega⟩
    change cvqcPrivate1_bankBasis L last (List.finRange k) (cvqcPrivate1_swapsBasis L x t (by omega)) = _
    by_cases h : last = i
    · rw [h, cvqcPrivate1_swapsBasis_idle]
      intro a ha
      exact hOthers a (fun he => by
        have heq := congrArg Fin.val (he.trans h.symm)
        exact (Nat.ne_of_lt ha) heq)
    · have hFalse : cvqcPrivate1_swapsBasis L x t (by omega) (L (.selected last)) = false :=
        (cvqcPrivate1_swapsBasis_selected L x t (by omega) last).trans (hOthers last h)
      rw [cvqcPrivate1_bankBasis_idle L last _ _ hFalse]
      apply ih (by omega)
      have hne : i.val ≠ t := fun e => h (Fin.ext e.symm)
      omega

private theorem cvqcPrivate1_bankBasis_candidate {n r k : ℕ} (L : Layout n r k) (i : Fin r)
    (js : List (Fin k)) (hNodup : js.Nodup) (x : Qubits n) (j : Fin k) :
    cvqcPrivate1_bankBasis L i js x (L (.candidate i j)) =
      if j ∈ js then (if x (L (.selected i)) then x (L (.output j)) else x (L (.candidate i j)))
      else x (L (.candidate i j)) := by
  induction js generalizing x with
  | nil => simp [cvqcPrivate1_bankBasis]
  | cons a js ih =>
    let y := cvqcPrivate1_swapPairBasis L i x a
    change cvqcPrivate1_bankBasis L i js y (L (.candidate i j)) = _
    rw [ih (List.nodup_cons.mp hNodup).2 y]
    have hSel : y (L (.selected i)) = x (L (.selected i)) :=
      controlledSwapBasis_off _ _ _ _ _ (cvqcPrivate1_separate L (by simp)) (cvqcPrivate1_separate L (by simp))
    by_cases hja : j = a
    · subst j
      rw [if_neg (List.nodup_cons.mp hNodup).1]
      simpa only [List.mem_cons, true_or, if_true, y, cvqcPrivate1_swapPairBasis] using
        controlledSwapBasis_left (L (.selected i)) (L (.candidate i a)) (L (.output a))
          (cvqcPrivate1_separate L (by simp)) x
    · have hyOut : y (L (.output j)) = x (L (.output j)) :=
        controlledSwapBasis_off _ _ _ _ _ (cvqcPrivate1_separate L (by simp))
          (cvqcPrivate1_separate L (fun h => hja (Wire.output.inj h)))
      have hyCand : y (L (.candidate i j)) = x (L (.candidate i j)) :=
        controlledSwapBasis_off _ _ _ _ _ (cvqcPrivate1_separate L (fun h => hja (Wire.candidate.inj h).2))
          (cvqcPrivate1_separate L (by simp))
      simp only [hSel, hyOut, hyCand, List.mem_cons, hja, false_or]

private theorem cvqcPrivate1_selected_other_false {n r k : ℕ} (L : Layout n r k) (x : Qubits n)
    (hSeen : ∀ j, x (L (.seen j)) = false) (hSelected : ∀ j, x (L (.selected j)) = false)
    (i : Fin r) (hFirst : firstAt (readAccepted L x) i.val = true) :
    ∀ a : Fin r, a ≠ i → cvqcPrivate1_markerBasis L x r le_rfl (L (.selected a)) = false := by
  intro a ha
  rw [(cvqcPrivate1_markerBasis_values L x hSeen hSelected r le_rfl).2 a, if_pos a.isLt, Bool.eq_false_iff]
  intro hTrue
  exact ha (Fin.ext (firstAt_unique (readAccepted L x) hTrue hFirst))

/-- The chosen trial receives the old fallback register, while all other trial
registers remain exactly where they were. -/
theorem selectBasis_candidate_first {n r k : ℕ} (L : Layout n r k) (x : Qubits n)
    (hSeen : ∀ j, x (L (.seen j)) = false) (hSelected : ∀ j, x (L (.selected j)) = false)
    (i : Fin r) (hFirst : firstAt (readAccepted L x) i.val = true) (a : Fin r) (j : Fin k) :
    selectBasis L x (L (.candidate a j)) = if a = i then x (L (.output j)) else x (L (.candidate a j)) := by
  let y := cvqcPrivate1_markerBasis L x r le_rfl
  have hY : y (L (.selected i)) = true :=
    ((cvqcPrivate1_markerBasis_values L x hSeen hSelected r le_rfl).2 i).trans ((if_pos i.isLt).trans hFirst)
  change cvqcPrivate1_swapsBasis L y r le_rfl (L (.candidate a j)) = _
  rw [cvqcPrivate1_swapsBasis_only L y r le_rfl i i.isLt (cvqcPrivate1_selected_other_false L x hSeen hSelected i hFirst)]
  by_cases ha : a = i
  · subst a
    rw [cvqcPrivate1_bankBasis_candidate _ _ _ (List.nodup_finRange _), if_pos (List.mem_finRange _), if_pos hY, if_pos rfl]
    exact cvqcPrivate1_markerBasis_off L x r le_rfl _ (fun _ => cvqcPrivate1_separate L (by simp)) (fun _ => cvqcPrivate1_separate L (by simp))
  · rw [cvqcPrivate1_bankBasis_off L i _ y _ (fun b _ => cvqcPrivate1_separate L (fun h => ha (Wire.candidate.inj h).1))
      (fun _ _ => cvqcPrivate1_separate L (by simp)), if_neg ha]
    exact cvqcPrivate1_markerBasis_off L x r le_rfl _ (fun _ => cvqcPrivate1_separate L (by simp)) (fun _ => cvqcPrivate1_separate L (by simp))

theorem selectBasis_candidate_fallback {n r k : ℕ} (L : Layout n r k) (x : Qubits n)
    (hSeen : ∀ j, x (L (.seen j)) = false) (hSelected : ∀ j, x (L (.selected j)) = false)
    (hNone : ∀ i : Fin r, x (L (.accept i)) = false) (a : Fin r) (j : Fin k) :
    selectBasis L x (L (.candidate a j)) = x (L (.candidate a j)) := by
  let y := cvqcPrivate1_markerBasis L x r le_rfl
  have hFlag (b : Fin r) : y (L (.selected b)) = false := by
    have hr : readAccepted L x b.val = false := by simp [readAccepted, b.isLt, hNone]
    exact ((cvqcPrivate1_markerBasis_values L x hSeen hSelected r le_rfl).2 b).trans
      ((if_pos b.isLt).trans (by simp [firstAt, hr]))
  change cvqcPrivate1_swapsBasis L y r le_rfl (L (.candidate a j)) = _
  rw [cvqcPrivate1_swapsBasis_idle L y r le_rfl (fun i _ => hFlag i)]
  exact cvqcPrivate1_markerBasis_off L x r le_rfl _ (fun _ => cvqcPrivate1_separate L (by simp)) (fun _ => cvqcPrivate1_separate L (by simp))

/-- The native output bank as an embedding, for insertion of a next-attempt circuit. -/
def outputWire {n r k : ℕ} (L : Layout n r k) : Fin k ↪ Fin n :=
  ⟨fun j => L (.output j), fun _ _ h => Wire.output.inj (L.injective h)⟩

/-- The original quantum payload for one independent preparation attempt. -/
def candidateWire {n r k : ℕ} (L : Layout n r k) (i : Fin r) : Fin k ↪ Fin n :=
  ⟨fun j => L (.candidate i j), fun _ _ h => (Wire.candidate.inj (L.injective h)).2⟩


private theorem cvqcPrivate1_replacement_off_tags {n r k : ℕ} (L : Layout n r k)
    (tag : Fin k → Wire r k) (e : Fin k ↪ Fin n) (he : ∀ j, e j = L (tag j))
    (x : Qubits n) (v : Qubits k) (a : Wire r k) (ha : ∀ j, a ≠ tag j) :
    Steane.replaceBits e x v (L a) = x (L a) := by
  apply Steane.replaceBits_outside
  rintro ⟨j, hj⟩
  rw [he j] at hj
  exact ha j (L.injective hj.symm)

private theorem cvqcPrivate1_readAccepted_replace_of_separate {n r k : ℕ} (L : Layout n r k)
    (e : Fin k ↪ Fin n) (x : Qubits n) (v : Qubits k)
    (h : ∀ i j, e j ≠ L (.accept i)) :
    readAccepted L (Steane.replaceBits e x v) = readAccepted L x := by
  funext i
  simp only [readAccepted]
  split
  · apply Steane.replaceBits_outside
    rintro ⟨j, hj⟩
    exact h _ j hj
  · rfl

/-- Replacing the successful input payload before selection is exactly
the same basis assignment as replacing the output afterward. -/
theorem selectBasis_replace_first {n r k : ℕ} (L : Layout n r k) (x : Qubits n)
    (hSeen : ∀ j, x (L (.seen j)) = false) (hSelected : ∀ j, x (L (.selected j)) = false)
    (i : Fin r) (hFirst : firstAt (readAccepted L x) i.val = true) (v : Qubits k) :
    selectBasis L (Steane.replaceBits (candidateWire L i) x v) =
      Steane.replaceBits (outputWire L) (selectBasis L x) v := by
  let y := Steane.replaceBits (candidateWire L i) x v
  have hY (a : Wire r k) (ha : ∀ j, a ≠ .candidate i j) : y (L a) = x (L a) :=
    cvqcPrivate1_replacement_off_tags L _ _ (fun _ => rfl) x v a ha
  have hOut (a : Wire r k) (ha : ∀ j, a ≠ .output j) :
      Steane.replaceBits (outputWire L) (selectBasis L x) v (L a) = selectBasis L x (L a) :=
    cvqcPrivate1_replacement_off_tags L _ _ (fun _ => rfl) _ v a ha
  have hRead : readAccepted L y = readAccepted L x :=
    cvqcPrivate1_readAccepted_replace_of_separate L _ x v (fun _ _ => cvqcPrivate1_separate L (by simp))
  have hYseen (j) : y (L (.seen j)) = false := (hY _ (fun _ => by simp)).trans (hSeen j)
  have hYselected (j) : y (L (.selected j)) = false := (hY _ (fun _ => by simp)).trans (hSelected j)
  have hYfirst : firstAt (readAccepted L y) i.val = true := by rw [hRead]; exact hFirst
  change selectBasis L y = _
  funext z
  by_cases hz : ∃ a, L a = z
  · obtain ⟨a, rfl⟩ := hz
    cases a with
    | accept j =>
      rw [hOut _ (fun _ => by simp), selectBasis_accept, selectBasis_accept, hY _ (fun _ => by simp)]
    | seen j =>
      rw [hOut _ (fun _ => by simp), selectBasis_seen L y hYseen hYselected,
        selectBasis_seen L x hSeen hSelected, hRead]
    | selected j =>
      rw [hOut _ (fun _ => by simp), selectBasis_selected L y hYseen hYselected,
        selectBasis_selected L x hSeen hSelected, hRead]
    | candidate a j =>
      rw [hOut _ (fun _ => by simp), selectBasis_candidate_first L y hYseen hYselected i hYfirst,
        selectBasis_candidate_first L x hSeen hSelected i hFirst]
      by_cases ha : a = i
      · rw [if_pos ha, if_pos ha, hY _ (fun _ => by simp)]
      · rw [if_neg ha, if_neg ha, hY _ (fun b h => ha (Wire.candidate.inj h).1)]
    | output j =>
      rw [selectBasis_output_first L y hYseen hYselected i hYfirst]
      exact (Steane.replaceBits_inside _ x v j).trans (Steane.replaceBits_inside _ (selectBasis L x) v j).symm
  · have hOff (a : Wire r k) : z ≠ L a := fun e => hz ⟨a, e.symm⟩
    rw [selectBasis_off_layout L y z hOff, Steane.replaceBits_outside _ _ _ _
      (fun ⟨j, hj⟩ => hOff (.output j) hj.symm), selectBasis_off_layout L x z hOff]
    exact Steane.replaceBits_outside _ _ _ _ (fun ⟨j, hj⟩ => hOff (.candidate i j) hj.symm)


/-- Replacing the fallback input passes directly through an all-rejected
selection, without touching the unselected trial payloads or the markers. -/
theorem selectBasis_replace_fallback {n r k : ℕ} (L : Layout n r k) (x : Qubits n)
    (hSeen : ∀ j, x (L (.seen j)) = false) (hSelected : ∀ j, x (L (.selected j)) = false)
    (hNone : ∀ i : Fin r, x (L (.accept i)) = false) (v : Qubits k) :
    selectBasis L (Steane.replaceBits (outputWire L) x v) =
      Steane.replaceBits (outputWire L) (selectBasis L x) v := by
  let y := Steane.replaceBits (outputWire L) x v
  have hY (a : Wire r k) (ha : ∀ j, a ≠ .output j) : y (L a) = x (L a) :=
    cvqcPrivate1_replacement_off_tags L _ _ (fun _ => rfl) x v a ha
  have hOut (a : Wire r k) (ha : ∀ j, a ≠ .output j) :
      Steane.replaceBits (outputWire L) (selectBasis L x) v (L a) = selectBasis L x (L a) :=
    cvqcPrivate1_replacement_off_tags L _ _ (fun _ => rfl) _ v a ha
  have hRead : readAccepted L y = readAccepted L x :=
    cvqcPrivate1_readAccepted_replace_of_separate L _ x v (fun _ _ => cvqcPrivate1_separate L (by simp))
  have hYseen (j) : y (L (.seen j)) = false := (hY _ (fun _ => by simp)).trans (hSeen j)
  have hYselected (j) : y (L (.selected j)) = false := (hY _ (fun _ => by simp)).trans (hSelected j)
  have hYnone (j) : y (L (.accept j)) = false := (hY _ (fun _ => by simp)).trans (hNone j)
  change selectBasis L y = _
  funext z
  by_cases hz : ∃ a, L a = z
  · obtain ⟨a, rfl⟩ := hz
    cases a with
    | accept j =>
      rw [hOut _ (fun _ => by simp), selectBasis_accept, selectBasis_accept, hY _ (fun _ => by simp)]
    | seen j =>
      rw [hOut _ (fun _ => by simp), selectBasis_seen L y hYseen hYselected,
        selectBasis_seen L x hSeen hSelected, hRead]
    | selected j =>
      rw [hOut _ (fun _ => by simp), selectBasis_selected L y hYseen hYselected,
        selectBasis_selected L x hSeen hSelected, hRead]
    | candidate a j =>
      rw [hOut _ (fun _ => by simp), selectBasis_candidate_fallback L y hYseen hYselected hYnone,
        selectBasis_candidate_fallback L x hSeen hSelected hNone, hY _ (fun _ => by simp)]
    | output j =>
      rw [selectBasis_output_fallback L y hYseen hYselected hYnone]
      exact (Steane.replaceBits_inside _ x v j).trans (Steane.replaceBits_inside _ (selectBasis L x) v j).symm
  · have hOff (a : Wire r k) : z ≠ L a := fun e => hz ⟨a, e.symm⟩
    have hNotOutput : ¬∃ j, outputWire L j = z := fun ⟨j, hj⟩ => hOff (.output j) hj.symm
    rw [selectBasis_off_layout L y z hOff, Steane.replaceBits_outside _ _ _ _ hNotOutput,
      selectBasis_off_layout L x z hOff]
    exact Steane.replaceBits_outside _ _ _ _ hNotOutput

private theorem cvqcPrivate1_circuit_payload_action {n r k : ℕ} (L : Layout n r k) (source : Fin k ↪ Fin n)
    (ψ : QState n) (x : Qubits n) (c : Layered k)
    (hRead : selectBasis L x ∘ outputWire L = x ∘ source)
    (hReplace : ∀ v, selectBasis L (Steane.replaceBits source x v) =
      Steane.replaceBits (outputWire L) (selectBasis L x) v) :
    runLayered (Steane.embedCircuit (outputWire L) c) (runLayered (circuit L) ψ) (selectBasis L x) =
      runLayered (Steane.embedCircuit source c) ψ x := by
  rw [Steane.runEmbedded_apply, Steane.runEmbedded_apply, hRead]
  have hFiber : (fun v => runLayered (circuit L) ψ
      (Steane.replaceBits (outputWire L) (selectBasis L x) v)) =
      fun v => ψ (Steane.replaceBits source x v) := by
    funext v
    rw [← hReplace v, circuit_apply]
  rw [hFiber]

/-- Any next-attempt circuit acts on the selected quantum payload, including
on coherent superpositions. -/
theorem circuit_payload_action_first {n r k : ℕ} (L : Layout n r k) (ψ : QState n) (x : Qubits n)
    (hSeen : ∀ j, x (L (.seen j)) = false) (hSelected : ∀ j, x (L (.selected j)) = false)
    (i : Fin r) (hFirst : firstAt (readAccepted L x) i.val = true) (c : Layered k) :
    runLayered (Steane.embedCircuit (outputWire L) c) (runLayered (circuit L) ψ) (selectBasis L x) =
      runLayered (Steane.embedCircuit (candidateWire L i) c) ψ x :=
  cvqcPrivate1_circuit_payload_action L _ ψ x c (funext (selectBasis_output_first L x hSeen hSelected i hFirst))
    (selectBasis_replace_first L x hSeen hSelected i hFirst)

theorem circuit_payload_action_fallback {n r k : ℕ} (L : Layout n r k) (ψ : QState n) (x : Qubits n)
    (hSeen : ∀ j, x (L (.seen j)) = false) (hSelected : ∀ j, x (L (.selected j)) = false)
    (hNone : ∀ i : Fin r, x (L (.accept i)) = false) (c : Layered k) :
    runLayered (Steane.embedCircuit (outputWire L) c) (runLayered (circuit L) ψ) (selectBasis L x) =
      runLayered (Steane.embedCircuit (outputWire L) c) ψ x :=
  cvqcPrivate1_circuit_payload_action L _ ψ x c (funext (selectBasis_output_fallback L x hSeen hSelected hNone))
    (selectBasis_replace_fallback L x hSeen hSelected hNone)

end QSampVerif.NativeFirstSuccess

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeFirstSuccessEffects


set_option autoImplicit false

namespace QSampVerif.NativeFirstSuccess

open QAlgorithms QAlgorithms.Complexity
open scoped BigOperators Matrix

/-- An embedded operator sums only over the local payload, holding every
wire outside the embedding fixed. -/
theorem embedOp_mulVec_fiber {n k : ℕ} (e : Fin k ↪ Fin n)
    (M : Matrix (Qubits k) (Qubits k) ℂ) (ψ : QState n) (x : Qubits n) :
    (embedOp M e *ᵥ ψ) x = ∑ v : Qubits k, M (x ∘ e) v * ψ (Steane.replaceBits e x v) := by
  classical
  let compatible (y : Qubits n) : Prop := ∀ a : Fin n, a ∉ Set.range e → x a = y a
  have hIn (v : Qubits k) : Steane.replaceBits e x v ∘ e = v := funext (Steane.replaceBits_inside _ _ _)
  have hCompatible (v : Qubits k) : compatible (Steane.replaceBits e x v) :=
    fun a ha => (Steane.replaceBits_outside e x v a ha).symm
  have hReplace (y : Qubits n) (hy : compatible y) :
      Steane.replaceBits e x (y ∘ e) = y := by
    funext a
    by_cases h : a ∈ Set.range e
    · obtain ⟨j, rfl⟩ := h
      exact Steane.replaceBits_inside _ _ _ j
    · exact (Steane.replaceBits_outside e x (y ∘ e) a h).trans (hy a h)
  change (∑ y : Qubits n, (if compatible y then M (x ∘ e) (y ∘ e) else 0) * ψ y) = _
  simp only [ite_mul, zero_mul]
  rw [← Finset.sum_filter]
  refine Finset.sum_bij' (fun y _ => y ∘ e) (fun v _ => Steane.replaceBits e x v) ?_ ?_ ?_ ?_ ?_
  · intro y _
    exact Finset.mem_univ (y ∘ e)
  · intro v _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hCompatible v⟩
  · intro y hy
    exact hReplace _ (Finset.mem_filter.mp hy).2
  · intro v _
    exact hIn v
  · intro y hy
    rw [hReplace _ (Finset.mem_filter.mp hy).2]

private theorem cvqcPrivate2_localOperator_action {n r k : ℕ} (L : Layout n r k) (source : Fin k ↪ Fin n)
    (ψ : QState n) (x : Qubits n) (M : Matrix (Qubits k) (Qubits k) ℂ)
    (hRead : selectBasis L x ∘ outputWire L = x ∘ source)
    (hReplace : ∀ v, selectBasis L (Steane.replaceBits source x v) =
      Steane.replaceBits (outputWire L) (selectBasis L x) v) :
    (embedOp M (outputWire L) *ᵥ runLayered (circuit L) ψ) (selectBasis L x) =
      (embedOp M source *ᵥ ψ) x := by
  rw [embedOp_mulVec_fiber, embedOp_mulVec_fiber, hRead]
  apply Finset.sum_congr rfl
  intro v _
  rw [← hReplace v, circuit_apply]

theorem localOperator_action_first {n r k : ℕ} (L : Layout n r k) (ψ : QState n) (x : Qubits n)
    (hSeen : ∀ j, x (L (.seen j)) = false) (hSelected : ∀ j, x (L (.selected j)) = false)
    (i : Fin r) (hFirst : firstAt (readAccepted L x) i.val = true) (M : Matrix (Qubits k) (Qubits k) ℂ) :
    (embedOp M (outputWire L) *ᵥ runLayered (circuit L) ψ) (selectBasis L x) =
      (embedOp M (candidateWire L i) *ᵥ ψ) x :=
  cvqcPrivate2_localOperator_action L _ ψ x M (funext (selectBasis_output_first L x hSeen hSelected i hFirst))
    (selectBasis_replace_first L x hSeen hSelected i hFirst)

theorem localOperator_action_fallback {n r k : ℕ} (L : Layout n r k) (ψ : QState n) (x : Qubits n)
    (hSeen : ∀ j, x (L (.seen j)) = false) (hSelected : ∀ j, x (L (.selected j)) = false)
    (hNone : ∀ i : Fin r, x (L (.accept i)) = false) (M : Matrix (Qubits k) (Qubits k) ℂ) :
    (embedOp M (outputWire L) *ᵥ runLayered (circuit L) ψ) (selectBasis L x) =
      (embedOp M (outputWire L) *ᵥ ψ) x :=
  cvqcPrivate2_localOperator_action L _ ψ x M (funext (selectBasis_output_fallback L x hSeen hSelected hNone))
    (selectBasis_replace_fallback L x hSeen hSelected hNone)

private noncomputable def cvqcPrivate2_selectEquiv {n r k : ℕ} (L : Layout n r k) : Qubits n ≃ Qubits n :=
  Equiv.ofBijective (selectBasis L) ⟨selectBasis_injective L, Finite.surjective_of_injective (selectBasis_injective L)⟩

/-- The expectation of an arbitrary output effect, with the original first
selected attempt recorded. This also accepts entangled prefix data. -/
theorem circuit_effect_first {n r k : ℕ} (L : Layout n r k) (ψ : QState n)
    (hClean : ∀ x, ψ x ≠ 0 → (∀ j, x (L (.seen j)) = false) ∧ (∀ j, x (L (.selected j)) = false))
    (i : Fin r) (M : Matrix (Qubits k) (Qubits k) ℂ) :
    let out := runLayered (circuit L) ψ
    (∑ y : Qubits n, if y (L (.selected i)) then
      star (out y) * (embedOp M (outputWire L) *ᵥ out) y else 0) =
    ∑ x : Qubits n, if firstAt (readAccepted L x) i.val then
      star (ψ x) * (embedOp M (candidateWire L i) *ᵥ ψ) x else 0 := by
  dsimp only
  symm
  refine Fintype.sum_equiv (cvqcPrivate2_selectEquiv L) _ _ (fun x => ?_)
  have hApply : cvqcPrivate2_selectEquiv L x = selectBasis L x := rfl
  simp only [hApply]
  change (if firstAt (readAccepted L x) i.val then _ else _) =
    (if selectBasis L x (L (.selected i)) then _ else _)
  by_cases h : ψ x = 0
  · simp [circuit_apply, h]
  obtain ⟨hs, ht⟩ := hClean x h
  rw [selectBasis_selected L x hs ht]
  by_cases hFirst : firstAt (readAccepted L x) i.val
  · simp only [hFirst, if_true, circuit_apply, localOperator_action_first L ψ x hs ht i hFirst M]
  · simp [hFirst]

private theorem cvqcPrivate2_seenLast_false {n r k : ℕ} (L : Layout n r k) (x : Qubits n) :
    seenBefore (readAccepted L x) r = false ↔ ∀ i : Fin r, x (L (.accept i)) = false := by
  simp only [Bool.eq_false_iff]
  constructor
  · intro hn i h
    apply hn ((seenBefore_eq_true _ _).mpr ⟨i.val, i.isLt, by simpa [readAccepted, i.isLt] using h⟩)
  · intro hn ht
    obtain ⟨i, hi, h⟩ := (seenBefore_eq_true _ _).mp ht
    exact hn ⟨i, hi⟩ (by simpa [readAccepted, hi] using h)

/-- The fallback contribution to a local output effect is exactly the all-rejected
prefix branch, with the original fallback register. -/
theorem circuit_effect_fallback {n r k : ℕ} (L : Layout n r k) (ψ : QState n)
    (hClean : ∀ x, ψ x ≠ 0 → (∀ j, x (L (.seen j)) = false) ∧ (∀ j, x (L (.selected j)) = false))
    (M : Matrix (Qubits k) (Qubits k) ℂ) :
    let out := runLayered (circuit L) ψ
    (∑ y : Qubits n, if !(y (L (.seen (Fin.last r)))) then
      star (out y) * (embedOp M (outputWire L) *ᵥ out) y else 0) =
    ∑ x : Qubits n, if !(seenBefore (readAccepted L x) r) then
      star (ψ x) * (embedOp M (outputWire L) *ᵥ ψ) x else 0 := by
  dsimp only
  symm
  refine Fintype.sum_equiv (cvqcPrivate2_selectEquiv L) _ _ (fun x => ?_)
  have hApply : cvqcPrivate2_selectEquiv L x = selectBasis L x := rfl
  simp only [hApply]
  change (if !(seenBefore (readAccepted L x) r) then _ else _) =
    (if !(selectBasis L x (L (.seen (Fin.last r)))) then _ else _)
  by_cases h : ψ x = 0
  · simp [circuit_apply, h]
  obtain ⟨hs, ht⟩ := hClean x h
  rw [selectBasis_seen L x hs ht]
  change (if !(seenBefore (readAccepted L x) r) then _ else _) =
    (if !(seenBefore (readAccepted L x) r) then _ else _)
  by_cases hNone : seenBefore (readAccepted L x) r = false
  · have ha := (cvqcPrivate2_seenLast_false L x).mp hNone
    simp only [hNone, Bool.not_false, if_true, circuit_apply, localOperator_action_fallback L ψ x hs ht ha M]
  · have ha : seenBefore (readAccepted L x) r = true := Bool.eq_true_of_not_eq_false hNone
    simp [ha]


/-- The full local effect after selection is the sum over first successes
and the all-rejected fallback branch. No commutation or positivity of the
effect is needed for this exact coherent identity. -/
theorem circuit_effect_split {n r k : ℕ} (L : Layout n r k) (ψ : QState n)
    (hClean : ∀ x, ψ x ≠ 0 → (∀ j, x (L (.seen j)) = false) ∧ (∀ j, x (L (.selected j)) = false))
    (M : Matrix (Qubits k) (Qubits k) ℂ) :
    let out := runLayered (circuit L) ψ
    (∑ y : Qubits n, star (out y) * (embedOp M (outputWire L) *ᵥ out) y) =
      (∑ i : Fin r, ∑ x : Qubits n, if firstAt (readAccepted L x) i.val then
        star (ψ x) * (embedOp M (candidateWire L i) *ᵥ ψ) x else 0) +
      ∑ x : Qubits n, if !(seenBefore (readAccepted L x) r) then
        star (ψ x) * (embedOp M (outputWire L) *ᵥ ψ) x else 0 := by
  dsimp only
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  symm
  refine Fintype.sum_equiv (cvqcPrivate2_selectEquiv L) _ _ (fun x => ?_)
  change (∑ i : Fin r, if firstAt (readAccepted L x) i.val then
      star (ψ x) * (embedOp M (candidateWire L i) *ᵥ ψ) x else 0) +
    (if !(seenBefore (readAccepted L x) r) then star (ψ x) * (embedOp M (outputWire L) *ᵥ ψ) x else 0) =
    star (runLayered (circuit L) ψ (selectBasis L x)) *
      (embedOp M (outputWire L) *ᵥ runLayered (circuit L) ψ) (selectBasis L x)
  rw [circuit_apply]
  by_cases hψ : ψ x = 0
  · simp [hψ]
  obtain ⟨hs, ht⟩ := hClean x hψ
  by_cases hSeen : seenBefore (readAccepted L x) r
  · obtain ⟨i, hi, hFirst⟩ := (firstAt_exists_lt (readAccepted L x) r).mpr hSeen
    let j : Fin r := ⟨i, hi⟩
    have hj : firstAt (readAccepted L x) j.val = true := hFirst
    rw [localOperator_action_first L ψ x hs ht j hj M]
    simp only [hSeen, Bool.not_true, Bool.false_eq_true, if_false, add_zero]
    rw [Finset.sum_eq_single j]
    · simp [hj]
    · intro a _ ha
      have hFalse : firstAt (readAccepted L x) a.val = false := Bool.eq_false_iff.mpr
        (fun h => ha (Fin.ext (firstAt_unique _ h hj)))
      simp [hFalse]
    · simp
  · have hFalse := Bool.eq_false_iff.mpr hSeen
    have hNone := (cvqcPrivate2_seenLast_false L x).mp hFalse
    rw [localOperator_action_fallback L ψ x hs ht hNone M]
    have hFirstFalse (i : Fin r) : firstAt (readAccepted L x) i.val = false := by
      apply Bool.eq_false_iff.mpr
      intro hi
      exact hSeen ((firstAt_exists_lt (readAccepted L x) r).mp ⟨i.val, i.isLt, hi⟩)
    simp [hFalse, hFirstFalse]

end QSampVerif.NativeFirstSuccess

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeTapeTemplate


set_option autoImplicit false

namespace QSampVerif.NativeTapeTemplate

open QAlgorithms QAlgorithms.Complexity

abbrev Template (n : ℕ) := List (Bool ⊕ Fin n)

def literal {n : ℕ} (w : Str) : Template n := w.map Sum.inl

def tapeBits (n : ℕ) : Template n := List.ofFn Sum.inr

def instantiate {n : ℕ} (a : Qubits n) (w : Template n) : Str :=
  w.map (Sum.elim id a)

def pad {n : ℕ} (w : Template n) : Template n := w.flatMap fun b => [Sum.inl true, b]

def tuple {n : ℕ} (w : List (Template n)) : Template n :=
  w.flatMap fun f => pad f ++ [Sum.inl false]

@[simp] theorem instantiate_literal {n : ℕ} (a : Qubits n) (w : Str) :
    instantiate a (literal w) = w := by simp [instantiate, literal, List.map_map, Function.comp_def]

@[simp] theorem instantiate_tapeBits {n : ℕ} (a : Qubits n) :
    instantiate a (tapeBits n) = List.ofFn a := by
  rw [instantiate, tapeBits, List.map_ofFn]
  rfl

@[simp] theorem instantiate_pad {n : ℕ} (a : Qubits n) (w : Template n) :
    instantiate a (pad w) = padEnc (instantiate a w) := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    simp only [instantiate, pad, padEnc, List.flatMap_cons, List.map_cons, List.cons_append]
    exact congrArg (fun tail => true :: Sum.elim id a b :: tail) ih

@[simp] theorem instantiate_tuple {n : ℕ} (a : Qubits n) (w : List (Template n)) :
    instantiate a (tuple w) = tup (w.map (instantiate a)) := by
  induction w with
  | nil => rfl
  | cons f w ih =>
    have h : instantiate a (pad f ++ [Sum.inl false]) = selfDelim (instantiate a f) := by
      simp only [instantiate, List.map_append, List.map_cons, List.map_nil]
      exact congrArg (· ++ [false]) (instantiate_pad a f)
    have hAppend (u v : Template n) : instantiate a (u ++ v) = instantiate a u ++ instantiate a v :=
      List.map_append
    change instantiate a ((pad f ++ [Sum.inl false]) ++ tuple w) =
      selfDelim (instantiate a f) ++ tup (w.map (instantiate a))
    rw [hAppend, h, ih]

def bit {n : ℕ} (w : Template n) (i : ℕ) : Bool ⊕ Fin n :=
  (pad w).getD i (.inl false)

theorem bit_instantiate {n : ℕ} (a : Qubits n) (w : Template n) (i : ℕ) :
    Sum.elim id a (bit w i) = ((padEnc (instantiate a w)).getD i false) := by
  rw [← instantiate_pad]
  unfold bit instantiate
  generalize pad w = l
  induction l generalizing i with
  | nil => cases i <;> rfl
  | cons x l ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i

/-- An arbitrary mixed template of constants and private tape coordinates. -/
structure Layout (m tape slots : ℕ) where
  source : Fin tape ↪ Fin m
  destination : Fin slots ↪ Fin m
  disjoint : ∀ i j, source i ≠ destination j

private def cvqcPrivate3_gatherLayout {m tape slots : ℕ} (L : Layout m tape slots) (w : Template tape) :
    NativeWireGather.Layout m tape slots where
  input := L.source
  output := L.destination
  disjoint := L.disjoint
  route := fun j => match bit w j.val with
    | .inl _ => none
    | .inr i => some i

private def cvqcPrivate3_trueWires {m tape slots : ℕ} (L : Layout m tape slots) (w : Template tape) : List (Fin m) :=
  (List.finRange slots).filterMap fun j =>
    if bit w j.val = .inl true then some (L.destination j) else none

private theorem cvqcPrivate3_trueWires_eq {m tape slots : ℕ} (L : Layout m tape slots) (w : Template tape) :
    cvqcPrivate3_trueWires L w = ((List.finRange slots).filter (fun j => decide (bit w j.val = .inl true))).map L.destination := by
  unfold cvqcPrivate3_trueWires
  generalize List.finRange slots = all
  induction all with
  | nil => rfl
  | cons j all ih =>
    by_cases h : bit w j.val = .inl true <;> simp [h, ih]

/-- Render the runtime input by CNOT gathering and fixed literal X gates. -/
def circuit {m tape slots : ℕ} (L : Layout m tape slots) (w : Template tape) : Layered m :=
  NativeWireGather.circuit (cvqcPrivate3_gatherLayout L w) ++ singletonLayers [(cvqcPrivate3_trueWires L w).map Instr.x]

private theorem cvqcPrivate3_xorWord_basis {m : ℕ} (w : List (Fin m)) (hw : w.Nodup) (x : Qubits m) :
    runLayer (w.map Instr.x) (basisAmplitudes x) =
      basisAmplitudes (fun j => xor (x j) (decide (j ∈ w))) := by
  rw [xWord_run w hw]
  let flip (a : Qubits m) : Qubits m := fun j => xor (a j) (decide (j ∈ w))
  have hFlip (y : Qubits m) : flip (flip y) = y := by
    funext j
    change xor (xor (y j) (decide (j ∈ w))) (decide (j ∈ w)) = y j
    cases y j <;> cases decide (j ∈ w) <;> rfl
  funext y
  have he : flip y = x ↔ y = flip x :=
    ⟨fun h => by rw [← h, hFlip], fun h => by rw [h, hFlip]⟩
  change (if flip y = x then (1 : ℂ) else 0) = (if y = flip x then 1 else 0)
  simp only [he]

/-- On clean destinations the physical word writes the actual padded string,
and acts as the identity everywhere outside those destinations. -/
theorem circuit_basis {m tape slots : ℕ} (L : Layout m tape slots) (w : Template tape)
    (x : Qubits m) (hZero : ∀ j, x (L.destination j) = false) :
    runLayered (circuit L w) (basisAmplitudes x) =
      basisAmplitudes (Steane.replaceBits L.destination x
        (fun j => (padEnc (instantiate (x ∘ L.source) w)).getD j.val false)) := by
  let G := cvqcPrivate3_gatherLayout L w
  let c := cvqcPrivate3_trueWires L w
  have hc : c.Nodup := by
    rw [show c = _ from cvqcPrivate3_trueWires_eq L w]
    exact ((List.nodup_finRange slots).filter _).map L.destination.injective
  have hRun {d : ℕ} (u v : Layered d) (ψ : QState d) :
      runLayered (u ++ v) ψ = runLayered v (runLayered u ψ) := List.foldl_append
  rw [circuit, hRun, NativeWireGather.run_basis, singletonLayers_run]
  change runLayer (c.map Instr.x) (basisAmplitudes (NativeWireGather.gatherBasis G x)) = _
  rw [cvqcPrivate3_xorWord_basis c hc]
  congr 1
  funext j
  by_cases h : j ∈ Set.range L.destination
  · obtain ⟨i, rfl⟩ := h
    have hw : (L.destination i ∈ c) ↔ bit w i.val = .inl true := by
      simp only [c, cvqcPrivate3_trueWires_eq, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
        decide_eq_true_eq]
      constructor
      · rintro ⟨k, hk, he⟩
        exact (L.destination.injective he) ▸ hk
      · intro hi
        exact ⟨i, hi, rfl⟩
    rw [Steane.replaceBits_inside, ← bit_instantiate]
    change xor (NativeWireGather.gatherBasis G x (G.output i)) (decide (L.destination i ∈ c)) =
      Sum.elim id (x ∘ L.source) (bit w i.val)
    simp only [NativeWireGather.gatherBasis_output, show x (G.output i) = false from hZero i, Bool.false_xor, hw]
    cases hBit : bit w i.val with
    | inl b => cases b <;> simp [G, cvqcPrivate3_gatherLayout, hBit, NativeWireGather.gathered]
    | inr k => simp [G, cvqcPrivate3_gatherLayout, hBit, NativeWireGather.gathered]
  · have hNot : j ∉ c := by
      rw [show c = _ from cvqcPrivate3_trueWires_eq L w]
      rintro hj
      obtain ⟨i, _, he⟩ := List.mem_map.mp hj
      exact h ⟨i, he⟩
    rw [Steane.replaceBits_outside L.destination _ _ _ h,
      NativeWireGather.gatherBasis_outside G _ j h]
    simp [hNot]

theorem circuit_numInstr_le {m tape slots : ℕ} (L : Layout m tape slots) (w : Template tape) :
    numInstr (circuit L w) ≤ 2 * slots := by
  have hA := NativeWireGather.circuit_numInstr_le (cvqcPrivate3_gatherLayout L w)
  have hB : (cvqcPrivate3_trueWires L w).length ≤ slots := by
    rw [cvqcPrivate3_trueWires_eq, List.length_map]
    exact (List.length_filter_le _ _).trans_eq List.length_finRange
  have hAppend {d : ℕ} (c e : Layered d) : numInstr (c ++ e) = numInstr c + numInstr e := by
    simp [numInstr]
  have hX : numInstr (singletonLayers [(cvqcPrivate3_trueWires L w).map Instr.x]) = (cvqcPrivate3_trueWires L w).length := by
    rw [singletonLayers_numInstr]
    simp [numInstr]
  rw [circuit, hAppend, hX]
  omega

theorem circuit_valid {m tape slots : ℕ} (L : Layout m tape slots) (w : Template tape) :
    ∀ l ∈ circuit L w, LayerOk l := by
  intro l hl
  rcases List.mem_append.mp hl with h | h
  · exact NativeWireGather.circuit_valid _ _ h
  · exact singletonLayers_layerOk _ _ h

end QSampVerif.NativeTapeTemplate

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeTapeProgram


set_option autoImplicit false

namespace QSampVerif.NativeTapeTemplate

open QAlgorithms QAlgorithms.Complexity Turing
open BoundedStackExecution E261Clock
open scoped Classical

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

/-- A read-only private tape and a clean workspace for a reversible bounded
classical machine. Other quantum or classical registers may be interleaved. -/
structure ProgramLayout (m tape work : ℕ) where
  source : Fin tape ↪ Fin m
  work : Fin work ↪ Fin m
  disjoint : ∀ i j, source i ≠ work j

variable {m tape : ℕ} {f : Str → Str}
variable (M : TM2ComputableInPolyTime (id : Str → Str) id f)
variable [∀ k, Fintype (M.tm.Γ k)]

private noncomputable def cvqcPrivate4_inputLayout (cap t : ℕ) (L : ProgramLayout m tape (Padded.width M.toTM2ComputableAux cap t)) :
    Layout m tape (2 * cap) where
  source := L.source
  destination := (Padded.inputWire M.toTM2ComputableAux cap t).trans L.work
  disjoint := fun i j => L.disjoint i (Padded.inputWire M.toTM2ComputableAux cap t j)

/-- Compile one actual polynomial-time program on a symbolic private input.
The output and all classical workspace are retained in the declared range. -/
noncomputable def programCircuit (cap t : ℕ) (L : ProgramLayout m tape (Padded.width M.toTM2ComputableAux cap t))
    (w : Template tape) : Layered m :=
  circuit (cvqcPrivate4_inputLayout M cap t L) w ++
    Steane.embedCircuit L.work (Padded.circuit M.toTM2ComputableAux cap t)

/-- All executions with the same instantiated input word produce identical
classical workspace, regardless of their preserved spectator wires. -/
theorem programCircuit_basis_family (cap t : ℕ) (L : ProgramLayout m tape (Padded.width M.toTM2ComputableAux cap t))
    (w : Template tape) (msg : Str) (hLength : msg.length = w.length)
    (hTime : M.time.eval w.length ≤ t) (hCap : w.length + t * pushMax M.tm.m ≤ cap) :
    ∃ z, z ∘ Padded.outputWire M.toTM2ComputableAux cap t = paddedBank cap (f msg) ∧
      ∀ x : Qubits m, (∀ j, x (L.work j) = false) → instantiate (x ∘ L.source) w = msg →
      runLayered (programCircuit M cap t L w) (basisAmplitudes x) =
        basisAmplitudes (Steane.replaceBits L.work x z) := by
  obtain ⟨z, hz, hOutput⟩ := Padded.circuit_padded_correct M msg t cap
    (by rwa [hLength]) (by rwa [hLength])
  refine ⟨z, hOutput, ?_⟩
  intro x hZero hMsg
  let A := M.toTM2ComputableAux
  let input := Padded.inputWire A cap t
  let I := cvqcPrivate4_inputLayout M cap t L
  let ready := Steane.replaceBits I.destination x (paddedBank cap msg)
  have hInput : runLayered (circuit I w) (basisAmplitudes x) = basisAmplitudes ready := by
    have h := circuit_basis I w x (fun j => hZero (input j))
    change runLayered (circuit I w) (basisAmplitudes x) =
      basisAmplitudes (Steane.replaceBits I.destination x (paddedBank cap (instantiate (x ∘ L.source) w))) at h
    rw [hMsg] at h
    exact h
  have hRead : ready ∘ L.work = Padded.initialBasis A cap t msg := by
    funext j
    by_cases hin : j ∈ Set.range input
    · obtain ⟨i, rfl⟩ := hin
      exact (Steane.replaceBits_inside I.destination x (paddedBank cap msg) i).trans
        (Steane.replaceBits_inside input (fun _ => false) (paddedBank cap msg) i).symm
    · have hWork : L.work j ∉ Set.range I.destination := by
        rintro ⟨i, he⟩
        exact hin ⟨i, L.work.injective he⟩
      exact (Steane.replaceBits_outside I.destination x (paddedBank cap msg) (L.work j) hWork).trans
        ((hZero j).trans
          (Steane.replaceBits_outside input (fun _ => false) (paddedBank cap msg) j hin).symm)
  have hAppend {n : ℕ} (a b : Layered n) (ψ : QState n) :
      runLayered (a ++ b) ψ = runLayered b (runLayered a ψ) := List.foldl_append
  rw [programCircuit, hAppend, hInput]
  have hResult := Steane.runEmbedded_basis L.work _ ready z (by rwa [hRead])
  apply hResult.trans
  apply congrArg basisAmplitudes
  funext j
  by_cases hj : j ∈ Set.range L.work
  · obtain ⟨i, rfl⟩ := hj
    rw [Steane.replaceBits_inside, Steane.replaceBits_inside]
  · have hOff : j ∉ Set.range I.destination := fun ⟨a, he⟩ => hj ⟨input a, he⟩
    rw [Steane.replaceBits_outside _ _ _ _ hj, Steane.replaceBits_outside _ _ _ _ hj]
    exact Steane.replaceBits_outside I.destination x (paddedBank cap msg) j hOff

theorem programCircuit_basis (cap t : ℕ) (L : ProgramLayout m tape (Padded.width M.toTM2ComputableAux cap t))
    (w : Template tape) (x : Qubits m) (hZero : ∀ j, x (L.work j) = false)
    (hTime : M.time.eval w.length ≤ t)
    (hCap : w.length + t * pushMax M.tm.m ≤ cap) :
    ∃ z, runLayered (programCircuit M cap t L w) (basisAmplitudes x) =
      basisAmplitudes (Steane.replaceBits L.work x z) ∧
      z ∘ Padded.outputWire M.toTM2ComputableAux cap t = paddedBank cap (f (instantiate (x ∘ L.source) w)) := by
  let msg := instantiate (x ∘ L.source) w
  have hLength : msg.length = w.length := List.length_map _
  obtain ⟨z, hOut, hRun⟩ := programCircuit_basis_family M cap t L w msg hLength hTime hCap
  exact ⟨z, hRun x hZero rfl, hOut⟩

theorem programCircuit_valid (cap t : ℕ) (L : ProgramLayout m tape (Padded.width M.toTM2ComputableAux cap t))
    (w : Template tape) : ∀ l ∈ programCircuit M cap t L w, LayerOk l := by
  intro l hl
  rcases List.mem_append.mp hl with h | h
  · exact circuit_valid _ _ _ h
  · exact NativeRoutedLookup.embedCircuit_valid _ _ (Padded.circuit_valid _ _ _) _ h

set_option maxHeartbeats 800000 in
theorem programCircuit_numInstr_le (cap t : ℕ) (L : ProgramLayout m tape (Padded.width M.toTM2ComputableAux cap t))
    (w : Template tape) :
    numInstr (programCircuit M cap t L w) ≤ 4 * cap + numInstr (Padded.circuit M.toTM2ComputableAux cap t) := by
  have h := circuit_numInstr_le (cvqcPrivate4_inputLayout M cap t L) w
  have hAppend {n : ℕ} (a b : Layered n) : numInstr (a ++ b) = numInstr a + numInstr b := by simp [numInstr]
  rw [programCircuit, hAppend, NativeRoutedLookup.embedCircuit_numInstr]
  omega

end QSampVerif.NativeTapeTemplate

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeIndependentPrefixes


set_option autoImplicit false

namespace QSampVerif.NativeIndependentPrefixes

open QAlgorithms QAlgorithms.Complexity
open scoped BigOperators Classical Matrix

/-- A prefix trial's retained quantum payload and Boolean event flag reside in its
local register. Other wires of that register keep all remembered prefix data. -/
structure Layout (n trials payload localWidth : ℕ) where
  selection : NativeFirstSuccess.Layout n trials payload
  trial : Fin trials × Fin localWidth ↪ Fin n
  payloadWire : Fin payload ↪ Fin localWidth
  eventWire : Fin localWidth
  payload_eq : ∀ i j, trial (i, payloadWire j) = selection (.candidate i j)
  event_eq : ∀ i, trial (i, eventWire) = selection (.accept i)
  offOutput : ∀ i j a, trial (i, j) ≠ selection (.output a)
  offSeen : ∀ i j a, trial (i, j) ≠ selection (.seen a)
  offSelected : ∀ i j a, trial (i, j) ≠ selection (.selected a)

/-- Space for independent full trial registers, one fallback payload, and
the two first-success marker banks. -/
def width (trials payload localWidth : ℕ) : ℕ :=
  trials * localWidth + (payload + ((trials + 1) + trials))

private abbrev cvqcPrivate5_Banks (r k d : ℕ) :=
  (Fin r × Fin d) ⊕ (Fin k ⊕ (Fin (r + 1) ⊕ Fin r))

private def cvqcPrivate5_packing (r k d : ℕ) : cvqcPrivate5_Banks r k d ≃ Fin (width r k d) :=
  let markers : Fin (r + 1) ⊕ Fin r ≃ Fin ((r + 1) + r) := finSumFinEquiv
  let tail := (Equiv.sumCongr (Equiv.refl (Fin k)) markers).trans finSumFinEquiv
  (Equiv.sumCongr finProdFinEquiv tail).trans finSumFinEquiv

private def cvqcPrivate5_selectorTag {r k d : ℕ} (payload : Fin k ↪ Fin d) (event : Fin d) :
    NativeFirstSuccess.Wire r k → cvqcPrivate5_Banks r k d
  | .accept i => .inl (i, event)
  | .candidate i j => .inl (i, payload j)
  | .output j => .inr (.inl j)
  | .seen j => .inr (.inr (.inl j))
  | .selected j => .inr (.inr (.inr j))

private theorem cvqcPrivate5_selectorTag_injective {r k d : ℕ} (payload : Fin k ↪ Fin d) (event : Fin d)
    (hSep : ∀ j, payload j ≠ event) : Function.Injective (cvqcPrivate5_selectorTag (r := r) payload event) := by
  have hReverse (j) : event ≠ payload j := (hSep j).symm
  intro a b h
  cases a <;> cases b <;> simp_all [cvqcPrivate5_selectorTag]

/-- Place any native trial with specified payload wires and one distinct event
flag in the concrete independent-copy register. -/
def onBanks {k d : ℕ} (r : ℕ) (payload : Fin k ↪ Fin d) (event : Fin d)
    (hSep : ∀ j, payload j ≠ event) : Layout (width r k d) r k d where
  selection := ⟨fun x => cvqcPrivate5_packing r k d (cvqcPrivate5_selectorTag payload event x),
    fun _ _ h => cvqcPrivate5_selectorTag_injective payload event hSep ((cvqcPrivate5_packing r k d).injective h)⟩
  trial := ⟨fun x => cvqcPrivate5_packing r k d (.inl x), fun _ _ h => Sum.inl.inj ((cvqcPrivate5_packing r k d).injective h)⟩
  payloadWire := payload
  eventWire := event
  payload_eq _ _ := rfl
  event_eq _ := rfl
  offOutput i j a h := by
    have he := (cvqcPrivate5_packing r k d).injective h
    change (Sum.inl (i, j) : cvqcPrivate5_Banks r k d) = .inr (.inl a) at he
    cases he
  offSeen i j a h := by
    have he := (cvqcPrivate5_packing r k d).injective h
    change (Sum.inl (i, j) : cvqcPrivate5_Banks r k d) = .inr (.inr (.inl a)) at he
    cases he
  offSelected i j a h := by
    have he := (cvqcPrivate5_packing r k d).injective h
    change (Sum.inl (i, j) : cvqcPrivate5_Banks r k d) = .inr (.inr (.inr a)) at he
    cases he

def trialWire {n r k d : ℕ} (L : Layout n r k d) (i : Fin r) : Fin d ↪ Fin n :=
  ⟨fun j => L.trial (i, j), fun _ _ h => congrArg Prod.snd (L.trial.injective h)⟩

abbrev fallbackWire {n r k d : ℕ} (L : Layout n r k d) : Fin k ↪ Fin n :=
  NativeFirstSuccess.outputWire L.selection

private def cvqcPrivate5_onTrialOrFallback {n r k d : ℕ} (L : Layout n r k d) (a : Fin n) : Prop :=
  (∃ j, fallbackWire L j = a) ∨ ∃ i j, trialWire L i j = a

/-- All tracks not belonging to a trial or the fallback bank start at zero. -/
def Clean {n r k d : ℕ} (L : Layout n r k d) (x : Qubits n) : Prop :=
  ∀ j, ¬cvqcPrivate5_onTrialOrFallback L j → x j = false

/-- The prefix-copy register is a tensor product of the individual trial states,
with disjoint retained classical records and a fresh zero fallback. -/
noncomputable def productState {n r k d : ℕ} (L : Layout n r k d) (states : Fin r → QState d) : QState n :=
  fun x => if Clean L x then zeroState k (x ∘ fallbackWire L) * ∏ i, states i (x ∘ trialWire L i) else 0

private theorem cvqcPrivate5_outsideSeen {n r k d : ℕ} (L : Layout n r k d) (a : Fin (r + 1)) :
    ¬cvqcPrivate5_onTrialOrFallback L (L.selection (.seen a)) := by
  rintro (⟨j, hj⟩ | ⟨i, j, hj⟩)
  · have he : L.selection (.output j) = L.selection (.seen a) := hj
    cases L.selection.injective he
  · exact L.offSeen i j a hj

private theorem cvqcPrivate5_outsideSelected {n r k d : ℕ} (L : Layout n r k d) (a : Fin r) :
    ¬cvqcPrivate5_onTrialOrFallback L (L.selection (.selected a)) := by
  rintro (⟨j, hj⟩ | ⟨i, j, hj⟩)
  · have he : L.selection (.output j) = L.selection (.selected a) := hj
    cases L.selection.injective he
  · exact L.offSelected i j a hj

theorem productState_markers {n r k d : ℕ} (L : Layout n r k d) (states : Fin r → QState d)
    (x : Qubits n) (hx : productState L states x ≠ 0) :
    (∀ j, x (L.selection (.seen j)) = false) ∧ (∀ j, x (L.selection (.selected j)) = false) := by
  have hClean : Clean L x := by
    by_contra h
    exact hx (if_neg h)
  exact ⟨fun a => hClean _ (cvqcPrivate5_outsideSeen L a), fun a => hClean _ (cvqcPrivate5_outsideSelected L a)⟩

theorem productState_zero {n r k d : ℕ} (L : Layout n r k d) :
    productState L (fun _ => zeroState d) = zeroState n := by
  funext x
  by_cases h : x = (fun _ => false)
  · subst x
    have hClean : Clean L (fun _ => false) := fun _ _ => rfl
    simp [productState, zeroState, hClean, Function.comp_def]
  · have hVar : (∀ i, x ∘ trialWire L i = (fun _ => false)) →
        x ∘ fallbackWire L = (fun _ => false) → Clean L x → False := by
      intro hTrial hFallback hClean
      apply h
      funext j
      by_cases hj : cvqcPrivate5_onTrialOrFallback L j
      · rcases hj with ⟨a, rfl⟩ | ⟨i, a, rfl⟩
        · exact congrFun hFallback a
        · exact congrFun (hTrial i) a
      · exact hClean _ hj
    by_cases hc : Clean L x
    · by_cases hf : x ∘ fallbackWire L = (fun _ => false)
      · have ht : ∃ i, x ∘ trialWire L i ≠ (fun _ => false) := by
          by_contra hn
          push Not at hn
          exact hVar hn hf hc
        obtain ⟨i, hi⟩ := ht
        have hProd : (∏ a, zeroState d (x ∘ trialWire L a)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
        rw [productState, if_pos hc, hProd, mul_zero, zeroState, if_neg h]
      · simp [productState, zeroState, h, hc, hf]
    · simp [productState, zeroState, h, hc]

private theorem cvqcPrivate5_replaceTrial_fallback {n r k d : ℕ} (L : Layout n r k d) (x : Qubits n)
    (i : Fin r) (v : Qubits d) :
    Steane.replaceBits (trialWire L i) x v ∘ fallbackWire L = x ∘ fallbackWire L := by
  funext j
  exact Steane.replaceBits_outside _ _ _ _
    (fun ⟨a, ha⟩ => L.offOutput i a j ha)

private theorem cvqcPrivate5_replaceTrial_other {n r k d : ℕ} (L : Layout n r k d) (x : Qubits n)
    (i j : Fin r) (hji : j ≠ i) (v : Qubits d) :
    Steane.replaceBits (trialWire L i) x v ∘ trialWire L j = x ∘ trialWire L j := by
  funext a
  apply Steane.replaceBits_outside
  rintro ⟨b, hb⟩
  change L.trial (i, b) = L.trial (j, a) at hb
  exact hji (congrArg Prod.fst (L.trial.injective hb)).symm

private theorem cvqcPrivate5_replaceTrial_clean {n r k d : ℕ} (L : Layout n r k d) (x : Qubits n)
    (i : Fin r) (v : Qubits d) :
    Clean L (Steane.replaceBits (trialWire L i) x v) ↔ Clean L x := by
  have hout (j : Fin n) (hj : ¬cvqcPrivate5_onTrialOrFallback L j) :
      Steane.replaceBits (trialWire L i) x v j = x j :=
    Steane.replaceBits_outside _ _ _ _ (fun ⟨a, ha⟩ => hj (.inr ⟨i, a, ha⟩))
  exact ⟨fun h j hj => (hout j hj).symm.trans (h j hj), fun h j hj => (hout j hj).trans (h j hj)⟩

private theorem cvqcPrivate5_productState_fiber {n r k d : ℕ} (L : Layout n r k d) (states : Fin r → QState d)
    (x : Qubits n) (i : Fin r) (v : Qubits d) :
    productState L states (Steane.replaceBits (trialWire L i) x v) =
      if Clean L x then
        (zeroState k (x ∘ fallbackWire L) * ∏ j ∈ Finset.univ.erase i, states j (x ∘ trialWire L j)) * states i v
      else 0 := by
  simp only [productState, cvqcPrivate5_replaceTrial_clean, cvqcPrivate5_replaceTrial_fallback]
  split
  · rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    have hSelf : Steane.replaceBits (trialWire L i) x v ∘ trialWire L i = v :=
      funext (Steane.replaceBits_inside _ _ _)
    have hOther :
        (∏ j ∈ Finset.univ.erase i, states j (Steane.replaceBits (trialWire L i) x v ∘ trialWire L j)) =
        ∏ j ∈ Finset.univ.erase i, states j (x ∘ trialWire L j) := by
      apply Finset.prod_congr rfl
      intro j hj
      rw [cvqcPrivate5_replaceTrial_other L x i j (Finset.mem_erase.mp hj).1 v]
    rw [hSelf, hOther]
    ring
  · rfl

/-- Running an embedded prefix circuit changes only the selected factor of
the product, for arbitrary pure input states on all the independent copies. -/
theorem run_trial {n r k d : ℕ} (L : Layout n r k d) (states : Fin r → QState d)
    (i : Fin r) (program : Layered d) :
    runLayered (Steane.embedCircuit (trialWire L i) program) (productState L states) =
      productState L (Function.update states i (runLayered program (states i))) := by
  funext x
  rw [Steane.runEmbedded_apply]
  have hProd :
      (∏ j ∈ Finset.univ.erase i, Function.update states i (runLayered program (states i)) j
        (x ∘ trialWire L j)) =
      ∏ j ∈ Finset.univ.erase i, states j (x ∘ trialWire L j) := by
    apply Finset.prod_congr rfl
    intro j hj
    rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  have hExpected :
      productState L (Function.update states i (runLayered program (states i))) x =
        if Clean L x then (zeroState k (x ∘ fallbackWire L) *
          ∏ j ∈ Finset.univ.erase i, states j (x ∘ trialWire L j)) *
          (runLayered program (states i)) (x ∘ trialWire L i) else 0 := by
    unfold productState
    split
    · rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self, hProd]
      ring
    · rfl
  rw [hExpected]
  by_cases hx : Clean L x
  · let a := zeroState k (x ∘ fallbackWire L) * ∏ j ∈ Finset.univ.erase i, states j (x ∘ trialWire L j)
    have hf : (fun v => productState L states (Steane.replaceBits (trialWire L i) x v)) = a • states i := by
      funext v
      exact (cvqcPrivate5_productState_fiber L states x i v).trans (if_pos hx)
    have hScale : runLayered program (a • states i) = a • runLayered program (states i) := by
      rw [← nativeCircuitLinear_apply program (a • states i), map_smul, nativeCircuitLinear_apply]
    rw [hf, hScale, if_pos hx]
    rfl
  · have hf : (fun v => productState L states (Steane.replaceBits (trialWire L i) x v)) = 0 := by
      funext v
      exact (cvqcPrivate5_productState_fiber L states x i v).trans (if_neg hx)
    rw [hf, if_neg hx]
    exact congrFun (Steane.runLayered_zero program) _


private theorem cvqcPrivate5_layered_append {n : ℕ} (a b : Layered n) (ψ : QState n) :
    runLayered (a ++ b) ψ = runLayered b (runLayered a ψ) := List.foldl_append ..

private def cvqcPrivate5_copiesFor {n r k d : ℕ} (L : Layout n r k d) (program : Layered d)
    (active : List (Fin r)) : Layered n :=
  active.flatMap fun i => Steane.embedCircuit (trialWire L i) program

private theorem cvqcPrivate5_copiesFor_run {n r k d : ℕ} (L : Layout n r k d) (program : Layered d)
    (active : List (Fin r)) (hDistinct : active.Nodup) (states : Fin r → QState d) :
    runLayered (cvqcPrivate5_copiesFor L program active) (productState L states) =
      productState L (fun i => if i ∈ active then runLayered program (states i) else states i) := by
  induction active generalizing states with
  | nil => simp [cvqcPrivate5_copiesFor, runLayered]
  | cons a active ih =>
    change runLayered (Steane.embedCircuit (trialWire L a) program ++ cvqcPrivate5_copiesFor L program active)
      (productState L states) = _
    rw [cvqcPrivate5_layered_append, run_trial, ih (List.nodup_cons.mp hDistinct).2]
    apply congrArg (productState L)
    funext i
    by_cases h : i = a
    · subst i
      simp [(List.nodup_cons.mp hDistinct).1]
    · simp [h]

/-- Prepare each independent trial in its own register and select the first
accepted payload, or keep the fresh fallback if no trial accepts. -/
def circuit {n r k d : ℕ} (L : Layout n r k d) (program : Layered d) : Layered n :=
  singletonLayers (cvqcPrivate5_copiesFor L program (List.finRange r) ++ NativeFirstSuccess.circuit L.selection)

theorem circuit_run {n r k d : ℕ} (L : Layout n r k d) (program : Layered d) :
    runLayered (circuit L program) (zeroState n) =
      runLayered (NativeFirstSuccess.circuit L.selection)
        (productState L (fun _ => runLayered program (zeroState d))) := by
  rw [circuit, singletonLayers_run, cvqcPrivate5_layered_append, ← productState_zero L,
    cvqcPrivate5_copiesFor_run L program _ (List.nodup_finRange _)]
  simp only [List.mem_finRange, if_true]

private theorem cvqcPrivate5_numInstr_append {n : ℕ} (a b : Layered n) :
    numInstr (a ++ b) = numInstr a + numInstr b := by
  simp [numInstr]

private theorem cvqcPrivate5_copiesFor_numInstr {n r k d : ℕ} (L : Layout n r k d) (program : Layered d)
    (active : List (Fin r)) : numInstr (cvqcPrivate5_copiesFor L program active) = active.length * numInstr program := by
  induction active with
  | nil => simp [cvqcPrivate5_copiesFor, numInstr]
  | cons i active ih =>
    change numInstr (Steane.embedCircuit (trialWire L i) program ++ cvqcPrivate5_copiesFor L program active) = _
    rw [cvqcPrivate5_numInstr_append, NativeRoutedLookup.embedCircuit_numInstr, ih, List.length_cons, Nat.succ_mul]
    exact Nat.add_comm _ _

theorem circuit_numInstr {n r k d : ℕ} (L : Layout n r k d) (program : Layered d) :
    numInstr (circuit L program) = r * (numInstr program + 78 + k * 39) := by
  rw [circuit, singletonLayers_numInstr, cvqcPrivate5_numInstr_append, cvqcPrivate5_copiesFor_numInstr, List.length_finRange,
    NativeFirstSuccess.circuit_numInstr]
  ring

theorem circuit_valid {n r k d : ℕ} (L : Layout n r k d) (program : Layered d) :
    ∀ l ∈ circuit L program, LayerOk l :=
  singletonLayers_layerOk _


private theorem cvqcPrivate5_replace_nested {n d k : ℕ} (outer : Fin d ↪ Fin n) (inner : Fin k ↪ Fin d)
    (x : Qubits n) (v : Qubits k) :
    Steane.replaceBits (inner.trans outer) x v =
      Steane.replaceBits outer x (Steane.replaceBits inner (x ∘ outer) v) := by
  funext j
  by_cases hj : ∃ a, outer a = j
  · obtain ⟨a, rfl⟩ := hj
    rw [Steane.replaceBits_inside]
    by_cases ha : ∃ b, inner b = a
    · obtain ⟨b, rfl⟩ := ha
      exact (Steane.replaceBits_inside (inner.trans outer) x v b).trans
        (Steane.replaceBits_inside inner _ v b).symm
    · rw [Steane.replaceBits_outside _ _ _ _ (fun ⟨b, hb⟩ => ha ⟨b, outer.injective hb⟩),
        Steane.replaceBits_outside _ _ _ _ ha]
      rfl
  · rw [Steane.replaceBits_outside _ _ _ _ hj,
      Steane.replaceBits_outside _ _ _ _ (fun ⟨b, hb⟩ => hj ⟨inner b, hb⟩)]

/-- A matrix effect on one trial's payload sees exactly that copy's native
state, with the other amplitudes acting as an independent scalar. -/
theorem productState_candidate_action {n r k d : ℕ} (L : Layout n r k d) (states : Fin r → QState d)
    (i : Fin r) (x : Qubits n) (M : Matrix (Qubits k) (Qubits k) ℂ) :
    (embedOp M (NativeFirstSuccess.candidateWire L.selection i) *ᵥ productState L states) x =
      if Clean L x then
        (zeroState k (x ∘ fallbackWire L) * ∏ j ∈ Finset.univ.erase i, states j (x ∘ trialWire L j)) *
        (embedOp M L.payloadWire *ᵥ states i) (x ∘ trialWire L i)
      else 0 := by
  have hCandidate : NativeFirstSuccess.candidateWire L.selection i = L.payloadWire.trans (trialWire L i) := by
    ext j
    exact congrArg Fin.val (L.payload_eq i j).symm
  rw [hCandidate, NativeFirstSuccess.embedOp_mulVec_fiber]
  simp only [cvqcPrivate5_replace_nested, cvqcPrivate5_productState_fiber]
  by_cases hClean : Clean L x
  · simp only [if_pos hClean, NativeFirstSuccess.embedOp_mulVec_fiber]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    change M ((x ∘ trialWire L i) ∘ L.payloadWire) j * _ = _
    ring
  · simp [hClean]

/-- The fresh fallback has its original local state when an effect is applied,
regardless of the compiled trial amplitudes. -/
theorem productState_fallback_action {n r k d : ℕ} (L : Layout n r k d) (states : Fin r → QState d)
    (x : Qubits n) (M : Matrix (Qubits k) (Qubits k) ℂ) :
    (embedOp M (fallbackWire L) *ᵥ productState L states) x =
      if Clean L x then
        (∏ i, states i (x ∘ trialWire L i)) * (M *ᵥ zeroState k) (x ∘ fallbackWire L)
      else 0 := by
  have hf (v : Qubits k) : Steane.replaceBits (fallbackWire L) x v ∘ fallbackWire L = v :=
    funext (Steane.replaceBits_inside _ _ _)
  have hp (v : Qubits k) (i : Fin r) :
      Steane.replaceBits (fallbackWire L) x v ∘ trialWire L i = x ∘ trialWire L i := by
    funext j
    exact Steane.replaceBits_outside _ _ _ _
      (fun ⟨a, ha⟩ => L.offOutput i j a ha.symm)
  have hc (v : Qubits k) : Clean L (Steane.replaceBits (fallbackWire L) x v) ↔ Clean L x := by
    have ho (j : Fin n) (hj : ¬cvqcPrivate5_onTrialOrFallback L j) :
        Steane.replaceBits (fallbackWire L) x v j = x j :=
      Steane.replaceBits_outside _ _ _ _ (fun ⟨a, ha⟩ => hj (.inl ⟨a, ha⟩))
    exact ⟨fun h j hj => (ho j hj).symm.trans (h j hj), fun h j hj => (ho j hj).trans (h j hj)⟩
  rw [NativeFirstSuccess.embedOp_mulVec_fiber]
  simp only [productState, hf, hp, hc]
  by_cases hClean : Clean L x
  · simp only [if_pos hClean, Matrix.mulVec, dotProduct]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun v _ => by ring)
  · simp [hClean]


private def cvqcPrivate5_assemble {r k d : ℕ} (fallback : Qubits k) (copies : Fin r → Qubits d) :
    Qubits (width r k d) :=
  (Sum.elim (fun a => copies a.1 a.2) (Sum.elim fallback (fun _ => false))) ∘ (cvqcPrivate5_packing r k d).symm

private theorem cvqcPrivate5_assemble_trial {r k d : ℕ} (payload : Fin k ↪ Fin d) (event : Fin d)
    (hSep : ∀ j, payload j ≠ event) (fallback : Qubits k) (copies : Fin r → Qubits d) (i : Fin r) :
    cvqcPrivate5_assemble fallback copies ∘ trialWire (onBanks r payload event hSep) i = copies i := by
  funext j
  change cvqcPrivate5_assemble fallback copies (cvqcPrivate5_packing r k d (.inl (i, j))) = copies i j
  simp [cvqcPrivate5_assemble]

private theorem cvqcPrivate5_assemble_fallback {r k d : ℕ} (payload : Fin k ↪ Fin d) (event : Fin d)
    (hSep : ∀ j, payload j ≠ event) (fallback : Qubits k) (copies : Fin r → Qubits d) :
    cvqcPrivate5_assemble fallback copies ∘ fallbackWire (onBanks r payload event hSep) = fallback := by
  funext j
  change cvqcPrivate5_assemble fallback copies (cvqcPrivate5_packing r k d (.inr (.inl j))) = fallback j
  simp [cvqcPrivate5_assemble]

private theorem cvqcPrivate5_assemble_clean {r k d : ℕ} (payload : Fin k ↪ Fin d) (event : Fin d)
    (hSep : ∀ j, payload j ≠ event) (fallback : Qubits k) (copies : Fin r → Qubits d) :
    Clean (onBanks r payload event hSep) (cvqcPrivate5_assemble fallback copies) := by
  intro j hj
  obtain ⟨a, rfl⟩ := (cvqcPrivate5_packing r k d).surjective j
  rcases a with ⟨i, j⟩ | (j | j)
  · exact (hj (.inr ⟨i, j, rfl⟩)).elim
  · exact (hj (.inl ⟨j, rfl⟩)).elim
  · simp [cvqcPrivate5_assemble]

private theorem cvqcPrivate5_assemble_of_clean {r k d : ℕ} (payload : Fin k ↪ Fin d) (event : Fin d)
    (hSep : ∀ j, payload j ≠ event) (x : Qubits (width r k d)) (hClean : Clean (onBanks r payload event hSep) x) :
    let L := onBanks r payload event hSep
    cvqcPrivate5_assemble (x ∘ fallbackWire L) (fun i => x ∘ trialWire L i) = x := by
  let L := onBanks r payload event hSep
  change cvqcPrivate5_assemble (x ∘ fallbackWire L) (fun i => x ∘ trialWire L i) = x
  funext j
  obtain ⟨a, rfl⟩ := (cvqcPrivate5_packing r k d).surjective j
  rcases a with ⟨i, j⟩ | (j | (j | j))
  · exact congrFun (cvqcPrivate5_assemble_trial payload event hSep _ _ i) j
  · exact congrFun (cvqcPrivate5_assemble_fallback payload event hSep _ _) j
  · have hx : x (cvqcPrivate5_packing r k d (.inr (.inr (.inl j)))) = false := hClean _ (cvqcPrivate5_outsideSeen L j)
    simp [cvqcPrivate5_assemble, hx]
  · have hx : x (cvqcPrivate5_packing r k d (.inr (.inr (.inr j)))) = false := hClean _ (cvqcPrivate5_outsideSelected L j)
    simp [cvqcPrivate5_assemble, hx]

private theorem cvqcPrivate5_sum_clean_onBanks {A : Type*} [AddCommMonoid A] {r k d : ℕ}
    (payload : Fin k ↪ Fin d) (event : Fin d) (hSep : ∀ j, payload j ≠ event)
    (f : Qubits (width r k d) → A) :
    (∑ x, if Clean (onBanks r payload event hSep) x then f x else 0) =
      ∑ u : Qubits k × (Fin r → Qubits d), f (cvqcPrivate5_assemble u.1 u.2) := by
  let L := onBanks r payload event hSep
  change (∑ x, if Clean L x then f x else 0) = _
  rw [← Finset.sum_filter]
  refine Finset.sum_bij' (fun x _ => (x ∘ fallbackWire L, fun i => x ∘ trialWire L i))
    (fun u _ => cvqcPrivate5_assemble u.1 u.2) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    exact Finset.mem_univ _
  · intro u hu
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, cvqcPrivate5_assemble_clean payload event hSep _ _⟩
  · intro x hx
    exact cvqcPrivate5_assemble_of_clean payload event hSep x (Finset.mem_filter.mp hx).2
  · intro u hu
    exact Prod.ext (cvqcPrivate5_assemble_fallback payload event hSep _ _)
      (funext (cvqcPrivate5_assemble_trial payload event hSep _ _))
  · intro x hx
    rw [cvqcPrivate5_assemble_of_clean payload event hSep x (Finset.mem_filter.mp hx).2]


private def cvqcPrivate5_ampWeight {d : ℕ} (state : QState d) (x : Qubits d) : ℂ := star (state x) * state x

private theorem cvqcPrivate5_productState_candidate_pair {n r k d : ℕ} (L : Layout n r k d) (states : Fin r → QState d)
    (i : Fin r) (x : Qubits n) (hClean : Clean L x) (M : Matrix (Qubits k) (Qubits k) ℂ) :
    star (productState L states x) *
        (embedOp M (NativeFirstSuccess.candidateWire L.selection i) *ᵥ productState L states) x =
      cvqcPrivate5_ampWeight (zeroState k) (x ∘ fallbackWire L) *
        (∏ j ∈ Finset.univ.erase i, cvqcPrivate5_ampWeight (states j) (x ∘ trialWire L j)) *
        (star (states i (x ∘ trialWire L i)) * (embedOp M L.payloadWire *ᵥ states i) (x ∘ trialWire L i)) := by
  rw [productState_candidate_action, if_pos hClean, productState, if_pos hClean,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  simp only [cvqcPrivate5_ampWeight, star_mul, star_prod, Finset.prod_mul_distrib]
  ring

private theorem cvqcPrivate5_productState_fallback_pair {n r k d : ℕ} (L : Layout n r k d) (states : Fin r → QState d)
    (x : Qubits n) (hClean : Clean L x) (M : Matrix (Qubits k) (Qubits k) ℂ) :
    star (productState L states x) *
        (embedOp M (fallbackWire L) *ᵥ productState L states) x =
      (∏ j, cvqcPrivate5_ampWeight (states j) (x ∘ trialWire L j)) *
        (star (zeroState k (x ∘ fallbackWire L)) * (M *ᵥ zeroState k) (x ∘ fallbackWire L)) := by
  rw [productState_fallback_action, if_pos hClean, productState, if_pos hClean]
  simp only [cvqcPrivate5_ampWeight, star_mul, star_prod, Finset.prod_mul_distrib]
  ring

private theorem cvqcPrivate5_readAccepted_at {n r k d : ℕ} (L : Layout n r k d) (x : Qubits n) (i : Fin r) :
    NativeFirstSuccess.readAccepted L.selection x i.val = (x ∘ trialWire L i) L.eventWire := by
  rw [NativeFirstSuccess.readAccepted, dif_pos i.isLt]
  exact congrArg x (L.event_eq i).symm

private theorem cvqcPrivate5_firstAt_trials {n r k d : ℕ} (L : Layout n r k d) (x : Qubits n) (i : Fin r) :
    NativeFirstSuccess.firstAt (NativeFirstSuccess.readAccepted L.selection x) i.val = true ↔
    (x ∘ trialWire L i) L.eventWire = true ∧
      ∀ j : Fin r, j.val < i.val → (x ∘ trialWire L j) L.eventWire = false := by
  rw [NativeFirstSuccess.firstAt_eq_true, cvqcPrivate5_readAccepted_at]
  constructor
  · rintro ⟨hi, hj⟩
    refine ⟨hi, fun j hjlt => ?_⟩
    simpa only [cvqcPrivate5_readAccepted_at] using hj j.val hjlt
  · rintro ⟨hi, hj⟩
    refine ⟨hi, fun j hji => ?_⟩
    let a : Fin r := ⟨j, hji.trans i.isLt⟩
    exact (cvqcPrivate5_readAccepted_at L x a).trans (hj a hji)

private theorem cvqcPrivate5_seenAll_trials {n r k d : ℕ} (L : Layout n r k d) (x : Qubits n) :
    NativeFirstSuccess.seenBefore (NativeFirstSuccess.readAccepted L.selection x) r = false ↔
      ∀ i : Fin r, (x ∘ trialWire L i) L.eventWire = false := by
  rw [Bool.eq_false_iff]
  constructor
  · intro h i
    apply Bool.eq_false_iff.mpr
    intro hi
    exact h ((NativeFirstSuccess.seenBefore_eq_true _ _).mpr
      ⟨i.val, i.isLt, (cvqcPrivate5_readAccepted_at L x i).trans hi⟩)
  · intro h hs
    obtain ⟨i, hi, he⟩ := (NativeFirstSuccess.seenBefore_eq_true _ _).mp hs
    let j : Fin r := ⟨i, hi⟩
    exact Bool.false_ne_true ((h j).symm.trans ((cvqcPrivate5_readAccepted_at L x j).symm.trans he))


private theorem cvqcPrivate5_prod_requires_all {I : Type*} [Fintype I] (condition : I → Prop) (f : I → ℂ) :
    (∏ j, if condition j then f j else 0) =
      if ∀ j, condition j then ∏ j, f j else 0 := by
  by_cases h : ∀ j, condition j
  · simp [h]
  · rw [if_neg h]
    push Not at h
    obtain ⟨i, hi⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

private theorem cvqcPrivate5_ampWeight_zero_sum (k : ℕ) : ∑ z : Qubits k, cvqcPrivate5_ampWeight (zeroState k) z = 1 := by
  rw [Finset.sum_eq_single (fun _ => false)]
  · simp [cvqcPrivate5_ampWeight, zeroState]
  · intro z _ hz
    simp [cvqcPrivate5_ampWeight, zeroState, hz]
  · simp

private def cvqcPrivate5_firstRequires {r d : ℕ} (event : Fin d) (i j : Fin r) (z : Qubits d) : Prop :=
  (j = i → z event = true) ∧ (j.val < i.val → z event = false)

private def cvqcPrivate5_firstValue {r k d : ℕ} (payload : Fin k ↪ Fin d) (states : Fin r → QState d)
    (i j : Fin r) (M : Matrix (Qubits k) (Qubits k) ℂ) (z : Qubits d) : ℂ :=
  if j = i then star (states i z) * (embedOp M payload *ᵥ states i) z
  else cvqcPrivate5_ampWeight (states j) z

private noncomputable def cvqcPrivate5_firstFactor {r k d : ℕ} (payload : Fin k ↪ Fin d) (event : Fin d)
    (states : Fin r → QState d) (i j : Fin r) (M : Matrix (Qubits k) (Qubits k) ℂ) (z : Qubits d) : ℂ :=
  if cvqcPrivate5_firstRequires event i j z then cvqcPrivate5_firstValue payload states i j M z else 0

private theorem cvqcPrivate5_firstRequires_iff {n r k d : ℕ} (L : Layout n r k d) (x : Qubits n) (i : Fin r) :
    (∀ j, cvqcPrivate5_firstRequires L.eventWire i j (x ∘ trialWire L j)) ↔
      NativeFirstSuccess.firstAt (NativeFirstSuccess.readAccepted L.selection x) i.val = true := by
  rw [cvqcPrivate5_firstAt_trials]
  constructor
  · intro h
    exact ⟨(h i).1 rfl, fun j hj => (h j).2 hj⟩
  · rintro ⟨h1, h2⟩ j
    exact ⟨fun h => h ▸ h1, h2 j⟩

private theorem cvqcPrivate5_traceFirst_product {r k d : ℕ} (payload : Fin k ↪ Fin d) (event : Fin d)
    (hSep : ∀ j, payload j ≠ event) (states : Fin r → QState d) (i : Fin r)
    (M : Matrix (Qubits k) (Qubits k) ℂ) :
    let L := onBanks r payload event hSep
    let ψ := productState L states
    (∑ x : Qubits (width r k d), if NativeFirstSuccess.firstAt (NativeFirstSuccess.readAccepted L.selection x) i.val then
      star (ψ x) * (embedOp M (NativeFirstSuccess.candidateWire L.selection i) *ᵥ ψ) x else 0) =
      ∏ j, ∑ z : Qubits d, cvqcPrivate5_firstFactor payload event states i j M z := by
  let L := onBanks r payload event hSep
  let ψ := productState L states
  let factor := fun j => cvqcPrivate5_firstFactor payload event states i j M
  dsimp only
  have hPoint (x : Qubits (width r k d)) :
      (if NativeFirstSuccess.firstAt (NativeFirstSuccess.readAccepted L.selection x) i.val then
        star (ψ x) * (embedOp M (NativeFirstSuccess.candidateWire L.selection i) *ᵥ ψ) x else 0) =
      if Clean L x then cvqcPrivate5_ampWeight (zeroState k) (x ∘ fallbackWire L) * ∏ j, factor j (x ∘ trialWire L j) else 0 := by
    by_cases hc : Clean L x
    · rw [if_pos hc]
      have hFactors :
          (∏ j, factor j (x ∘ trialWire L j)) =
          if NativeFirstSuccess.firstAt (NativeFirstSuccess.readAccepted L.selection x) i.val
          then ∏ j, cvqcPrivate5_firstValue payload states i j M (x ∘ trialWire L j) else 0 := by
        change (∏ j, if cvqcPrivate5_firstRequires L.eventWire i j (x ∘ trialWire L j)
          then cvqcPrivate5_firstValue payload states i j M (x ∘ trialWire L j) else 0) = _
        rw [cvqcPrivate5_prod_requires_all]
        simp only [cvqcPrivate5_firstRequires_iff L x i]
      rw [hFactors]
      by_cases hs : NativeFirstSuccess.firstAt (NativeFirstSuccess.readAccepted L.selection x) i.val
      · simp only [hs, if_true]
        rw [cvqcPrivate5_productState_candidate_pair L states i x hc M, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
        have hErased :
            (∏ j ∈ Finset.univ.erase i, cvqcPrivate5_firstValue payload states i j M (x ∘ trialWire L j)) =
              ∏ j ∈ Finset.univ.erase i, cvqcPrivate5_ampWeight (states j) (x ∘ trialWire L j) := by
          apply Finset.prod_congr rfl
          intro j hj
          simp [cvqcPrivate5_firstValue, (Finset.mem_erase.mp hj).1]
        rw [hErased]
        simp only [cvqcPrivate5_firstValue, if_true]
        have hp : L.payloadWire = payload := rfl
        rw [hp]
        ring
      · simp [hs]
    · have hz : ψ x = 0 := if_neg hc
      simp [hc, hz]
  calc
    _ = ∑ x, if Clean L x then cvqcPrivate5_ampWeight (zeroState k) (x ∘ fallbackWire L) *
        ∏ j, factor j (x ∘ trialWire L j) else 0 := Finset.sum_congr rfl (fun x _ => hPoint x)
    _ = ∑ u : Qubits k × (Fin r → Qubits d),
        cvqcPrivate5_ampWeight (zeroState k) u.1 * ∏ j, factor j (u.2 j) := by
      rw [cvqcPrivate5_sum_clean_onBanks payload event hSep]
      simp only [L, cvqcPrivate5_assemble_fallback, cvqcPrivate5_assemble_trial]
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [← Finset.mul_sum]
      rw [← Finset.sum_mul, cvqcPrivate5_ampWeight_zero_sum, one_mul]
      exact (Fintype.prod_sum (fun j z => factor j z)).symm


private noncomputable def cvqcPrivate5_rejectFactor {d : ℕ} (event : Fin d) (state : QState d) (z : Qubits d) : ℂ :=
  if z event = false then cvqcPrivate5_ampWeight state z else 0

/-- The acceptance probability of one physical prefix trial. The full local
register can include the original quantum memory and retained raw reports. -/
noncomputable def eventProbability {d : ℕ} (event : Fin d) (state : QState d) : ℝ :=
  ∑ z, if z event then ‖state z‖ ^ 2 else 0

/-- Unnormalized expectation of a local payload effect on the event branch.
The event wire is retained, and the other history wires are traced out. -/
noncomputable def acceptedEffect {k d : ℕ} (payload : Fin k ↪ Fin d) (event : Fin d)
    (state : QState d) (M : Matrix (Qubits k) (Qubits k) ℂ) : ℂ :=
  ∑ z, if z event then star (state z) * (embedOp M payload *ᵥ state) z else 0

/-- The effect evaluated on the fresh zero fallback. -/
noncomputable def fallbackEffect {k : ℕ} (M : Matrix (Qubits k) (Qubits k) ℂ) : ℂ :=
  ∑ z, star (zeroState k z) * (M *ᵥ zeroState k) z

private theorem cvqcPrivate5_traceFallback_product {r k d : ℕ} (payload : Fin k ↪ Fin d) (event : Fin d)
    (hSep : ∀ j, payload j ≠ event) (states : Fin r → QState d)
    (M : Matrix (Qubits k) (Qubits k) ℂ) :
    let L := onBanks r payload event hSep
    let ψ := productState L states
    (∑ x : Qubits (width r k d), if !(NativeFirstSuccess.seenBefore
      (NativeFirstSuccess.readAccepted L.selection x) r) then
      star (ψ x) * (embedOp M (fallbackWire L) *ᵥ ψ) x else 0) =
      (∏ j, ∑ z : Qubits d, cvqcPrivate5_rejectFactor event (states j) z) * fallbackEffect M := by
  let L := onBanks r payload event hSep
  let ψ := productState L states
  let f (z : Qubits k) := star (zeroState k z) * (M *ᵥ zeroState k) z
  let q (j : Fin r) := cvqcPrivate5_rejectFactor event (states j)
  dsimp only
  have hPoint (x : Qubits (width r k d)) :
      (if !(NativeFirstSuccess.seenBefore (NativeFirstSuccess.readAccepted L.selection x) r) then
        star (ψ x) * (embedOp M (fallbackWire L) *ᵥ ψ) x else 0) =
      if Clean L x then (∏ j, q j (x ∘ trialWire L j)) * f (x ∘ fallbackWire L) else 0 := by
    by_cases hc : Clean L x
    · rw [if_pos hc]
      have hFactors :
          (∏ j, q j (x ∘ trialWire L j)) =
          if NativeFirstSuccess.seenBefore (NativeFirstSuccess.readAccepted L.selection x) r = false
          then ∏ j, cvqcPrivate5_ampWeight (states j) (x ∘ trialWire L j) else 0 := by
        change (∏ j, if (x ∘ trialWire L j) L.eventWire = false
          then cvqcPrivate5_ampWeight (states j) (x ∘ trialWire L j) else 0) = _
        by_cases hNone : NativeFirstSuccess.seenBefore (NativeFirstSuccess.readAccepted L.selection x) r = false
        · rw [if_pos hNone]
          apply Finset.prod_congr rfl
          intro j _
          rw [if_pos ((cvqcPrivate5_seenAll_trials L x).mp hNone j)]
        · rw [if_neg hNone]
          have hn : ¬∀ j, (x ∘ trialWire L j) L.eventWire = false :=
            fun h => hNone ((cvqcPrivate5_seenAll_trials L x).mpr h)
          push Not at hn
          obtain ⟨j, hj⟩ := hn
          exact Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)
      rw [hFactors]
      cases ha : NativeFirstSuccess.seenBefore (NativeFirstSuccess.readAccepted L.selection x) r
      · simp only [Bool.not_false, if_true]
        exact cvqcPrivate5_productState_fallback_pair L states x hc M
      · simp
    · have hz : ψ x = 0 := if_neg hc
      simp [hc, hz]
  calc
    _ = ∑ x, if Clean L x then (∏ j, q j (x ∘ trialWire L j)) * f (x ∘ fallbackWire L) else 0 :=
      Finset.sum_congr rfl (fun x _ => hPoint x)
    _ = ∑ u : Qubits k × (Fin r → Qubits d), (∏ j, q j (u.2 j)) * f u.1 := by
      rw [cvqcPrivate5_sum_clean_onBanks payload event hSep]
      simp only [L, cvqcPrivate5_assemble_fallback, cvqcPrivate5_assemble_trial]
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [← Finset.sum_mul]
      rw [← Finset.mul_sum]
      exact congrArg (· * fallbackEffect M) (Fintype.prod_sum (fun j z => q j z)).symm


private theorem cvqcPrivate5_ampWeight_norm {d : ℕ} (ψ : QState d) (z : Qubits d) :
    cvqcPrivate5_ampWeight ψ z = ↑(‖ψ z‖ ^ 2 : ℝ) := by
  change (starRingEnd ℂ) (ψ z) * ψ z = _
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private theorem cvqcPrivate5_ampWeight_sum {d : ℕ} (ψ : QState d) (hNorm : bornWeight ψ = 1) :
    (∑ z, cvqcPrivate5_ampWeight ψ z) = 1 := by
  simp only [cvqcPrivate5_ampWeight_norm, ← Complex.ofReal_sum]
  exact_mod_cast hNorm

private theorem cvqcPrivate5_rejectFactor_sum {d : ℕ} (event : Fin d) (ψ : QState d) (hNorm : bornWeight ψ = 1) :
    (∑ z, cvqcPrivate5_rejectFactor event ψ z) = 1 - (↑(eventProbability event ψ) : ℂ) := by
  have hp : (∑ z, if z event then cvqcPrivate5_ampWeight ψ z else 0) = (↑(eventProbability event ψ) : ℂ) := by
    unfold eventProbability
    rw [Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro z _
    cases z event <;> simp [cvqcPrivate5_ampWeight_norm]
  rw [← hp, ← cvqcPrivate5_ampWeight_sum ψ hNorm, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun z _ => by cases hz : z event <;> simp [cvqcPrivate5_rejectFactor, hz])

private theorem cvqcPrivate5_firstFactor_sum_repeat {r k d : ℕ} (payload : Fin k ↪ Fin d) (event : Fin d)
    (ψ : QState d) (hNorm : bornWeight ψ = 1) (i j : Fin r) (M : Matrix (Qubits k) (Qubits k) ℂ) :
    (∑ z : Qubits d, cvqcPrivate5_firstFactor payload event (fun _ : Fin r => ψ) i j M z) =
      if j = i then acceptedEffect payload event ψ M else
        if j.val < i.val then 1 - (↑(eventProbability event ψ) : ℂ) else 1 := by
  by_cases hij : j = i
  · subst j
    simp [cvqcPrivate5_firstFactor, cvqcPrivate5_firstRequires, cvqcPrivate5_firstValue, acceptedEffect]
  · by_cases hj : j.val < i.val
    · simpa [cvqcPrivate5_firstFactor, cvqcPrivate5_firstRequires, cvqcPrivate5_firstValue, hij, hj, cvqcPrivate5_rejectFactor] using
        cvqcPrivate5_rejectFactor_sum event ψ hNorm
    · simpa [cvqcPrivate5_firstFactor, cvqcPrivate5_firstRequires, cvqcPrivate5_firstValue, hij, hj] using cvqcPrivate5_ampWeight_sum ψ hNorm

private theorem cvqcPrivate5_firstFactor_product_repeat {r k d : ℕ} (payload : Fin k ↪ Fin d) (event : Fin d)
    (ψ : QState d) (hNorm : bornWeight ψ = 1) (i : Fin r) (M : Matrix (Qubits k) (Qubits k) ℂ) :
    (∏ j, ∑ z : Qubits d, cvqcPrivate5_firstFactor payload event (fun _ : Fin r => ψ) i j M z) =
      (1 - (↑(eventProbability event ψ) : ℂ)) ^ i.val * acceptedEffect payload event ψ M := by
  let q : ℂ := 1 - (↑(eventProbability event ψ) : ℂ)
  let f := acceptedEffect payload event ψ M
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  simp only [cvqcPrivate5_firstFactor_sum_repeat payload event ψ hNorm]
  have hErase :
      (∏ j ∈ Finset.univ.erase i, if j = i then f else if j.val < i.val then q else 1) =
        ∏ j ∈ Finset.univ.erase i, if j.val < i.val then q else 1 := by
    exact Finset.prod_congr rfl (fun j hj => if_neg (Finset.mem_erase.mp hj).1)
  change f * (∏ j ∈ Finset.univ.erase i, if j = i then f else if j.val < i.val then q else 1) = q ^ i.val * f
  rw [hErase, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  have hSet : (Finset.univ.erase i).filter (fun j : Fin r => j.val < i.val) = Finset.Iio i := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_Iio]
    exact ⟨And.right, fun hj => ⟨ne_of_lt hj, hj⟩⟩
  rw [hSet, Fin.card_Iio, mul_comm]

/-- The physical repeated-prefix circuit realizes the exact geometric mixture
for every matrix effect on its retained output. The independent trials may
contain arbitrary live quantum memory and the saved history as spectators. -/
theorem circuit_effect_mixture {k d : ℕ} (r : ℕ) (payload : Fin k ↪ Fin d) (event : Fin d)
    (hSep : ∀ j, payload j ≠ event) (program : Layered d)
    (hp : eventProbability event (runLayered program (zeroState d)) ≠ 0)
    (M : Matrix (Qubits k) (Qubits k) ℂ) :
    let L := onBanks r payload event hSep
    let ψ := runLayered program (zeroState d)
    let p : ℂ := ↑(eventProbability event ψ)
    let out := runLayered (circuit L program) (zeroState (width r k d))
    (∑ x : Qubits (width r k d), star (out x) * (embedOp M (fallbackWire L) *ᵥ out) x) =
      (1 - (1 - p) ^ r) * (acceptedEffect payload event ψ M / p) +
        (1 - p) ^ r * fallbackEffect M := by
  let L := onBanks r payload event hSep
  let ψ := runLayered program (zeroState d)
  let p : ℂ := ↑(eventProbability event ψ)
  let q : ℂ := 1 - p
  let f := acceptedEffect payload event ψ M
  have hNorm : bornWeight ψ = 1 := (runLayered_preserves_born_weight program _).trans (bornWeight_zeroState d)
  have hP : p ≠ 0 := fun h => hp (Complex.ofReal_eq_zero.mp h)
  dsimp only
  rw [circuit_run, NativeFirstSuccess.circuit_effect_split _ _
    (fun x hx => productState_markers L _ x hx)]
  let res := productState L (fun _ => ψ)
  let firstTerm (i : Fin r) : ℂ := ∑ x : Qubits (width r k d),
    if NativeFirstSuccess.firstAt (NativeFirstSuccess.readAccepted L.selection x) i.val then
      star (res x) * (embedOp M (NativeFirstSuccess.candidateWire L.selection i) *ᵥ res) x else 0
  let fallbackTerm : ℂ := ∑ x : Qubits (width r k d),
    if !(NativeFirstSuccess.seenBefore (NativeFirstSuccess.readAccepted L.selection x) r) then
      star (res x) * (embedOp M (fallbackWire L) *ᵥ res) x else 0
  change (∑ i, firstTerm i) + fallbackTerm = (1 - q ^ r) * (f / p) + q ^ r * fallbackEffect M
  have hFirst (i : Fin r) : firstTerm i = q ^ i.val * f :=
    (cvqcPrivate5_traceFirst_product payload event hSep (fun _ => ψ) i M).trans
      (cvqcPrivate5_firstFactor_product_repeat payload event ψ hNorm i M)
  have hFallback : fallbackTerm = q ^ r * fallbackEffect M := calc
    _ = (∏ _j : Fin r, ∑ z : Qubits d, cvqcPrivate5_rejectFactor event ψ z) * fallbackEffect M :=
      cvqcPrivate5_traceFallback_product (r := r) payload event hSep (fun _ => ψ) M
    _ = _ := by simp only [cvqcPrivate5_rejectFactor_sum event ψ hNorm, q, p, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  simp only [hFirst, hFallback]
  have hGeo : (∑ i : Fin r, q ^ i.val) * p = 1 - q ^ r := by
    rw [Fin.sum_univ_eq_sum_range (fun i => q ^ i)]
    have h := geom_sum_mul q r
    dsimp only [q] at h ⊢
    linear_combination -h
  rw [← Finset.sum_mul, (eq_div_iff hP).mpr hGeo]
  ring

end QSampVerif.NativeIndependentPrefixes

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeTapeProgramList


set_option autoImplicit false

namespace QSampVerif.NativeTapeTemplate

open QAlgorithms QAlgorithms.Complexity Turing
open BoundedStackExecution E261Clock
open scoped Classical

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

/-- Distinct machine invocations have separate output and work space, but all
of them read the same private tape. -/
structure ProgramListLayout (m tape jobs work : ℕ) where
  source : Fin tape ↪ Fin m
  workspace : Fin jobs × Fin work ↪ Fin m
  disjoint : ∀ i j, source i ≠ workspace j

namespace ProgramListLayout

variable {m tape jobs work : ℕ}

def slot (L : ProgramListLayout m tape jobs work) (i : Fin jobs) : ProgramLayout m tape work where
  source := L.source
  work := ⟨fun j => L.workspace (i, j), fun _ _ h => congrArg Prod.snd (L.workspace.injective h)⟩
  disjoint k j := L.disjoint k (i, j)

theorem slot_disjoint (L : ProgramListLayout m tape jobs work) {i k : Fin jobs} (h : i ≠ k)
    (j j' : Fin work) : (L.slot i).work j ≠ (L.slot k).work j' :=
  fun e => h (congrArg Prod.fst (L.workspace.injective e))

end ProgramListLayout

variable {m tape jobs : ℕ} {f : Str → Str}
variable (M : TM2ComputableInPolyTime (id : Str → Str) id f)
variable [∀ k, Fintype (M.tm.Γ k)]

private noncomputable def cvqcPrivate6_jobListCircuit (cap t : ℕ)
    (L : ProgramListLayout m tape jobs (Padded.width M.toTM2ComputableAux cap t))
    (w : Fin jobs → Template tape) (selected : List (Fin jobs)) : Layered m :=
  selected.flatMap fun i => programCircuit M cap t (L.slot i) (w i)

noncomputable def programListCircuit (cap t : ℕ)
    (L : ProgramListLayout m tape jobs (Padded.width M.toTM2ComputableAux cap t))
    (w : Fin jobs → Template tape) : Layered m :=
  cvqcPrivate6_jobListCircuit M cap t L w (List.finRange jobs)

noncomputable def readyOutput (cap t : ℕ)
    (L : ProgramListLayout m tape jobs (Padded.width M.toTM2ComputableAux cap t)) (i : Fin jobs) :
    Fin (2 * cap) ↪ Fin m :=
  (Padded.outputWire M.toTM2ComputableAux cap t).trans (L.slot i).work

private theorem cvqcPrivate6_jobListCircuit_basis (cap t : ℕ)
    (L : ProgramListLayout m tape jobs (Padded.width M.toTM2ComputableAux cap t))
    (w : Fin jobs → Template tape) (selected : List (Fin jobs)) (hDistinct : selected.Nodup)
    (x : Qubits m) (hZero : ∀ i ∈ selected, ∀ j, x ((L.slot i).work j) = false)
    (hTime : ∀ i ∈ selected, M.time.eval (w i).length ≤ t) (hCap : ∀ i ∈ selected, (w i).length + t * pushMax M.tm.m ≤ cap) :
    ∃ y, runLayered (cvqcPrivate6_jobListCircuit M cap t L w selected) (basisAmplitudes x) = basisAmplitudes y ∧
      (∀ j, (¬ ∃ i ∈ selected, ∃ k, (L.slot i).work k = j) → y j = x j) ∧
      (∀ i ∈ selected, y ∘ readyOutput M cap t L i = paddedBank cap (f (instantiate (x ∘ L.source) (w i)))) := by
  induction selected generalizing x with
  | nil => exact ⟨x, rfl, fun _ _ => rfl, by simp⟩
  | cons i selected ih =>
    obtain ⟨hi, hDistinct⟩ := List.nodup_cons.mp hDistinct
    obtain ⟨z, hz, hOut⟩ := programCircuit_basis M cap t (L.slot i) (w i) x
      (hZero i List.mem_cons_self) (hTime i List.mem_cons_self) (hCap i List.mem_cons_self)
    let x' := Steane.replaceBits (L.slot i).work x z
    have hApart (j : Fin m) (h : j ∉ Set.range (L.slot i).work) : x' j = x j :=
      Steane.replaceBits_outside _ _ _ _ h
    have hTape : x' ∘ L.source = x ∘ L.source := by
      funext j
      exact hApart _ (fun ⟨k, hk⟩ => L.disjoint j (i, k) hk.symm)
    have hAfter (k : Fin jobs) (hk : k ∈ selected) (j : Fin (Padded.width M.toTM2ComputableAux cap t)) :
        x' ((L.slot k).work j) = false :=
      have hNe : i ≠ k := by
        intro h
        exact hi (h.symm ▸ hk)
      (hApart _ (fun ⟨a, h⟩ => L.slot_disjoint hNe a j h)).trans
        (hZero k (List.mem_cons_of_mem i hk) j)
    obtain ⟨y, hy, hOff, hOutputs⟩ := ih hDistinct x' hAfter
      (fun k hk => hTime k (List.mem_cons_of_mem i hk)) (fun k hk => hCap k (List.mem_cons_of_mem i hk))
    refine ⟨y, ?_, ?_, ?_⟩
    · have hAppend {n : ℕ} (a b : Layered n) (ψ : QState n) :
          runLayered (a ++ b) ψ = runLayered b (runLayered a ψ) := List.foldl_append
      simp only [cvqcPrivate6_jobListCircuit, List.flatMap_cons, hAppend]
      rw [hz]
      exact hy
    · intro j hj
      have h1 := hOff j (fun ⟨k, hk, l, hl⟩ => hj ⟨k, List.mem_cons_of_mem i hk, l, hl⟩)
      exact h1.trans (hApart j (fun ⟨k, hk⟩ => hj ⟨i, List.mem_cons_self, k, hk⟩))
    · intro k hk
      rcases List.mem_cons.mp hk with rfl | hk
      · have hY : y ∘ readyOutput M cap t L k = z ∘ Padded.outputWire M.toTM2ComputableAux cap t := by
          funext j
          let a := Padded.outputWire M.toTM2ComputableAux cap t j
          have hEq := hOff ((L.slot k).work a) (by
            rintro ⟨l, hl, b, hb⟩
            have hNe : l ≠ k := by
              intro h
              exact hi (h ▸ hl)
            exact L.slot_disjoint hNe b a hb)
          exact hEq.trans (Steane.replaceBits_inside (L.slot k).work x z a)
        exact hY.trans hOut
      · simpa only [hTape] using hOutputs k hk

/-- All runtime messages are computed from a common tape, while input coins
and every wire outside the classical work boxes remain intact. -/
theorem programListCircuit_basis (cap t : ℕ)
    (L : ProgramListLayout m tape jobs (Padded.width M.toTM2ComputableAux cap t))
    (w : Fin jobs → Template tape) (x : Qubits m) (hZero : ∀ i j, x ((L.slot i).work j) = false)
    (hTime : ∀ i, M.time.eval (w i).length ≤ t) (hCap : ∀ i, (w i).length + t * pushMax M.tm.m ≤ cap) :
    ∃ y, runLayered (programListCircuit M cap t L w) (basisAmplitudes x) = basisAmplitudes y ∧
      (∀ j, j ∉ Set.range L.workspace → y j = x j) ∧
      (∀ i, y ∘ readyOutput M cap t L i = paddedBank cap (f (instantiate (x ∘ L.source) (w i)))) := by
  obtain ⟨y, hy, hOff, hOutputs⟩ := cvqcPrivate6_jobListCircuit_basis M cap t L w (List.finRange jobs)
    (List.nodup_finRange jobs) x (fun i _ => hZero i) (fun i _ => hTime i) (fun i _ => hCap i)
  exact ⟨y, hy, (fun j hj => hOff j (fun ⟨i, _, k, hk⟩ => hj ⟨(i, k), hk⟩)),
    fun i => hOutputs i (List.mem_finRange i)⟩

theorem programListCircuit_numInstr_le (cap t : ℕ)
    (L : ProgramListLayout m tape jobs (Padded.width M.toTM2ComputableAux cap t))
    (w : Fin jobs → Template tape) :
    numInstr (programListCircuit M cap t L w) ≤
      jobs * (4 * cap + numInstr (Padded.circuit M.toTM2ComputableAux cap t)) := by
  let cost := 4 * cap + numInstr (Padded.circuit M.toTM2ComputableAux cap t)
  have hAppend {n : ℕ} (a b : Layered n) : numInstr (a ++ b) = numInstr a + numInstr b := by simp [numInstr]
  have hList (selected : List (Fin jobs)) :
      numInstr (cvqcPrivate6_jobListCircuit M cap t L w selected) ≤ selected.length * cost := by
    induction selected with
    | nil => simp [cvqcPrivate6_jobListCircuit, numInstr]
    | cons i selected ih =>
      simp only [cvqcPrivate6_jobListCircuit, List.flatMap_cons, List.length_cons, hAppend, Nat.succ_mul]
      exact (Nat.add_le_add (programCircuit_numInstr_le M cap t (L.slot i) (w i)) ih).trans_eq
        (Nat.add_comm _ _)
  simpa only [programListCircuit, List.length_finRange] using hList (List.finRange jobs)

theorem programListCircuit_valid (cap t : ℕ)
    (L : ProgramListLayout m tape jobs (Padded.width M.toTM2ComputableAux cap t))
    (w : Fin jobs → Template tape) :
    ∀ l ∈ programListCircuit M cap t L w, LayerOk l := by
  intro l hl
  simp only [programListCircuit, cvqcPrivate6_jobListCircuit, List.mem_flatMap] at hl
  obtain ⟨i, _, hi⟩ := hl
  exact programCircuit_valid M cap t (L.slot i) (w i) l hi

end QSampVerif.NativeTapeTemplate

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CutAndChooseColors


set_option autoImplicit false

namespace QSampVerif

/-- Probability that all tested copies pass after drawing their trap colors independently. -/
noncomputable def trapColorsAllPass {V : Type*} [Fintype V] [DecidableEq V]
    (tested : Finset V) (passes : V → Bool → Bool) : ℝ :=
  open Classical in
  ((2 : ℝ) ^ Fintype.card V)⁻¹ *
    ∑ colors : V → Bool, if ∀ i ∈ tested, passes i (colors i) = true then 1 else 0

private theorem cvqcPrivate7_average_colors_factor {V : Type*} [Fintype V] [DecidableEq V]
    (tested : Finset V) (passes : V → Bool → Bool) :
    trapColorsAllPass tested passes =
      ∏ i, (1 / 2 : ℝ) * ∑ d : Bool, if i ∈ tested ∧ passes i d = false then (0 : ℝ) else 1 := by
  classical
  let f (i : V) (d : Bool) : ℝ := if i ∈ tested ∧ passes i d = false then 0 else 1
  have hProd (colors : V → Bool) :
      (if ∀ i ∈ tested, passes i (colors i) = true then (1 : ℝ) else 0) =
        ∏ i, f i (colors i) := by
    split_ifs with h
    · exact (Finset.prod_eq_one fun i _ => by
        by_cases hi : i ∈ tested
        · simp [f, h i hi]
        · simp [f, hi]).symm
    · push Not at h
      obtain ⟨i, hi, hFalse⟩ := h
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [f, hi, hFalse])).symm
  change ((2 : ℝ) ^ Fintype.card V)⁻¹ *
    (∑ colors : V → Bool, if ∀ i ∈ tested, passes i (colors i) = true then (1 : ℝ) else 0) =
      ∏ i, (1 / 2 : ℝ) * ∑ d, f i d
  simp_rw [hProd]
  rw [← Fintype.prod_sum f, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, one_div, inv_pow]

/-- Fix the real positions. Every attacked trap position for which one color detects the
error supplies a factor at most one half in the independent product of pass probabilities. -/
theorem trapColorsAllPass_le {V : Type*} [Fintype V] [DecidableEq V]
    (U A real : Finset V) (hA : A ⊆ U) (passes : V → Bool → Bool)
    (hDetected : ∀ i ∈ A, ∃ d, passes i d = false) :
    trapColorsAllPass (U \ real) passes ≤ (1 / 2 : ℝ) ^ (A \ real).card := by
  rw [cvqcPrivate7_average_colors_factor]
  have hPoint (i : V) :
      (1 / 2 : ℝ) * (∑ d : Bool, if i ∈ U \ real ∧ passes i d = false then (0 : ℝ) else 1) ≤
        if i ∈ A \ real then (1 / 2 : ℝ) else 1 := by
    by_cases hi : i ∈ A \ real
    · obtain ⟨ha, hr⟩ := Finset.mem_sdiff.mp hi
      have ht : i ∈ U \ real := Finset.mem_sdiff.mpr ⟨hA ha, hr⟩
      obtain ⟨d, hd⟩ := hDetected i ha
      cases d <;> simp only [Fintype.sum_bool, ht, hd, true_and, if_true, add_zero, zero_add, if_pos hi] <;>
        split_ifs <;> norm_num
    · rw [if_neg hi, Fintype.sum_bool]
      split_ifs <;> norm_num
  calc
    _ ≤ ∏ i : V, if i ∈ A \ real then (1 / 2 : ℝ) else 1 := by
      apply Finset.prod_le_prod
      · intro _ _
        positivity
      · intro i _
        exact hPoint i
    _ = _ := by
      rw [← Finset.prod_filter]
      simp only [Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.prod_const]

private theorem cvqcPrivate7_half_power_count {V : Type*} [DecidableEq V] (A real : Finset V) :
    (1 / 2 : ℝ) ^ (A \ real).card =
      (1 / 2 : ℝ) ^ A.card * (∑ S ∈ A.powerset, if S ⊆ real then (1 : ℝ) else 0) := by
  rw [← Finset.sum_filter]
  have h : A.powerset.filter (· ⊆ real) = (A ∩ real).powerset := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_inter_iff]
  rw [h, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_powerset, Nat.cast_pow, Nat.cast_ofNat]
  conv_rhs => rw [← Finset.card_sdiff_add_card_inter A real, pow_add, mul_assoc]
  rw [← mul_pow]
  norm_num

/-- The cut-and-choose count is the actual average over independent choices of trap colors.
Each detected copy must either be retained as real or have a color that misses it. -/
theorem cutAndChoose_trapColors_accept_le {V : Type*} [Fintype V] [DecidableEq V]
    (U A : Finset V) (n : ℕ) (hU : U.card = 2 * n) (hA : A ⊆ U)
    (passes : V → Bool → Bool) (hDetected : ∀ i ∈ A, ∃ d, passes i d = false) :
    (∑ real ∈ U.powersetCard n, trapColorsAllPass (U \ real) passes) / (U.powersetCard n).card ≤
      (3 / 4 : ℝ) ^ A.card := by
  let R := U.powersetCard n
  calc
    _ ≤ (∑ real ∈ R, (1 / 2 : ℝ) ^ (A \ real).card) / R.card :=
      div_le_div_of_nonneg_right
        (Finset.sum_le_sum fun real _ => trapColorsAllPass_le U A real hA passes hDetected) (by positivity)
    _ = (1 / 2 : ℝ) ^ A.card * ∑ S ∈ A.powerset,
        ((R.filter (S ⊆ ·)).card : ℝ) / R.card := by
      simp_rw [cvqcPrivate7_half_power_count]
      rw [← Finset.mul_sum, mul_div_assoc, Finset.sum_comm]
      simp only [Finset.sum_div, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    _ ≤ _ := cutAndChoose_accept_le U A n hU hA

/-- The Boolean flag used by the color check for one fixed Pauli history. -/
noncomputable def cutAndChoosePasses {V W : Type*} [DecidableEq W]
    (measured : V → Finset W) (color flip : V → W → Bool) (i : V) (d : Bool) : Bool :=
  open Classical in decide (TrapCopy.acceptsTrapColor (measured i) (color i) (flip i) d)

/-- Applying the independent-color estimate to the actual trap flag bounds high-weight
histories. Here each attacked copy has a detectable flip on a measured vertex. -/
theorem cutAndChoose_pauliFlags_accept_le {V W : Type*} [Fintype V] [DecidableEq V] [DecidableEq W]
    (U A : Finset V) (n : ℕ) (hU : U.card = 2 * n) (hA : A ⊆ U)
    (measured : V → Finset W) (color flip : V → W → Bool)
    (hDetected : ∀ i ∈ A, ∃ v ∈ measured i, flip i v = true) :
    (∑ real ∈ U.powersetCard n, trapColorsAllPass (U \ real) (cutAndChoosePasses measured color flip)) /
      (U.powersetCard n).card ≤ (3 / 4 : ℝ) ^ A.card := by
  apply cutAndChoose_trapColors_accept_le U A n hU hA
  intro i hi
  obtain ⟨v, hv, hFlip⟩ := hDetected i hi
  refine ⟨color i v, ?_⟩
  have hReject : ¬ TrapCopy.acceptsTrapColor (measured i) (color i) (flip i) (color i v) := by
    intro h
    exact Bool.noConfusion (hFlip.symm.trans (h v hv rfl))
  simp [cutAndChoosePasses, hReject]

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_TerminalDecoupling


set_option autoImplicit false

namespace QSampVerif

open scoped Matrix Kronecker ComplexOrder

private theorem cvqcPrivate8_traceExtracted_tensor {A R : Type*} [Fintype A]
    (X : Matrix A A ℂ) (aux : Matrix R R ℂ) :
    traceExtracted (X ⊗ₖ aux) = X.trace • aux := by
  ext i j
  simp only [traceExtracted, Matrix.of_apply, Matrix.kronecker_apply,
    Matrix.smul_apply, smul_eq_mul, ← Finset.sum_mul]
  rfl

/-- Once the terminal logical value is fixed, the remaining quantum registers may
still be correlated with it. Averaging their pads removes the correlation from the
outer operator's acceptance weight, retaining exactly the value's Born mass. -/
theorem terminal_pad_accepted_mass {n : ℕ} {R B : Type*} [Fintype R] [Fintype B] [DecidableEq R]
    (X : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ) (hX : X.PosSemidef)
    (aux : Matrix R R ℂ) (K : Matrix B ((Fin n → ZMod 2) × R) ℂ) :
    let W := Fin n → ZMod 2
    (1 / (Fintype.card W : ℝ) ^ 2) * (∑ x : W, ∑ z : W,
      refMass ((binaryPad x z ⊗ₖ (1 : Matrix R R ℂ)) * (X ⊗ₖ aux) *
        (binaryPad x z ⊗ₖ (1 : Matrix R R ℂ))ᴴ) K) =
      X.trace.re * refMass (((1 / (Fintype.card W : ℂ)) • (1 : Matrix W W ℂ)) ⊗ₖ aux) K := by
  let W := Fin n → ZMod 2
  let P (x z : W) := (binaryPad x z ⊗ₖ (1 : Matrix R R ℂ))
  have hAverage := congrArg (fun Y : Matrix (W × R) (W × R) ℂ => refMass Y K)
    (unusedTerminal_pad_erasure (X ⊗ₖ aux))
  change refMass ((1 / (Fintype.card W : ℂ) ^ 2) •
    ∑ x : W, ∑ z : W, P x z * (X ⊗ₖ aux) * (P x z)ᴴ) K =
    refMass (((1 / (Fintype.card W : ℂ)) • (1 : Matrix W W ℂ)) ⊗ₖ traceExtracted (X ⊗ₖ aux)) K at hAverage
  have hScale : (1 / (Fintype.card W : ℂ) ^ 2) = ((1 / (Fintype.card W : ℝ) ^ 2 : ℝ) : ℂ) := by
    push_cast
    rfl
  have hTrace : X.trace = (X.trace.re : ℂ) := by
    exact Complex.ext (by simp) (by simpa using (Complex.nonneg_iff.mp hX.trace_nonneg).2.symm)
  rw [hScale, cvqcPrivate8_traceExtracted_tensor, Matrix.kronecker_smul, hTrace] at hAverage
  simpa only [refMass_realScale, refMass_sum] using hAverage

/-- Homogeneous soundness centering preserves a scalar multiple of the ideal output
and costs at most twice the mass of exceptional accepting histories. -/
theorem centeredAccepted_le_bad_mass {O : Type*} [Fintype O]
    (target exceptional : O → ℝ) (q : ℝ)
    (hNonneg : ∀ y, 0 ≤ target y) (hSum : ∑ y, target y = 1)
    (hExceptional : ∀ y, 0 ≤ exceptional y) :
    acceptedL1 (centerAccepted (fun y => (target y : ℂ))
      (fun y => ((q * target y + exceptional y : ℝ) : ℂ))) ≤ 2 * ∑ y, exceptional y := by
  let b := ∑ y, exceptional y
  have hb : 0 ≤ b := Finset.sum_nonneg fun y _ => hExceptional y
  have hTotal : (∑ y, (q * target y + exceptional y)) = q + b := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hSum, mul_one]
  have hPoint (y : O) :
      centerAccepted (fun x => (target x : ℂ)) (fun x => ((q * target x + exceptional x : ℝ) : ℂ)) y =
        ((exceptional y - b * target y : ℝ) : ℂ) := by
    change ((q * target y + exceptional y : ℝ) : ℂ) -
      (∑ x, ((q * target x + exceptional x : ℝ) : ℂ)) * (target y : ℂ) = _
    rw [← Complex.ofReal_sum, hTotal]
    push_cast
    ring
  unfold acceptedL1
  simp only [hPoint, Complex.norm_real, Real.norm_eq_abs]
  calc
    _ ≤ ∑ y, (exceptional y + b * target y) := by
      apply Finset.sum_le_sum
      intro y _
      simpa only [abs_of_nonneg (hExceptional y), abs_of_nonneg (mul_nonneg hb (hNonneg y))]
        using abs_sub (exceptional y) (b * target y)
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, hSum, mul_one]; unfold b; ring

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeTapeProgramFiber


set_option autoImplicit false

namespace QSampVerif.NativeTapeTemplate

open QAlgorithms QAlgorithms.Complexity Turing
open BoundedStackExecution E261Clock
open scoped Matrix

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

private theorem cvqcPrivate9_blank_replace_inj {m w : ℕ} (bank : Fin w ↪ Fin m) (old : Qubits m) (state : Qubits w)
    (hBlank : ∀ j, old (bank j) = false) :
    Steane.replaceBits bank (Steane.replaceBits bank old state) (fun _ => false) = old := by
  funext i
  by_cases h : i ∈ Set.range bank
  · obtain ⟨j, rfl⟩ := h
    exact (Steane.replaceBits_inside _ _ _ _).trans (hBlank j).symm
  · simp only [Steane.replaceBits_outside _ _ _ _ h]

private theorem cvqcPrivate9_reinstall {m w : ℕ} (bank : Fin w ↪ Fin m) (x : Qubits m) (state : Qubits w)
    (hRead : x ∘ bank = state) : Steane.replaceBits bank (Steane.replaceBits bank x (fun _ => false)) state = x := by
  funext i
  by_cases h : i ∈ Set.range bank
  · obtain ⟨j, rfl⟩ := h
    exact (Steane.replaceBits_inside _ _ _ _).trans (congrFun hRead j).symm
  · simp only [Steane.replaceBits_outside _ _ _ _ h]

/-- In a coherent run the current raw reply may determine the program
word. An occupied output still has one exact occupied predecessor, with
its protected coordinates unchanged and its actual encoded output. -/
theorem programCircuit_occupied {f : Str → Str} {m tape cap t : ℕ}
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ j, Fintype (M.tm.Γ j)]
    (P : ProgramLayout m tape (Padded.width M.toTM2ComputableAux cap t)) (w : Template tape)
    (hTime : M.time.eval w.length ≤ t) (hCap : w.length + t * pushMax M.tm.m ≤ cap)
    (ψ : QState m) (hBlank : ∀ x, ψ x ≠ 0 → ∀ j, x (P.work j) = false)
    (y : Qubits m) (hy : runLayered (programCircuit M cap t P w) ψ y ≠ 0) :
    let x := Steane.replaceBits P.work y (fun _ => false)
    ψ x ≠ 0 ∧ (∀ j, j ∉ Set.range P.work → y j = x j) ∧
      y ∘ P.work ∘ Padded.outputWire M.toTM2ComputableAux cap t =
        paddedBank cap (f (instantiate (x ∘ P.source) w)) := by
  classical
  intro x
  let body := programCircuit M cap t P w
  have hExpand : ψ = ∑ a : Qubits m, ψ a • basisAmplitudes a := by
    funext z
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,basisAmplitudes,mul_ite,mul_one,mul_zero]
    rw [Finset.sum_eq_single z]
    · simp only [if_true]
    · exact fun a _ ha => if_neg ha.symm
    · simp
  have hRun : runLayered body ψ = ∑ a : Qubits m, ψ a • runLayered body (basisAmplitudes a) := by
    conv_lhs => rw [hExpand]
    rw [← nativeCircuitLinear_apply,map_sum]
    simp only [map_smul,nativeCircuitLinear_apply]
  change runLayered body ψ y ≠ 0 at hy
  rw [hRun,Finset.sum_apply] at hy
  obtain ⟨a,_,ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
  simp only [Pi.smul_apply,smul_eq_mul,mul_ne_zero_iff] at ha
  obtain ⟨s,hs,hOut⟩ := programCircuit_basis M cap t P w a (hBlank a ha.1) hTime hCap
  have hY : y = Steane.replaceBits P.work a s := by
    by_contra hne
    exact ha.2 (by rw [hs]; simp [basisAmplitudes,hne])
  have hx : x = a := by
    change Steane.replaceBits P.work y (fun _ => false) = a
    rw [hY]
    exact cvqcPrivate9_blank_replace_inj P.work a s (hBlank a ha.1)
  refine ⟨hx ▸ ha.1,fun j hj => (Steane.replaceBits_outside P.work y (fun _ => false) j hj).symm,?_⟩
  have hRead : y ∘ P.work = s := funext (fun j => (congrFun hY (P.work j)).trans (Steane.replaceBits_inside _ _ _ _))
  rw [← Function.comp_assoc,hRead,hx]
  exact hOut

/-- On an arbitrary coherent input with a fixed private machine word and
blank program work, the bounded-stack circuit only installs the computed
classical workspace. The entire input amplitude is preserved. -/
theorem programCircuit_amplitudes {f : Str → Str} {m tape cap t : ℕ}
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ j, Fintype (M.tm.Γ j)]
    (P : ProgramLayout m tape (Padded.width M.toTM2ComputableAux cap t))
    (w : Template tape) (word : Str) (hLength : word.length = w.length)
    (hTime : M.time.eval w.length ≤ t) (hCap : w.length + t * pushMax M.tm.m ≤ cap)
    (ψ : QState m) (hReady : ∀ x, ψ x ≠ 0 →
      (∀ j, x (P.work j) = false) ∧ instantiate (x ∘ P.source) w = word) :
    ∃ s, s ∘ Padded.outputWire M.toTM2ComputableAux cap t = paddedBank cap (f word) ∧
      ∀ y, runLayered (programCircuit M cap t P w) ψ y =
        if y ∘ P.work = s then ψ (Steane.replaceBits P.work y (fun _ => false)) else 0 := by
  classical
  obtain ⟨s, hOut, hBasis⟩ := programCircuit_basis_family M cap t P w word hLength hTime hCap
  refine ⟨s, hOut, ?_⟩
  intro y
  let old := Steane.replaceBits P.work y (fun _ => false)
  have hExpand : ψ = ∑ x : Qubits m, ψ x • basisAmplitudes x := by
    funext a
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, basisAmplitudes, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single a]
    · simp only [if_true]
    · exact fun x _ hx => if_neg hx.symm
    · simp
  have hProof : runLayered (programCircuit M cap t P w) ψ =
      ∑ a : Qubits m, ψ a • runLayered (programCircuit M cap t P w) (basisAmplitudes a) := by
    conv_lhs => rw [hExpand]
    rw [← nativeCircuitLinear_apply, map_sum]
    simp only [map_smul, nativeCircuitLinear_apply]
  rw [hProof, Finset.sum_apply, Finset.sum_eq_single old]
  · by_cases hOld : ψ old = 0
    · simp [hOld, old]
    · obtain ⟨hBlank, hWord⟩ := hReady old hOld
      rw [hBasis old hBlank hWord]
      change ψ old * (if y = Steane.replaceBits P.work old s then 1 else 0) = _
      have hSame : y = Steane.replaceBits P.work old s ↔ y ∘ P.work = s := by
        constructor
        · intro h
          funext j
          exact (congrFun h (P.work j)).trans (Steane.replaceBits_inside _ _ _ _)
        · intro h
          exact (cvqcPrivate9_reinstall P.work y s h).symm
      by_cases hRead : y ∘ P.work = s
      · simp only [if_pos hRead, if_pos (hSame.mpr hRead), mul_one, old]
      · simp only [if_neg hRead, if_neg (fun h => hRead (hSame.mp h)), mul_zero]
  · intro a _ ha
    by_cases hOther : ψ a = 0
    · simp [hOther]
    · obtain ⟨hBlank, hWord⟩ := hReady a hOther
      rw [hBasis a hBlank hWord]
      change ψ a * (if y = Steane.replaceBits P.work a s then 1 else 0) = 0
      have hDifferent : y ≠ Steane.replaceBits P.work a s := by
        intro he
        apply ha
        dsimp only [old]
        rw [he, cvqcPrivate9_blank_replace_inj P.work a s hBlank]
      simp only [if_neg hDifferent, mul_zero]
  · simp

/-- Two disjoint formatter banks produce their deterministic workspace
records while preserving every amplitude of the common input fiber. -/
theorem programCircuit_pair_amplitudes {f₀ f₁ : Str → Str} {m tape₀ tape₁ cap₀ time₀ cap₁ time₁ : ℕ}
    (M₀ : TM2ComputableInPolyTime (id : Str → Str) id f₀) [∀ i, Fintype (M₀.tm.Γ i)]
    (M₁ : TM2ComputableInPolyTime (id : Str → Str) id f₁) [∀ i, Fintype (M₁.tm.Γ i)]
    (P₀ : ProgramLayout m tape₀ (Padded.width M₀.toTM2ComputableAux cap₀ time₀))
    (P₁ : ProgramLayout m tape₁ (Padded.width M₁.toTM2ComputableAux cap₁ time₁))
    (w₀ : Template tape₀) (w₁ : Template tape₁) (word₀ word₁ : Str)
    (hLength₀ : word₀.length = w₀.length) (hLength₁ : word₁.length = w₁.length)
    (hTime₀ : M₀.time.eval w₀.length ≤ time₀) (hTime₁ : M₁.time.eval w₁.length ≤ time₁)
    (hCap₀ : w₀.length + time₀ * pushMax M₀.tm.m ≤ cap₀) (hCap₁ : w₁.length + time₁ * pushMax M₁.tm.m ≤ cap₁)
    (hWork : ∀ j, P₁.work j ∉ Set.range P₀.work) (hSource : ∀ j, P₁.source j ∉ Set.range P₀.work)
    (ψ : QState m) (hReady : ∀ x, ψ x ≠ 0 →
      ((∀ j, x (P₀.work j) = false) ∧ instantiate (x ∘ P₀.source) w₀ = word₀) ∧
      ((∀ j, x (P₁.work j) = false) ∧ instantiate (x ∘ P₁.source) w₁ = word₁)) :
    ∃ s₀ s₁, s₀ ∘ Padded.outputWire M₀.toTM2ComputableAux cap₀ time₀ = paddedBank cap₀ (f₀ word₀) ∧
      s₁ ∘ Padded.outputWire M₁.toTM2ComputableAux cap₁ time₁ = paddedBank cap₁ (f₁ word₁) ∧
      ∀ y, runLayered (programCircuit M₀ cap₀ time₀ P₀ w₀ ++ programCircuit M₁ cap₁ time₁ P₁ w₁) ψ y =
        if y ∘ P₀.work = s₀ ∧ y ∘ P₁.work = s₁ then
          ψ (Steane.replaceBits P₀.work (Steane.replaceBits P₁.work y (fun _ => false)) (fun _ => false)) else 0 := by
  let first := programCircuit M₀ cap₀ time₀ P₀ w₀
  let second := programCircuit M₁ cap₁ time₁ P₁ w₁
  let ψ₀ := runLayered first ψ
  obtain ⟨s₀, hOut₀, hRun₀⟩ := programCircuit_amplitudes M₀ P₀ w₀ word₀ hLength₀ hTime₀ hCap₀ ψ (fun a ha => (hReady a ha).1)
  have hReady₁ (a : Qubits m) (ha : ψ₀ a ≠ 0) :
      (∀ j, a (P₁.work j) = false) ∧ instantiate (a ∘ P₁.source) w₁ = word₁ := by
    let x := Steane.replaceBits P₀.work a (fun _ => false)
    have hx : ψ x ≠ 0 := by
      change runLayered first ψ a ≠ 0 at ha
      rw [hRun₀] at ha
      split at ha
      · exact ha
      · contradiction
    have h := (hReady x hx).2
    have hSame : x ∘ P₁.source = a ∘ P₁.source := by
      funext j
      change x (P₁.source j) = a (P₁.source j)
      exact Steane.replaceBits_outside P₀.work a (fun _ => false) _ (hSource j)
    exact ⟨fun j => (Steane.replaceBits_outside _ _ _ _ (hWork j)).symm.trans (h.1 j), hSame ▸ h.2⟩
  obtain ⟨s₁, hOut₁, hRun₁⟩ := programCircuit_amplitudes M₁ P₁ w₁ word₁ hLength₁ hTime₁ hCap₁ ψ₀ hReady₁
  refine ⟨s₀, s₁, hOut₀, hOut₁, fun y => ?_⟩
  rw [show runLayered (first ++ second) ψ = runLayered second ψ₀ from List.foldl_append .., hRun₁]
  have hSame : Steane.replaceBits P₁.work y (fun _ => false) ∘ P₀.work = y ∘ P₀.work := by
    funext j
    apply Steane.replaceBits_outside
    rintro ⟨i, hi⟩
    exact hWork i ⟨j, hi.symm⟩
  by_cases hRight : y ∘ P₁.work = s₁
  · rw [if_pos hRight]
    change runLayered first ψ _ = _
    rw [hRun₀, hSame]
    simp only [hRight, and_true]
  · simp only [hRight, and_false, if_false]

end QSampVerif.NativeTapeTemplate

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_LowWeightHistory


set_option autoImplicit false

namespace QSampVerif.TrapCode

/-- An adaptive comparison after the locally translated pads have been averaged.
A report refines the complete retained state; its live map is either the honest map or zero. -/
inductive LowWeightHistory (Report V W : Type*) [AddCommMonoid V] [Module ℂ V]
    [AddCommMonoid W] [Module ℂ W] : ℕ → Type _
  | done (output : V →ₗ[ℂ] W) : LowWeightHistory Report V W 0
  | round {n : ℕ} (honest : Report → V →ₗ[ℂ] V) (passes : Report → Bool)
      (next : Report → LowWeightHistory Report V W n) : LowWeightHistory Report V W (n + 1)

namespace LowWeightHistory

variable {Report V W : Type*} [AddCommMonoid V] [Module ℂ V] [AddCommMonoid W] [Module ℂ W]
variable {n : ℕ}

/-- Continue the honest instrument down one complete public transcript. -/
noncomputable def honestAt : {n : ℕ} → LowWeightHistory Report V W n →
    (Fin n → Report) → V →ₗ[ℂ] W
  | _, .done out, _ => out
  | _, .round honest _ next, t => ((next (t 0)).honestAt (fun i => t i.succ)).comp (honest (t 0))

/-- The accepted map on an actual complete public transcript. -/
noncomputable def liveAt : {n : ℕ} → LowWeightHistory Report V W n →
    (Fin n → Report) → V →ₗ[ℂ] W
  | _, .done out, _ => out
  | _, .round honest passes next, t =>
    if passes (t 0) then ((next (t 0)).liveAt (fun i => t i.succ)).comp (honest (t 0)) else 0

/-- Check the Pauli history along the original transcript, with no continuation after rejection. -/
def passesAt : {n : ℕ} → LowWeightHistory Report V W n → (Fin n → Report) → Bool
  | _, .done _, _ => true
  | _, .round _ passes next, t => passes (t 0) && (next (t 0)).passesAt (fun i => t i.succ)

/-- Recording the full transcript commutes with the adaptive identity-or-rejection reduction. -/
theorem liveAt_eq (p : LowWeightHistory Report V W n) (t : Fin n → Report) :
    p.liveAt t = if p.passesAt t then p.honestAt t else 0 := by
  induction p with
  | done out => rfl
  | round honest passes next ih =>
    simp only [liveAt, honestAt, passesAt, ih]
    by_cases h : passes (t 0) = true
    · simp [h]
      split <;> simp
    · have hf : passes (t 0) = false := Bool.eq_false_of_not_eq_true h
      simp [hf]

/-- An initial branch coefficient commutes through all matching live branches, including
a terminal map retaining arbitrary prover workspace. -/
theorem liveAt_scaled (p : LowWeightHistory Report V W n) (t : Fin n → Report) (c : ℂ) (u : V) :
    p.liveAt t (c • u) = if p.passesAt t then c • p.honestAt t u else 0 := by
  rw [liveAt_eq]
  split <;> simp

variable [Fintype Report]

/-- Sum the complete preserved ideal outputs over all potential paths. -/
noncomputable def honestOutput : {n : ℕ} → LowWeightHistory Report V W n → V →ₗ[ℂ] W
  | _, .done out => out
  | _, .round honest _ next => ∑ r, (next r).honestOutput.comp (honest r)

private def cvqcPrivate10_splitTranscript (n : ℕ) : (Fin (n + 1) → Report) ≃ Report × (Fin n → Report) where
  toFun t := (t 0, fun i => t i.succ)
  invFun t := Fin.cons t.1 t.2
  left_inv t := by
    funext i
    refine Fin.cases ?_ ?_ i
    · rfl
    · intro j
      rfl
  right_inv t := by
    apply Prod.ext
    · rfl
    · funext j
      rfl

/-- Sum the actually live maps, following the same raw reports as the honest execution. -/
noncomputable def liveOutput : {n : ℕ} → LowWeightHistory Report V W n → V →ₗ[ℂ] W
  | _, .done out => out
  | _, .round honest passes next => ∑ r,
      if passes r then (next r).liveOutput.comp (honest r) else 0

private theorem cvqcPrivate10_liveOutput_eq_sum (p : LowWeightHistory Report V W n) :
    p.liveOutput = ∑ t : Fin n → Report, p.liveAt t := by
  induction p with
  | done out =>
    simp [liveOutput, liveAt]
  | @round k honest passes next ih =>
    rw [← Equiv.sum_comp (cvqcPrivate10_splitTranscript (Report := Report) k).symm, Fintype.sum_prod_type]
    ext z
    simp only [liveOutput, LinearMap.sum_apply]
    apply Finset.sum_congr rfl
    intro r _
    by_cases hp : passes r = true
    · have h (t : Fin k → Report) :
          ((LowWeightHistory.round honest passes next).liveAt
            ((cvqcPrivate10_splitTranscript (Report := Report) k).symm (r,t))) z =
          (next r).liveAt t (honest r z) := by
        simp [cvqcPrivate10_splitTranscript, liveAt, hp]
      simp only [h, hp, if_true, LinearMap.comp_apply]
      rw [ih r, LinearMap.sum_apply]
    · have h (t : Fin k → Report) :
          ((LowWeightHistory.round honest passes next).liveAt
            ((cvqcPrivate10_splitTranscript (Report := Report) k).symm (r,t))) z = 0 := by
        simp [cvqcPrivate10_splitTranscript, liveAt, hp]
      simp [h, hp]

/-- Exact sum over all completed ideal transcripts, retaining only the branches
whose fixed Pauli history passes along that same transcript. -/
theorem liveOutput_normalForm (p : LowWeightHistory Report V W n) :
    p.liveOutput = ∑ t : Fin n → Report, if p.passesAt t then p.honestAt t else 0 := by
  simp only [cvqcPrivate10_liveOutput_eq_sum, liveAt_eq]

/-- Probability mass sent to the canonical rejection register by the absorbing execution. -/
noncomputable def absorbingReject (traceV : V →ₗ[ℂ] ℂ) :
    {n : ℕ} → LowWeightHistory Report V W n → V →ₗ[ℂ] ℂ
  | _, .done _ => 0
  | _, .round honest passes next => ∑ r,
      if passes r then ((next r).absorbingReject traceV).comp (honest r)
      else traceV.comp (honest r)

/-- The rejection mass computed by completing the corresponding ideal paths. -/
noncomputable def completedReject (traceW : W →ₗ[ℂ] ℂ) :
    {n : ℕ} → LowWeightHistory Report V W n → V →ₗ[ℂ] ℂ
  | _, .done _ => 0
  | _, .round honest passes next => ∑ r,
      if passes r then ((next r).completedReject traceW).comp (honest r)
      else (traceW.comp (next r).honestOutput).comp (honest r)

/-- Conservation at every honest measurement and at the terminal discard. -/
def TracePreserving (traceV : V →ₗ[ℂ] ℂ) (traceW : W →ₗ[ℂ] ℂ) :
    {n : ℕ} → LowWeightHistory Report V W n → Prop
  | _, .done out => traceW.comp out = traceV
  | _, .round honest _ next => (∑ r, traceV.comp (honest r)) = traceV ∧
      ∀ r, (next r).TracePreserving traceV traceW

theorem honestOutput_trace (p : LowWeightHistory Report V W n)
    (traceV : V →ₗ[ℂ] ℂ) (traceW : W →ₗ[ℂ] ℂ)
    (hp : p.TracePreserving traceV traceW) : traceW.comp p.honestOutput = traceV := by
  induction p with
  | done out => exact hp
  | round honest passes next ih =>
    have hn := hp.2
    have hN (r : Report) (z : V) : traceW ((next r).honestOutput z) = traceV z :=
      DFunLike.congr_fun (ih r (hn r)) z
    ext z
    simp only [honestOutput, LinearMap.comp_apply, LinearMap.sum_apply, map_sum, hN]
    simpa only [LinearMap.sum_apply, LinearMap.comp_apply] using DFunLike.congr_fun hp.1 z

/-- Completing the matching ideal transcript after a rejecting measurement is exactly
equivalent to sending that measurement's mass directly to canonical rejection. -/
theorem absorbingReject_eq_completedReject (p : LowWeightHistory Report V W n)
    (traceV : V →ₗ[ℂ] ℂ) (traceW : W →ₗ[ℂ] ℂ)
    (hp : p.TracePreserving traceV traceW) :
    p.absorbingReject traceV = p.completedReject traceW := by
  induction p with
  | done out => rfl
  | round honest passes next ih =>
    simp only [absorbingReject, completedReject, ih _ (hp.2 _),
      honestOutput_trace _ traceV traceW (hp.2 _)]

end LowWeightHistory
end QSampVerif.TrapCode

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_DistillationDependentOuterSchedule


set_option autoImplicit false

namespace QSampVerif.Distillation

open scoped Matrix Kronecker MatrixOrder ComplexOrder

private abbrev cvqcPrivate11_Word (m : ℕ) := Fin m → ZMod 2
private abbrev cvqcPrivate11_Key (m : ℕ) := cvqcPrivate11_Word m × cvqcPrivate11_Word m
private abbrev cvqcPrivate11_CutLabel (m : ℕ → ℕ) (R : ℕ → Type*) (k : ℕ) := cvqcPrivate11_Key (m k) × R k

private def cvqcPrivate11_extendCutLabel (J : ℕ → Type*) (k : ℕ) :
    ((∀ j : Fin k, J j) × J k) ≃ (∀ j : Fin (k + 1), J j) where
  toFun p := Fin.snoc (α := fun j : Fin (k + 1) => J j) p.1 p.2
  invFun p := (Fin.init p,p (Fin.last k))
  left_inv p := Prod.ext (Fin.init_snoc (α := fun j : Fin (k + 1) => J j) p.2 p.1)
    (Fin.snoc_last (α := fun j : Fin (k + 1) => J j) p.2 p.1)
  right_inv := Fin.snoc_init_self

/-- A collective outer mass bound for a history whose next report or
Pauli-label type can change at each cut. -/
theorem joint_outer_history_budget_dependent (J : ℕ → Type*) [∀ k, Fintype (J k)]
    (mass : ∀ k, (∀ j : Fin k, J j) → ℝ)
    (rounds : ℕ)
    (step : ∀ k, k < rounds → ∀ p : ∀ j : Fin k, J j, (∑ t : J k,
      mass (k + 1) (Fin.snoc (α := fun j : Fin (k + 1) => J j) p t)) ≤ mass k p) :
    (∑ p : ∀ j : Fin rounds, J j, mass rounds p) ≤ mass 0 (fun j => j.elim0) := by
  have bound (k : ℕ) (hk : k ≤ rounds) :
      (∑ p : ∀ j : Fin k, J j, mass k p) ≤ mass 0 (fun j => j.elim0) := by
    induction k with
    | zero =>
      simp only [Fintype.sum_unique]
      rw [Subsingleton.elim (default : ∀ j : Fin 0, J j) (fun j => j.elim0)]
    | succ k ih =>
      rw [← Equiv.sum_comp (cvqcPrivate11_extendCutLabel J k) (mass (k + 1)), Fintype.sum_prod_type]
      exact (Finset.sum_le_sum fun p _ => step k hk p).trans (ih (Nat.le_of_succ_le hk))
  exact bound rounds (Nat.le_refl rounds)

/-- The complete adaptive outer reference budget for different measured word
widths and raw-record spaces at different cuts. Raw reports remain in the
history index alongside the actual Fourier coefficients. -/
theorem corrected_live_dependent_schedule_budget {rounds : ℕ} {S : Type*}
    [Fintype S] [DecidableEq S]
    (m : ℕ → ℕ) (L R : ℕ → Type*) [∀ k, Fintype (L k)] [∀ k, DecidableEq (L k)]
    [∀ k, Fintype (R k)]
    (Ω : Matrix S S ℂ) (hΩ : Ω.PosSemidef)
    (split : ∀ k, k < rounds → L k ≃ cvqcPrivate11_Word (m k) × L (k + 1))
    (U : ∀ k, Matrix (L k) (L k) ℂ)
    (hU : ∀ k, (U k)ᴴ * U k = 1) (hU' : ∀ k, U k * (U k)ᴴ = 1)
    (G : ∀ k, (∀ j : Fin k, cvqcPrivate11_CutLabel m R j) → Matrix (L k × S) (L k × S) ℂ)
    (M : ∀ k, (∀ j : Fin k, cvqcPrivate11_CutLabel m R j) →
      Matrix (cvqcPrivate11_Word (m k) × (R k × (L (k + 1) × S))) (cvqcPrivate11_Word (m k) × (L (k + 1) × S)) ℂ)
    (hM : ∀ k p, IsKrausContraction (M k p))
    (correction : ∀ k, (∀ j : Fin k, cvqcPrivate11_CutLabel m R j) →
      cvqcPrivate11_Key (m k) → R k → Matrix (L (k + 1)) (L (k + 1)) ℂ)
    (hCorrection : ∀ k p q r, correction k p q r * (correction k p q r)ᴴ = 1)
    (hReplay : ∀ k (hk : k < rounds) (p : ∀ j : Fin k, cvqcPrivate11_CutLabel m R j) q r,
      let W := liveTransport (S := S) (split k hk) (U k)
      G (k + 1) (Fin.snoc (α := fun j : Fin (k + 1) => cvqcPrivate11_CutLabel m R j) p (q,r)) =
        retainedPauliResidual (M k p * (W * G k p * Wᴴ)) q r *
          (correction k p q r ⊗ₖ (1 : Matrix S S ℂ))) :
    (∑ p : ∀ j : Fin rounds, cvqcPrivate11_CutLabel m R j, refMass (liveReference (L rounds) Ω) (G rounds p)) ≤
      refMass (liveReference (L 0) Ω) (G 0 (fun j => j.elim0)) := by
  let J := cvqcPrivate11_CutLabel m R
  let w (k : ℕ) (p : ∀ j : Fin k, J j) := refMass (liveReference (L k) Ω) (G k p)
  have hStep (k : ℕ) (hk : k < rounds) (p : ∀ j : Fin k, J j) :
      (∑ t : J k, w (k + 1) (cvqcPrivate11_extendCutLabel J k (p,t))) ≤ w k p := by
    rw [Fintype.sum_prod_type]
    simp only [w, cvqcPrivate11_extendCutLabel, Equiv.coe_fn_mk, hReplay k hk p]
    exact corrected_live_reference_step Ω hΩ (split k hk) (U k) (hU k) (hU' k) (G k p)
      (M k p) (hM k p) (correction k p) (hCorrection k p)
  exact joint_outer_history_budget_dependent J w rounds hStep

end QSampVerif.Distillation

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_MinoritySourceOrientation


set_option autoImplicit false

namespace QSampVerif

open QAlgorithms
open scoped Matrix Kronecker ComplexOrder

/-- The one-qubit terms of the signed transpose expansion, in I/X/Y/Z order. -/
def orientationPauli (p : Fin 4) : Matrix Bool Bool ℂ := ![1, pauliX, pauliY, pauliZ] p

def orientationPauliSign (p : Fin 4) : ℂ := if p = 2 then -1 else 1

theorem orientationPauli_hermitian (p : Fin 4) : (orientationPauli p)ᴴ = orientationPauli p := by
  fin_cases p <;> ext x y <;> cases x <;> cases y <;>
    simp [orientationPauli, pauliX, pauliY, pauliZ, Matrix.conjTranspose_apply]

theorem orientationPauli_unitary (p : Fin 4) : orientationPauli p * (orientationPauli p)ᴴ = 1 := by
  rw [orientationPauli_hermitian]
  fin_cases p <;> ext x y <;> cases x <;> cases y <;>
    simp [orientationPauli, pauliX, pauliY, pauliZ, Matrix.mul_apply]

/-- The local signed transpose uses uniform Pauli samples with coefficient two. -/
theorem orientationPauli_transpose (X : Matrix Bool Bool ℂ) :
    Xᵀ = ((2 : ℂ) * (1 / 4)) •
      ∑ p : Fin 4, orientationPauliSign p • (orientationPauli p * X * (orientationPauli p)ᴴ) := by
  rw [transpose_eq_pauli_conjugations]
  have h : (2 : ℂ) * (1 / 4) = 1 / 2 := by norm_num
  rw [h]
  congr 1
  rw [Fin.sum_univ_four]
  simp only [orientationPauli_hermitian]
  change X + pauliX * X * pauliX - pauliY * X * pauliY + pauliZ * X * pauliZ =
    (1 : ℂ) • ((1 : Matrix Bool Bool ℂ) * X * 1) + (1 : ℂ) • (pauliX * X * pauliX) +
      (-1 : ℂ) • (pauliY * X * pauliY) + (1 : ℂ) • (pauliZ * X * pauliZ)
  simp only [one_smul, neg_one_smul, Matrix.one_mul, Matrix.mul_one, sub_eq_add_neg]

/-- A choice of one Pauli for each supplied computation qubit. -/
def orientationPauliProduct {I : Type*} [Fintype I] (q : I → Fin 4) : Matrix (I → Bool) (I → Bool) ℂ :=
  Matrix.of fun x y => ∏ i, orientationPauli (q i) (x i) (y i)

/-- Independent computation preparations arranged in the public site order. -/
noncomputable def orientationProduct {I : Type*} [Fintype I] (A : I → Matrix Bool Bool ℂ) :
    Matrix (I → Bool) (I → Bool) ℂ :=
  Matrix.of fun x y => ∏ i, A i (x i) (y i)

private theorem cvqcPrivate12_orientationProduct_mul {I : Type*} [Fintype I] [DecidableEq I]
    (A B : I → Matrix Bool Bool ℂ) :
    orientationProduct A * orientationProduct B = orientationProduct (fun i => A i * B i) := by
  ext x y
  let term (i : I) (b : Bool) := A i (x i) b * B i b (y i)
  simp only [orientationProduct, Matrix.mul_apply, Matrix.of_apply, ← Finset.prod_mul_distrib]
  change (∑ z : I → Bool, ∏ i, term i (z i)) = ∏ i, ∑ b : Bool, term i b
  rw [Fintype.prod_sum]

private theorem cvqcPrivate12_orientationProduct_adjoint {I : Type*} [Fintype I] (A : I → Matrix Bool Bool ℂ) :
    (orientationProduct A)ᴴ = orientationProduct (fun i => (A i)ᴴ) := by
  ext x y
  simp only [orientationProduct, Matrix.of_apply, Matrix.conjTranspose_apply, star_prod]

/-- The sampled Pauli is a ciphertext operation on the whole supplied
register, with no extra operation on the reference memory. -/
theorem orientationPauliProduct_conjugation {I : Type*} [Fintype I] [DecidableEq I]
    (q : I → Fin 4) (A : I → Matrix Bool Bool ℂ) :
    orientationPauliProduct q * orientationProduct A * (orientationPauliProduct q)ᴴ =
      orientationProduct (fun i => orientationPauli (q i) * A i * (orientationPauli (q i))ᴴ) := by
  change orientationProduct (fun i => orientationPauli (q i)) * orientationProduct A *
    (orientationProduct (fun i => orientationPauli (q i)))ᴴ = _
  rw [cvqcPrivate12_orientationProduct_adjoint, cvqcPrivate12_orientationProduct_mul, cvqcPrivate12_orientationProduct_mul]

/-- The ordered quantum factors of the pre-existing majority input stay
fixed when transposition is resolved into a finite independent Pauli choice. -/
theorem minorityOrientation_signed_tensor {I : Type*} [Fintype I] [DecidableEq I]
    (U : Finset I) (A : I → Matrix Bool Bool ℂ) :
    orientationProduct (fun i => if i ∈ U then (A i)ᵀ else A i) =
      (1 / 2 : ℂ)^U.card • ∑ q : U → Fin 4, (∏ i : U, orientationPauliSign (q i)) •
        orientationProduct fun i => if h : i ∈ U then
          orientationPauli (q ⟨i, h⟩) * A i * (orientationPauli (q ⟨i, h⟩))ᴴ else A i := by
  ext x y
  let a i := A i (x i) (y i)
  let p (i : U) (q : Fin 4) := (orientationPauli q * A i * (orientationPauli q)ᴴ) (x i) (y i)
  let residue := ∏ i ∈ Finset.univ \ U, a i
  have hLocal (i : U) : (A i)ᵀ (x i) (y i) = (1 / 2 : ℂ) * ∑ q : Fin 4, orientationPauliSign q * p i q := by
    have h := congrArg (fun M : Matrix Bool Bool ℂ => M (x i) (y i)) (orientationPauli_transpose (A i))
    simpa only [show (2 : ℂ) * (1 / 4) = 1 / 2 by norm_num, Matrix.smul_apply, smul_eq_mul,
      Matrix.sum_apply, p] using h
  have hProd (f : I → Matrix Bool Bool ℂ) (hOutside : ∀ i, i ∉ U → f i = A i) :
      orientationProduct f x y = residue * ∏ i : U, f i (x i) (y i) := by
    let g (i : I) : ℂ := f i (x i) (y i)
    change (∏ i, g i) = residue * ∏ i : U, g i
    rw [Finset.prod_coe_sort, ← Finset.prod_sdiff (Finset.subset_univ U)]
    congr 1
    apply Finset.prod_congr rfl
    intro i hi
    exact congrArg (fun M : Matrix Bool Bool ℂ => M (x i) (y i)) (hOutside i (Finset.mem_sdiff.mp hi).2)
  rw [hProd _ (fun i hi => if_neg hi)]
  simp only [if_pos, Subtype.property, hLocal, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_coe]
  rw [Fintype.prod_sum, Finset.mul_sum]
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q _
  rw [hProd _ (fun i hi => dif_neg hi)]
  simp only [dif_pos, Subtype.property, Finset.prod_mul_distrib, p]
  ring

private theorem cvqcPrivate12_minority_padding_scalar (t m : ℕ) (hm : m ≤ t) :
    (2 : ℂ)^t * ((4 : ℂ)^t)⁻¹ * ((2 : ℂ)^m / (2 : ℂ)^t * (4 : ℂ)^(t - m)) = (1 / 2 : ℂ)^m := by
  have ht : (4 : ℂ)^t = 4^m * 4^(t - m) := by rw [← pow_add, Nat.add_sub_of_le hm]
  calc
    _ = (2 : ℂ)^m * (4 : ℂ)^(t - m) / 4^t := by field_simp
    _ = (2 : ℂ)^m / 4^m := by rw [ht]; field_simp
    _ = _ := by rw [← div_pow]; norm_num

/-- Unused independent Pauli samples can be retained as padding. For every
branch the fixed outside factor is `2^t`; its individual mass scale is
`2^|U| / 2^t`, precisely the factor absorbed by the Kraus operators. -/
theorem minorityOrientation_padded_tensor {I : Type*} [Fintype I] [DecidableEq I]
    (t : ℕ) (U : Finset I) (ht : U.card ≤ t) (A : I → Matrix Bool Bool ℂ) :
    let term (q : U → Fin 4) := (∏ i : U, orientationPauliSign (q i)) •
      orientationProduct (fun i => if h : i ∈ U then
        orientationPauli (q ⟨i, h⟩) * A i * (orientationPauli (q ⟨i, h⟩))ᴴ else A i)
    orientationProduct (fun i => if i ∈ U then (A i)ᵀ else A i) =
      (2 : ℂ)^t • (((4 : ℂ)^t)⁻¹ • ∑ q : (U → Fin 4) × (Fin (t - U.card) → Fin 4),
        ((2 : ℂ)^U.card / (2 : ℂ)^t) • term q.1) := by
  let term (q : U → Fin 4) := (∏ i : U, orientationPauliSign (q i)) •
    orientationProduct (fun i => if h : i ∈ U then
      orientationPauli (q ⟨i, h⟩) * A i * (orientationPauli (q ⟨i, h⟩))ᴴ else A i)
  change _ = (2 : ℂ)^t • (((4 : ℂ)^t)⁻¹ • ∑ q : (U → Fin 4) × (Fin (t - U.card) → Fin 4),
    ((2 : ℂ)^U.card / (2 : ℂ)^t) • term q.1)
  rw [minorityOrientation_signed_tensor, Fintype.sum_prod_type]
  change (1 / 2 : ℂ)^U.card • (∑ q, term q) = _
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℂ, Nat.cast_pow, Nat.cast_ofNat]
  simp_rw [smul_smul, mul_comm ((4 : ℂ)^(t - U.card))]
  rw [← Finset.smul_sum, smul_smul, cvqcPrivate12_minority_padding_scalar t U.card ht]

/-- Every branch uses the same public-length Pauli tape. Only its first
`U.card` samples are read, even when another branch has a different minority. -/
noncomputable def minorityOrientationTape {I : Type*} {t : ℕ} (U : Finset I) (h : U.card ≤ t) :
    (Fin t → Fin 4) ≃ ((U → Fin 4) × (Fin (t - U.card) → Fin 4)) :=
  let used : U ≃ Fin U.card := (Fintype.equivFin U).trans (finCongr (Fintype.card_coe U))
  let wires : U ⊕ Fin (t - U.card) ≃ Fin t :=
    (used.sumCongr (Equiv.refl _)).trans (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le h)))
  (wires.symm.arrowCongr (Equiv.refl _)).trans (Equiv.sumArrowEquivProdArrow U (Fin (t - U.card)) (Fin 4))

theorem minorityOrientation_fixed_tape_tensor {I : Type*} [Fintype I] [DecidableEq I]
    (t : ℕ) (U : Finset I) (ht : U.card ≤ t) (A : I → Matrix Bool Bool ℂ) :
    let qOf (tape : Fin t → Fin 4) := (minorityOrientationTape U ht tape).1
    orientationProduct (fun i => if i ∈ U then (A i)ᵀ else A i) =
      (2 : ℂ)^t • (((4 : ℂ)^t)⁻¹ • ∑ tape : Fin t → Fin 4,
        ((2 : ℂ)^U.card / (2 : ℂ)^t) • (∏ i : U, orientationPauliSign (qOf tape i)) •
          orientationProduct (fun i => if h : i ∈ U then
            orientationPauli (qOf tape ⟨i, h⟩) * A i * (orientationPauli (qOf tape ⟨i, h⟩))ᴴ else A i)) := by
  let branch (q : (U → Fin 4) × (Fin (t - U.card) → Fin 4)) :=
    ((2 : ℂ)^U.card / (2 : ℂ)^t) • (∏ i : U, orientationPauliSign (q.1 i)) •
      orientationProduct (fun i => if h : i ∈ U then
        orientationPauli (q.1 ⟨i, h⟩) * A i * (orientationPauli (q.1 ⟨i, h⟩))ᴴ else A i)
  change _ = (2 : ℂ)^t • (((4 : ℂ)^t)⁻¹ • ∑ tape : Fin t → Fin 4, branch (minorityOrientationTape U ht tape))
  rw [Equiv.sum_comp (minorityOrientationTape U ht) branch]
  exact minorityOrientation_padded_tensor t U ht A

/-- The minority correction acts on the supplied computation registers as
one ciphertext-level Pauli from the common tape. Pristine sites receive the
identity Pauli even when their basis request depends on previous reports. -/
theorem minorityOrientation_tape_conjugation {I : Type*} [Fintype I] [DecidableEq I]
    (t : ℕ) (U : Finset I) (ht : U.card ≤ t) (A : I → Matrix Bool Bool ℂ) :
    let qOf (tape : Fin t → Fin 4) := (minorityOrientationTape U ht tape).1
    let Q (tape : Fin t → Fin 4) := orientationPauliProduct fun i => if h : i ∈ U then qOf tape ⟨i, h⟩ else 0
    orientationProduct (fun i => if i ∈ U then (A i)ᵀ else A i) =
      (2 : ℂ)^t • (((4 : ℂ)^t)⁻¹ • ∑ tape : Fin t → Fin 4,
        ((2 : ℂ)^U.card / (2 : ℂ)^t) • (∏ i : U, orientationPauliSign (qOf tape i)) •
          (Q tape * orientationProduct A * (Q tape)ᴴ)) := by
  dsimp only
  rw [minorityOrientation_fixed_tape_tensor t U ht A]
  have hTape (tape : Fin t → Fin 4) :
      (fun i => orientationPauli (if h : i ∈ U then (minorityOrientationTape U ht tape).1 ⟨i, h⟩ else 0) *
        A i * (orientationPauli (if h : i ∈ U then (minorityOrientationTape U ht tape).1 ⟨i, h⟩ else 0))ᴴ) =
      (fun i => if h : i ∈ U then orientationPauli ((minorityOrientationTape U ht tape).1 ⟨i, h⟩) * A i *
        (orientationPauli ((minorityOrientationTape U ht tape).1 ⟨i, h⟩))ᴴ else A i) := by
    funext i
    by_cases hi : i ∈ U
    · simp only [dif_pos hi]
    · simp only [dif_neg hi, show orientationPauli 0 = 1 from rfl, Matrix.conjTranspose_one, Matrix.one_mul,
        Matrix.mul_one]
  simp only [orientationPauliProduct_conjugation, hTape]

theorem orientationPauliProduct_unitary {I : Type*} [Fintype I] [DecidableEq I] (q : I → Fin 4) :
    orientationPauliProduct q * (orientationPauliProduct q)ᴴ = 1 := by
  classical
  ext x y
  simp only [orientationPauliProduct, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.of_apply, star_prod, ← Finset.prod_mul_distrib]
  let term (i : I) (b : Bool) := orientationPauli (q i) (x i) b * star (orientationPauli (q i) (y i) b)
  have h (i : I) : (∑ b : Bool, term i b) = (1 : Matrix Bool Bool ℂ) (x i) (y i) := by
    simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply] using
      congrArg (fun X : Matrix Bool Bool ℂ => X (x i) (y i)) (orientationPauli_unitary (q i))
  change (∑ z : I → Bool, ∏ i, term i (z i)) = _
  rw [← Fintype.prod_sum]
  simp only [h]
  by_cases hxy : x = y
  · subst y
    simp
  · rw [Matrix.one_apply_ne hxy]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hxy
    exact Finset.prod_eq_zero (Finset.mem_univ i) (Matrix.one_apply_ne hi)

/-- The minority Pauli leaves the maximally mixed computation reference
and the arbitrary auxiliary density unchanged. -/
theorem orientationPauliProduct_reference {I E : Type*} [Fintype I] [Fintype E] [DecidableEq I] [DecidableEq E]
    (q : I → Fin 4) (aux : Matrix E E ℂ) :
    let R := I → Bool
    let Ω := ((1 / (Fintype.card R : ℂ)) • (1 : Matrix R R ℂ)) ⊗ₖ aux
    let Q := orientationPauliProduct q ⊗ₖ (1 : Matrix E E ℂ)
    Q * Ω * Qᴴ = Ω := by
  dsimp only
  simp only [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul, Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul, orientationPauliProduct_unitary]

/-- Minority transpose padding rescales the physical Kraus branches by
at most one. For every fixed Pauli sample the original joint reference
budget therefore survives unchanged. -/
theorem minorityOrientation_reference_budget {I E B S : Type*}
    [Fintype I] [Fintype E] [Fintype B] [Fintype S] [DecidableEq I] [DecidableEq E] [DecidableEq B]
    (aux : Matrix E E ℂ) (K : S → Matrix B ((I → Bool) × E) ℂ)
    (t : ℕ) (count : S → ℕ) (hCount : ∀ s, count s ≤ t) (q : S → I → Fin 4)
    (haux : aux.PosSemidef)
    (hBudget : ∑ s, refMass (((1 / (Fintype.card (I → Bool) : ℂ)) •
      (1 : Matrix (I → Bool) (I → Bool) ℂ)) ⊗ₖ aux) (K s) ≤ 1) :
    let Ω := ((1 / (Fintype.card (I → Bool) : ℂ)) • (1 : Matrix (I → Bool) (I → Bool) ℂ)) ⊗ₖ aux
    let Q s := orientationPauliProduct (q s) ⊗ₖ (1 : Matrix E E ℂ)
    (∑ s, refMass Ω (Real.sqrt (2 ^ count s / (2 : ℝ)^t) • (K s * Q s))) ≤ 1 := by
  dsimp only
  let Ω := ((1 / (Fintype.card (I → Bool) : ℂ)) • (1 : Matrix (I → Bool) (I → Bool) ℂ)) ⊗ₖ aux
  let Q s := orientationPauliProduct (q s) ⊗ₖ (1 : Matrix E E ℂ)
  have hΩ : Ω.PosSemidef := by
    apply Matrix.PosSemidef.kronecker _ haux
    have h : (0 : ℝ) ≤ 1 / (Fintype.card (I → Bool) : ℝ) := by positivity
    rw [← show ((1 / (Fintype.card (I → Bool) : ℝ) : ℝ) : ℂ) = 1 / (Fintype.card (I → Bool) : ℂ) by push_cast; rfl]
    exact Matrix.PosSemidef.one.smul (α := ℂ) (by exact_mod_cast h)
  refine le_trans (Finset.sum_le_sum fun s _ => ?_) hBudget
  change refMass Ω (Real.sqrt (2 ^ count s / (2 : ℝ)^t) • (K s * Q s)) ≤ refMass Ω (K s)
  have hRatio : 0 ≤ (2 : ℝ)^count s / 2^t := by positivity
  have hRatio' : (2 : ℝ)^count s / 2^t ≤ 1 :=
    div_le_one_of_le₀ (pow_le_pow_right₀ (by norm_num) (hCount s)) (by positivity)
  have hRef : refMass Ω (K s * Q s) = refMass Ω (K s) := by
    unfold refMass
    have hQ : Q s * Ω * (Q s)ᴴ = Ω := orientationPauliProduct_reference (q s) aux
    have hEq : K s * Q s * Ω * (K s * Q s)ᴴ = K s * (Q s * Ω * (Q s)ᴴ) * (K s)ᴴ := by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [hEq, hQ]
  have hMass : 0 ≤ refMass Ω (K s) := by
    simpa only [refMass, Matrix.one_mul] using
      physicalCrossTerm_self_nonneg 1 Ω Matrix.PosSemidef.one hΩ (K s)
  change refMass Ω ((↑(Real.sqrt (2 ^ count s / (2 : ℝ)^t)) : ℂ) • (K s * Q s)) ≤ refMass Ω (K s)
  rw [refMass_real_smul, Real.sq_sqrt hRatio, hRef]
  exact mul_le_of_le_one_left hMass hRatio'

/-- The same fixed-tape normalization persists under the preparation Fourier
transform, even though each Kraus record uses its own minority sites. -/
theorem minorityOrientation_fourier_budget {I E B S G : Type*}
    [Fintype I] [Fintype E] [Fintype B] [Fintype S] [Fintype G] [AddCommGroup G]
    [DecidableEq I] [DecidableEq E] [DecidableEq B]
    (aux : Matrix E E ℂ) (K : G → S → Matrix B ((I → Bool) × E) ℂ)
    (t : ℕ) (count : S → ℕ) (hCount : ∀ s, count s ≤ t) (q : S → I → Fin 4)
    (haux : aux.PosSemidef) :
    let Ω := ((1 / (Fintype.card (I → Bool) : ℂ)) • (1 : Matrix (I → Bool) (I → Bool) ℂ)) ⊗ₖ aux
    let Q s := orientationPauliProduct (q s) ⊗ₖ (1 : Matrix E E ℂ)
    let L s (u : G) := Real.sqrt (2 ^ count s / (2 : ℝ)^t) • (K u s * Q s)
    (∀ u, ∑ s, refMass Ω (K u s) ≤ 1) →
      (∑ s, ∑ χ : AddChar G ℂ, refMass Ω (instrumentFourierCoeff (L s) χ)) ≤ 1 := by
  dsimp only
  intro hBudget
  simp_rw [instrumentFourier_parseval]
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hCard : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  calc
    _ ≤ (Fintype.card G : ℝ)⁻¹ * ∑ _ : G, (1 : ℝ) := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ => ?_) (by positivity)
      exact minorityOrientation_reference_budget aux (K u) t count hCount q haux (hBudget u)
    _ = 1 := by simp [hCard]

/-- Global conjugation preserves the recorded probability of every complete
branch, including the entire quantum prover strategy and residual state. -/
theorem refMass_conjugated_branch {A B : Type*} [Fintype A] [Fintype B]
    (Ω : Matrix A A ℂ) (K : Matrix B A ℂ) :
    refMass (Ω.map star) K = refMass Ω (K.map star) := by
  let f := starRingEnd ℂ
  have hQ : (Kᴴ).map f = (K.map f)ᴴ := by
    ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.map_apply]
    rfl
  have hM : (Ω.map f).map f = Ω := by
    ext i j
    simp only [Matrix.map_apply]
    exact star_star _
  have h : (K * Ω.map f * Kᴴ).map f = K.map f * Ω * (K.map f)ᴴ := by
    rw [Matrix.map_mul (f := f), Matrix.map_mul (f := f), hM, hQ]
  have hTrace (X : Matrix B B ℂ) : ((X.map f).trace).re = X.trace.re := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.map_apply, Complex.re_sum]
    exact Finset.sum_congr rfl fun i _ => Complex.conj_re (X i i)
  exact (hTrace _).symm.trans (congrArg (fun X : Matrix B B ℂ => X.trace.re) h)

end QSampVerif

end


