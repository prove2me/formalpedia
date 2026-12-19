-- Prove2me | Definitions.hex_6f.hex_84.Def_CVQC_QuantumCircuits_17325b4176
-- name    : CVQC_QuantumCircuits_17325b4176
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T16:51:45.206221+00:00
-- url     : https://prove2.me/theorems/6f845ca7-ac4d-54d4-927e-702a2d42cd3b
-- title:
--   Retained Defect Dispatch
-- statement:
--   - **Retained Defect Dispatch.** Every branch reads literal control data outside the shared target register. The scratch space is restored before the next dispatched gate.
--   - **Marked Measurement.** The physical binary measurement deposits its result in the same wire read by the reversible failure and abort record.
--   - **Marked Continuation.** The ideal branch averages the eighteen data Paulis and dephases the orientation flag with an independent fair bit.
--   - **Word Record Layout.** All words in a table can share one immutable binary record and the same clean workspace. Their data registers are disjoint from both.
--
--   The corresponding formal source files are [Lem_QSampVerif_NativeRetainedDefectDispatch](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeRetainedDefectDispatch.lean), [Lem_QSampVerif_NativeMarkedMeasurement](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeMarkedMeasurement.lean), [Lem_QSampVerif_NativeMarkedContinuation](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeMarkedContinuation.lean), [Lem_QSampVerif_NativeWordRecordLayout](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeWordRecordLayout.lean), [Lem_QSampVerif_NativeMarkedFamilyReadout](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeMarkedFamilyReadout.lean), [Lem_QSampVerif_NativeAdaptiveTerminalEffect](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeAdaptiveTerminalEffect.lean), [Lem_QSampVerif_PreparationProductReset](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_PreparationProductReset.lean), [Lem_QSampVerif_NativeDistillationDecodedReport](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeDistillationDecodedReport.lean), [Lem_QSampVerif_NativeFourTreeRootDensity](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeFourTreeRootDensity.lean), [Lem_QSampVerif_NativeFourForest](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeFourForest.lean), [Lem_QSampVerif_NativeFourForestLeaf](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeFourForestLeaf.lean), [Lem_QSampVerif_NativeFourForestSelection](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeFourForestSelection.lean), [Lem_QSampVerif_NativePreparedBlockComposition](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativePreparedBlockComposition.lean), [Lem_QSampVerif_NativePreparedBlockWeight](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativePreparedBlockWeight.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeRetainedDefectDispatch.lean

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

import Definitions.hex_01.hex_af.Def_CVQC_StatePreparation_e71d9faf9f
import Definitions.hex_89.hex_b7.Def_CVQC_QuantumCircuits_0d0b3c14ad
import Definitions.hex_63.hex_59.Def_CVQC_QuantumCircuits_0e8aa9c30b
import Definitions.hex_34.hex_a5.Def_CVQC_QuantumCircuits_c688efc220
import Definitions.hex_d9.hex_5f.Def_CVQC_StatePreparation_528ec181bd
import Definitions.hex_0b.hex_55.Def_CVQC_StatePreparation_c38c26c3f8
import Definitions.hex_13.hex_b6.Def_CVQC_StatePreparation_e217c9ddf7
import Definitions.hex_fd.hex_eb.Def_CVQC_QuantumCircuits_949a55f791
import Definitions.hex_f5.hex_cf.Def_CVQC_QuantumCircuits_0911e200bc
import Definitions.hex_8f.hex_66.Def_CVQC_StatePreparation_92f6f44c01
import Definitions.hex_23.hex_28.Def_CVQC_GraphState_0ae491a5fc
import Definitions.hex_00.hex_b5.Def_CVQC_GraphState_db19dbc7b5
import Definitions.hex_f7.hex_ed.Def_CVQC_QuantumCircuits_d1ce3bc019
import Definitions.hex_05.hex_e0.Def_CVQC_Protocol_d53fdb115b
import Definitions.hex_51.hex_cd.Def_CVQC_QuantumCircuits_6600a8c027
import Definitions.hex_00.hex_e0.Def_CVQC_QuantumCircuits_aa96dd9678


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeRetainedDefectDispatch


set_option autoImplicit false

namespace QSampVerif.NativeWordDispatch

open QAlgorithms QAlgorithms.Complexity NativeLiteralMatch

/-- Every branch reads literal control data outside the shared target
register. The scratch space is restored before the next dispatched gate. -/
structure Layout (A : Type*) (n m : ℕ) where
  data : Fin n ↪ Fin m
  branch : A → NativeLiteralMatch.Layout m
  targetOff : ∀ a, (branch a).target ∉ Set.range data
  zeroOff : ∀ a, (branch a).zero ∉ Set.range data
  flagsOff : ∀ a j, (branch a).flags j ∉ Set.range data
  patternOff : ∀ a t, t ∈ (branch a).pattern → t.1 ∉ Set.range data

private theorem cvqcPrivate1_embed_support_off {n m : ℕ} (e : Fin n ↪ Fin m) (g : Instr n)
    (i : Fin m) (hi : i ∉ Set.range e) : i ∉ (Steane.embedInstr e g).support := by
  rw [show (Steane.embedInstr e g).support = g.support.map e by
    cases g <;> simp [Steane.embedInstr, Instr.support]]
  intro hi'
  obtain ⟨j, _, h⟩ := Finset.mem_map.mp hi'
  exact hi ⟨j, h⟩

private def cvqcPrivate1_matchedWord {A : Type*} {n m : ℕ}
    (L : Layout A n m) (a : A) (word : List (Instr n)) : List (MatchedInstruction m) :=
  word.map fun g =>
    { layout := L.branch a
      gate := Steane.embedInstr L.data g
      targetFree := cvqcPrivate1_embed_support_off _ _ _ (L.targetOff a)
      zeroFree := cvqcPrivate1_embed_support_off _ _ _ (L.zeroOff a)
      flagsFree := fun j => cvqcPrivate1_embed_support_off _ _ _ (L.flagsOff a j)
      patternFree := fun t ht => cvqcPrivate1_embed_support_off _ _ _ (L.patternOff a t ht) }

private def cvqcPrivate1_table {A : Type*} {n m : ℕ}
    (L : Layout A n m) (cases : List A) (words : A → List (Instr n)) : List (MatchedInstruction m) :=
  cases.flatMap fun a => cvqcPrivate1_matchedWord L a (words a)

/-- A finite list of possible instructions is looked up on immutable
quantum record wires, using a single shared data register. -/
def circuit {A : Type*} {n m : ℕ}
    (L : Layout A n m) (cases : List A) (words : A → List (Instr n)) : Layered m :=
  tableCircuit (cvqcPrivate1_table L cases words)

private theorem cvqcPrivate1_selectedGates_matchedWord {A : Type*} {n m : ℕ}
    (L : Layout A n m) (a : A) (word : List (Instr n)) (x : Qubits m) :
    selectedGates (cvqcPrivate1_matchedWord L a word) x =
      if patternMatches (L.branch a) x then word.map (Steane.embedInstr L.data) else [] := by
  induction word with
  | nil => simp [selectedGates, cvqcPrivate1_matchedWord]
  | cons g gs ih =>
    by_cases h : patternMatches (L.branch a) x <;>
      simp [selectedGates, cvqcPrivate1_matchedWord, h] at ih ⊢

private theorem cvqcPrivate1_selectedGates_append {m : ℕ} (s t : List (MatchedInstruction m)) (x : Qubits m) :
    selectedGates (s ++ t) x = selectedGates s x ++ selectedGates t x := by
  simp [selectedGates]

private theorem cvqcPrivate1_selectedGates_table {A : Type*} [DecidableEq A] {n m : ℕ}
    (L : Layout A n m) (cases : List A) (hDistinct : cases.Nodup)
    (words : A → List (Instr n)) (x : Qubits m) (selected : Option A)
    (hMatch : ∀ a ∈ cases, patternMatches (L.branch a) x = decide (selected = some a)) :
    selectedGates (cvqcPrivate1_table L cases words) x =
      selected.elim [] (fun a => if a ∈ cases then (words a).map (Steane.embedInstr L.data) else []) := by
  induction cases with
  | nil => cases selected <;> simp [selectedGates, cvqcPrivate1_table]
  | cons k ks ih =>
    obtain ⟨hNot, hNodup⟩ := List.nodup_cons.mp hDistinct
    have hHead := hMatch k List.mem_cons_self
    have hTail := ih hNodup (fun a ha => hMatch a (List.mem_cons_of_mem _ ha))
    change selectedGates (cvqcPrivate1_matchedWord L k (words k) ++ cvqcPrivate1_table L ks words) x = _
    rw [cvqcPrivate1_selectedGates_append, cvqcPrivate1_selectedGates_matchedWord, hHead, hTail]
    cases selected with
    | none => rfl
    | some a =>
      by_cases h : a = k
      · subst a
        simp [hNot]
      · simp [h, List.mem_cons]

/-- The native table acts coherently as the unique selected word on the
current record fiber, or as identity for a disabled record. -/
theorem circuit_apply {A : Type*} [DecidableEq A] {n m : ℕ}
    (L : Layout A n m) (cases : List A) (hDistinct : cases.Nodup) (words : A → List (Instr n))
    (dirtySpace : Qubits m → Prop)
    (hSpace : ∀ a ∈ cases, ∀ x, dirtySpace x ↔ dirty (L.branch a) x ∨ x (L.branch a).target = true)
    (ψ : QState m) (hψ : ∀ x, dirtySpace x → ψ x = 0) (x : Qubits m) (hx : ¬dirtySpace x)
    (selected : Option A) (hMatch : ∀ a ∈ cases, patternMatches (L.branch a) x = decide (selected = some a)) :
    runLayered (circuit L cases words) ψ x =
      match selected with
      | none => ψ x
      | some a => if a ∈ cases then runLayer ((words a).map (Steane.embedInstr L.data)) ψ x else ψ x := by
  have mem (g : MatchedInstruction m) (hg : g ∈ cvqcPrivate1_table L cases words) :
      ∃ a ∈ cases, ∃ j ∈ words a, g.layout = L.branch a ∧ g.gate = Steane.embedInstr L.data j := by
    obtain ⟨a, ha, hWord⟩ := List.mem_flatMap.mp hg
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hWord
    exact ⟨a, ha, j, hj, rfl, rfl⟩
  have hSpace' : ∀ g ∈ cvqcPrivate1_table L cases words, ∀ y, dirtySpace y ↔ dirty g.layout y ∨ y g.layout.target = true := by
    intro g hg y
    obtain ⟨a, ha, _, _, hSame, _⟩ := mem g hg
    rw [hSame]
    exact hSpace a ha y
  have hData : ∀ a ∈ cvqcPrivate1_table L cases words, ∀ b ∈ cvqcPrivate1_table L cases words,
      ∀ t ∈ a.layout.pattern, t.1 ∉ b.gate.support := by
    intro a ha b hb t ht
    obtain ⟨i, _, _, _, hA, _⟩ := mem a ha
    obtain ⟨_, _, g, _, _, hB⟩ := mem b hb
    rw [hA] at ht
    rw [hB]
    exact cvqcPrivate1_embed_support_off _ g t.1 (L.patternOff i t ht)
  rw [circuit, run_tableCircuit _ dirtySpace hSpace' hData ψ hψ x hx, cvqcPrivate1_selectedGates_table L cases hDistinct words x selected hMatch]
  cases selected with
  | none => rfl
  | some a => by_cases ha : a ∈ cases <;> simp [ha, runLayer]

/-- A compiled dispatch restores its shared clean workspace and cannot
produce amplitude outside an incoming spectator fiber, regardless of
the values on its literal control inputs. -/
theorem circuit_support {A : Type*} {n m : ℕ}
    (L : Layout A n m) (cases : List A) (words : A → List (Instr n)) (dirtySpace : Qubits m → Prop)
    (hSpace : ∀ a ∈ cases, ∀ x, dirtySpace x ↔ dirty (L.branch a) x ∨ x (L.branch a).target = true)
    (ψ : QState m) (hInit : ∀ x, dirtySpace x → ψ x = 0) (x : Qubits m) :
    (dirtySpace x ∨ ∀ y, ψ (Steane.replaceBits L.data x y) = 0) → runLayered (circuit L cases words) ψ x = 0 := by
  have hMem (g : MatchedInstruction m) (hg : g ∈ cvqcPrivate1_table L cases words) :
      ∃ a ∈ cases, ∃ j ∈ words a, g.layout = L.branch a ∧ g.gate = Steane.embedInstr L.data j := by
    obtain ⟨a,ha,hWord⟩ := List.mem_flatMap.mp hg
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hWord
    exact ⟨a,ha,j,hj,rfl,rfl⟩
  have hShared (g : MatchedInstruction m) (hg : g ∈ cvqcPrivate1_table L cases words) (y : Qubits m) :
      dirtySpace y ↔ dirty g.layout y ∨ y g.layout.target = true := by
    obtain ⟨a,ha,_,_,hLayout,_⟩ := hMem g hg
    rw [hLayout]
    exact hSpace a ha y
  intro hZero
  by_cases hd : dirtySpace x
  · exact tableCircuit_clean _ dirtySpace hShared ψ hInit x hd
  · have hInput := hZero.resolve_left hd
    have hData (a) (ha : a ∈ cvqcPrivate1_table L cases words) (b) (hb : b ∈ cvqcPrivate1_table L cases words)
        (t : Fin m × Bool) (ht : t ∈ a.layout.pattern) : t.1 ∉ b.gate.support := by
      obtain ⟨i,_,_,_,hA,_⟩ := hMem a ha
      obtain ⟨_,_,g,_,_,hB⟩ := hMem b hb
      rw [hA] at ht
      rw [hB]
      exact cvqcPrivate1_embed_support_off _ g t.1 (L.patternOff i t ht)
    have hSelected (slots : List A) : selectedGates (cvqcPrivate1_table L slots words) x =
        (slots.flatMap fun a => if patternMatches (L.branch a) x then words a else []).map (Steane.embedInstr L.data) := by
      induction slots with
      | nil => rfl
      | cons a slots ih =>
        change selectedGates (cvqcPrivate1_matchedWord L a (words a) ++ cvqcPrivate1_table L slots words) x = _
        rw [cvqcPrivate1_selectedGates_append,cvqcPrivate1_selectedGates_matchedWord,ih]
        cases h : patternMatches (L.branch a) x <;> simp [h]
    rw [circuit,run_tableCircuit _ dirtySpace hShared hData ψ hInit x hd,hSelected]
    change runLayered (Steane.embedCircuit L.data
      [(cases.flatMap fun a => if patternMatches (L.branch a) x then words a else [])]) ψ x = _
    rw [Steane.runEmbedded_apply,funext hInput,Steane.runLayered_zero]

theorem circuit_valid {A : Type*} {n m : ℕ} (L : Layout A n m) (cases : List A) (words : A → List (Instr n)) :
    ∀ l ∈ circuit L cases words, LayerOk l := tableCircuit_valid _

theorem circuit_numInstr_le {A : Type*} {n m : ℕ} (L : Layout A n m) (cases : List A)
    (words : A → List (Instr n)) (wordBound recordBound : ℕ)
    (hWord : ∀ a ∈ cases, (words a).length ≤ wordBound)
    (hRecord : ∀ a ∈ cases, (L.branch a).pattern.length ≤ recordBound) :
    numInstr (circuit L cases words) ≤
      (cases.length * wordBound) * (2 * (2 + 35 * (126 * (recordBound + 1) + 92)) + 75) := by
  have hTableRecord (g : MatchedInstruction m) (h : g ∈ cvqcPrivate1_table L cases words) :
      g.layout.pattern.length ≤ recordBound := by
    obtain ⟨a, ha, hg⟩ := List.mem_flatMap.mp h
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hg
    exact hRecord a ha
  have hSize : (cvqcPrivate1_table L cases words).length ≤ cases.length * wordBound := by
    clear hTableRecord hRecord recordBound
    induction cases with
    | nil => simp [cvqcPrivate1_table]
    | cons a rest ih =>
      change (cvqcPrivate1_matchedWord L a (words a) ++ cvqcPrivate1_table L rest words).length ≤ (rest.length + 1) * wordBound
      rw [List.length_append, Nat.add_mul, Nat.one_mul, Nat.add_comm (rest.length * wordBound) wordBound]
      exact Nat.add_le_add (by simpa only [cvqcPrivate1_matchedWord, List.length_map] using hWord a List.mem_cons_self)
        (ih fun q hq => hWord q (List.mem_cons_of_mem _ hq))
  exact (tableCircuit_numInstr_le _ recordBound hTableRecord).trans (Nat.mul_le_mul_right _ hSize)

end QSampVerif.NativeWordDispatch
namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeFiniteChoice NativeLiteralMatch

/-- The question axes and decrypted answer determine the physical complete
G/B experiment. Both can be read from a computed private prefix record. -/
abbrev DefectSetting := (Fin 9 → Axis) × Qubits 9

private def cvqcPrivate1_defectDispatchWord (n : ℕ) (s : DefectSetting) : List (Instr (regularTagWidth n)) :=
  (defectCircuit (retainedDefectLayout n s.2) s.1).flatten

/-- Runtime selection of a complete retained G/B experiment from immutable
private axes, answer and activation controls. -/
def defectDispatchCircuit {n m : ℕ} (L : NativeWordDispatch.Layout DefectSetting (regularTagWidth n) m)
    (settings : List DefectSetting) : Layered m :=
  NativeWordDispatch.circuit L settings (cvqcPrivate1_defectDispatchWord n)

theorem defectDispatchCircuit_valid {n m : ℕ}
    (L : NativeWordDispatch.Layout DefectSetting (regularTagWidth n) m) (settings : List DefectSetting) :
    ∀ l ∈ defectDispatchCircuit L settings, LayerOk l :=
  NativeWordDispatch.circuit_valid _ _ _

private theorem cvqcPrivate1_defectDispatch_embed_flatten {p m : ℕ} (e : Fin p ↪ Fin m) (c : Layered p) :
    (Steane.embedCircuit e c).flatten = c.flatten.map (Steane.embedInstr e) := by
  induction c with
  | nil => rfl
  | cons l ls ih => simp [Steane.embedCircuit, List.flatten_cons, List.map_append]

theorem defectDispatchCircuit_apply {n m : ℕ}
    (L : NativeWordDispatch.Layout DefectSetting (regularTagWidth n) m)
    (settings : List DefectSetting) (hDistinct : settings.Nodup)
    (dirtySpace : Qubits m → Prop)
    (hSpace : ∀ a ∈ settings, ∀ x, dirtySpace x ↔ dirty (L.branch a) x ∨ x (L.branch a).target = true)
    (ψ : QState m) (hψ : ∀ x, dirtySpace x → ψ x = 0) (x : Qubits m) (hx : ¬dirtySpace x)
    (selected : Option DefectSetting) (hPresent : ∀ a, selected = some a → a ∈ settings)
    (hMatch : ∀ a ∈ settings, patternMatches (L.branch a) x = decide (selected = some a)) :
    runLayered (defectDispatchCircuit L settings) ψ x =
      match selected with
      | none => ψ x
      | some a => runLayered (Steane.embedCircuit L.data (defectCircuit (retainedDefectLayout n a.2) a.1)) ψ x := by
  rw [defectDispatchCircuit, NativeWordDispatch.circuit_apply L settings hDistinct (cvqcPrivate1_defectDispatchWord n) dirtySpace
    hSpace ψ hψ x hx selected hMatch]
  cases selected with
  | none => rfl
  | some a =>
    simp only
    rw [if_pos (hPresent a rfl), runLayered_eq_runLayer_flatten, cvqcPrivate1_defectDispatch_embed_flatten]
    rfl

private theorem cvqcPrivate1_defectDispatch_match_data_update {A : Type*} {n m : ℕ}
    (L : NativeWordDispatch.Layout A n m) (a : A) (x : Qubits m) (j : Fin n) (b : Bool) :
    patternMatches (L.branch a) (Function.update x (L.data j) b) = patternMatches (L.branch a) x := by
  apply Bool.eq_iff_iff.mpr
  simp only [patternMatches, List.all_eq_true]
  have hKeep (w : Fin m × Bool) (hw : w ∈ (L.branch a).pattern) :
      Function.update x (L.data j) b w.1 = x w.1 :=
    Function.update_of_ne (fun he => L.patternOff a w hw ⟨j, he.symm⟩) b x
  constructor <;> intro h w hw <;> simpa only [hKeep w hw] using h w hw

private theorem cvqcPrivate1_defectDispatch_space_data_update {A : Type*} {n m : ℕ}
    (L : NativeWordDispatch.Layout A n m) (settings : List A) (a : A) (ha : a ∈ settings)
    (dirtySpace : Qubits m → Prop)
    (hSpace : ∀ a ∈ settings, ∀ x, dirtySpace x ↔ dirty (L.branch a) x ∨ x (L.branch a).target = true)
    (x : Qubits m) (j : Fin n) (b : Bool) :
    dirtySpace (Function.update x (L.data j) b) ↔ dirtySpace x := by
  rw [hSpace a ha, hSpace a ha]
  have ht : (L.branch a).target ≠ L.data j := fun h => L.targetOff a ⟨j, h.symm⟩
  have hz : (L.branch a).zero ≠ L.data j := fun h => L.zeroOff a ⟨j, h.symm⟩
  have hf (k : Fin (((L.branch a).pattern ++ [((L.branch a).target, true)]).length + 1)) :
      (L.branch a).flags k ≠ L.data j := fun h => L.flagsOff a k ⟨j, h.symm⟩
  simp only [dirty, Function.update_of_ne ht, Function.update_of_ne hz, Function.update_of_ne (hf _)]

/-- On a fixed control fiber, a selected decoded answer performs both
Kraus projections. A disabled round never writes the fresh outcome. -/
theorem defectDispatchCircuit_slice {n m : ℕ}
    (L : NativeWordDispatch.Layout DefectSetting (regularTagWidth n) m)
    (settings : List DefectSetting) (hDistinct : settings.Nodup) (hSettings : settings ≠ [])
    (dirtySpace : Qubits m → Prop)
    (hSpace : ∀ a ∈ settings, ∀ x, dirtySpace x ↔ dirty (L.branch a) x ∨ x (L.branch a).target = true)
    (ψ : QState m) (hψ : ∀ x, dirtySpace x → ψ x = 0) (x : Qubits m) (hx : ¬dirtySpace x)
    (selected : Option DefectSetting) (hPresent : ∀ a, selected = some a → a ∈ settings)
    (hMatch : ∀ a ∈ settings, patternMatches (L.branch a) x = decide (selected = some a))
    (hClean : ∀ (y : Qubits (regularTagWidth n)) j,
      y (cleanWire (n + 1) regularTagCount j) = true → ψ (Steane.replaceBits L.data x y) = 0)
    (b : Bool) :
    let flag := retainedDefectWire n
    let y := x ∘ L.data
    let φ : QState (regularTagWidth n) := fun z => ψ (Steane.replaceBits L.data x z)
    runLayered (defectDispatchCircuit L settings) ψ (Function.update x (L.data flag) b) =
      match selected with
      | none => if b then 0 else φ (Function.update y flag false)
      | some s =>
        let good := applySiteEffects (retainedDefectLayout n s.2).rotation s.1 s.2 φ (List.finRange 9)
        (if b then good else φ - good) (Function.update y flag false) := by
  let flag := retainedDefectWire n
  let y := x ∘ L.data
  let z := Function.update x (L.data flag) b
  let φ : QState (regularTagWidth n) := fun a => ψ (Steane.replaceBits L.data x a)
  obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil settings hSettings
  have hSafe : ¬dirtySpace z :=
    fun h => hx ((cvqcPrivate1_defectDispatch_space_data_update L settings a ha dirtySpace hSpace x flag b).mp h)
  have hMatchZ (s : DefectSetting) (hs : s ∈ settings) :
      patternMatches (L.branch s) z = decide (selected = some s) :=
    (cvqcPrivate1_defectDispatch_match_data_update L s x flag b).trans (hMatch s hs)
  have hRead : z ∘ L.data = Function.update y flag b := by
    funext j
    by_cases h : j = flag
    · subst j
      exact (Function.update_self (L.data flag) b x).trans (Function.update_self flag b y).symm
    · exact (Function.update_of_ne (fun he => h (L.data.injective he)) b x).trans
        (Function.update_of_ne h b y).symm
  have hFiber : (fun a => ψ (Steane.replaceBits L.data z a)) = φ := by
    funext a
    apply congrArg ψ
    funext j
    by_cases h : j ∈ Set.range L.data
    · obtain ⟨i, rfl⟩ := h
      rw [Steane.replaceBits_inside, Steane.replaceBits_inside]
    · rw [Steane.replaceBits_outside _ _ _ _ h, Steane.replaceBits_outside _ _ _ _ h]
      exact Function.update_of_ne (fun he => h ⟨flag, he.symm⟩) b x
  have hReplace : Steane.replaceBits L.data x (z ∘ L.data) = z := by
    funext j
    by_cases h : j ∈ Set.range L.data
    · obtain ⟨i, rfl⟩ := h
      exact Steane.replaceBits_inside _ _ _ i
    · exact (Steane.replaceBits_outside _ _ _ _ h).trans
        (Function.update_of_ne (fun he => h ⟨flag, he.symm⟩) b x).symm
  change runLayered (defectDispatchCircuit L settings) ψ z = _
  rw [defectDispatchCircuit_apply L settings hDistinct dirtySpace hSpace ψ hψ z hSafe selected hPresent hMatchZ]
  cases selected with
  | none =>
    simp only
    have hZ : ψ z = φ (Function.update y flag b) := by
      rw [← hRead]
      exact (congrArg ψ hReplace).symm
    rw [hZ]
    cases b
    · rfl
    · exact hClean (Function.update y flag true) _ (Function.update_self flag true y)
  | some s =>
    simp only
    rw [Steane.runEmbedded_apply, hFiber, hRead]
    exact retainedDefectCircuit_slice s.1 s.2 φ hClean b y

/-- The private case pattern reads the activation bit, the three-bit
code of each source axis, and the nine decoded preparation bits. -/
abbrev DefectRecordWire := Fin 1 ⊕ ((Fin 9 × Fin 3) ⊕ Fin 9)

def defectRecordIndex : Fin 37 ≃ DefectRecordWire :=
  let sub : Fin (9 * 3 + 9) ≃ (Fin 9 × Fin 3) ⊕ Fin 9 :=
    finSumFinEquiv.symm.trans (Equiv.sumCongr finProdFinEquiv.symm (Equiv.refl _))
  (finSumFinEquiv.symm : Fin (1 + (9 * 3 + 9)) ≃ Fin 1 ⊕ Fin (9 * 3 + 9)).trans
    (Equiv.sumCongr (Equiv.refl _) sub)

def defectRecordBit (s : DefectSetting) : DefectRecordWire → Bool
  | .inl _ => true
  | .inr (.inl (j, k)) => (s.1 j).val.testBit k.val
  | .inr (.inr j) => s.2 j

private theorem cvqcPrivate1_defectAxisCode_injective : Function.Injective (fun a : Axis => fun j : Fin 3 => a.val.testBit j.val) := by
  intro a b h
  have h₀ := congrFun h (0 : Fin 3)
  have h₁ := congrFun h (1 : Fin 3)
  have h₂ := congrFun h (2 : Fin 3)
  clear h
  revert h₀ h₁ h₂
  fin_cases a <;> fin_cases b <;> decide

theorem defectRecordBit_injective : Function.Injective defectRecordBit := by
  intro s t h
  apply Prod.ext
  · funext j
    apply cvqcPrivate1_defectAxisCode_injective
    funext k
    exact congrFun h (.inr (.inl (j, k)))
  · funext j
    exact congrFun h (.inr (.inr j))

structure DefectRecordLayout (n m : ℕ) where
  data : Fin (regularTagWidth n) ↪ Fin m
  record : DefectRecordWire ↪ Fin m
  scratch : Fin 42 ↪ Fin m
  recordOff : ∀ i, record i ∉ Set.range data
  scratchOff : ∀ i, scratch i ∉ Set.range data
  recordScratch : ∀ i k, record i ≠ scratch k

private def DefectRecordLayout.cvqcPrivate1_pattern {n m : ℕ} (L : DefectRecordLayout n m) (s : DefectSetting) :
    List (Fin m × Bool) :=
  List.ofFn (fun j => (L.record (defectRecordIndex j), defectRecordBit s (defectRecordIndex j)))

private theorem DefectRecordLayout.cvqcPrivate1_pattern_mem {n m : ℕ} (L : DefectRecordLayout n m)
    (s : DefectSetting) (t : Fin m × Bool) (h : t ∈ L.cvqcPrivate1_pattern s) :
    ∃ j : DefectRecordWire, L.record j = t.1 := by
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp h
  exact ⟨defectRecordIndex i, rfl⟩

private def DefectRecordLayout.cvqcPrivate1_flag {n m : ℕ} (L : DefectRecordLayout n m) (s : DefectSetting) :
    Fin (((L.cvqcPrivate1_pattern s) ++ [(L.scratch 2, true)]).length + 1) ↪ Fin m where
  toFun j := L.scratch ⟨j.val + 3, by
    have hj := j.isLt
    simp [DefectRecordLayout.cvqcPrivate1_pattern] at hj
    omega⟩
  inj' := by
    intro a b e
    apply Fin.ext
    have he := congrArg (fun i : Fin 42 => i.val) (L.scratch.injective e)
    change a.val + 3 = b.val + 3 at he
    omega

private theorem DefectRecordLayout.cvqcPrivate1_flag_ne_initial {n m : ℕ} (L : DefectRecordLayout n m) (s : DefectSetting)
    (j : Fin (((L.cvqcPrivate1_pattern s) ++ [(L.scratch 2, true)]).length + 1)) (i : Fin 42) (h : i.val < 3) :
    L.cvqcPrivate1_flag s j ≠ L.scratch i := by
  intro e
  have he := congrArg (fun k : Fin 42 => k.val) (L.scratch.injective e)
  change j.val + 3 = i.val at he
  omega

def DefectRecordLayout.caseLayout {n m : ℕ} (L : DefectRecordLayout n m) (s : DefectSetting) :
    NativeLiteralMatch.Layout m where
  pattern := L.cvqcPrivate1_pattern s
  target := L.scratch 2
  zero := L.scratch 0
  borrow := L.scratch 1
  flags := L.cvqcPrivate1_flag s
  zero_ne_borrow := L.scratch.injective.ne (by decide)
  flags_ne_zero j := L.cvqcPrivate1_flag_ne_initial s j 0 (by decide)
  flags_ne_borrow j := L.cvqcPrivate1_flag_ne_initial s j 1 (by decide)
  data_ne_zero t ht := by
    rcases List.mem_append.mp ht with h | h
    · obtain ⟨i, hi⟩ := L.cvqcPrivate1_pattern_mem s t h
      rw [← hi]
      exact L.recordScratch i 0
    · rcases List.mem_singleton.mp h with rfl
      exact L.scratch.injective.ne (by decide)
  data_ne_borrow t ht := by
    rcases List.mem_append.mp ht with h | h
    · obtain ⟨i, hi⟩ := L.cvqcPrivate1_pattern_mem s t h
      rw [← hi]
      exact L.recordScratch i 1
    · rcases List.mem_singleton.mp h with rfl
      exact L.scratch.injective.ne (by decide)
  data_ne_flags t ht j := by
    rcases List.mem_append.mp ht with h | h
    · obtain ⟨i, hi⟩ := L.cvqcPrivate1_pattern_mem s t h
      rw [← hi]
      exact L.recordScratch i _
    · rcases List.mem_singleton.mp h with rfl
      exact (L.cvqcPrivate1_flag_ne_initial s j 2 (by decide)).symm
  pattern_ne_target t ht := by
    obtain ⟨i, hi⟩ := L.cvqcPrivate1_pattern_mem s t ht
    rw [← hi]
    exact L.recordScratch i 2

def DefectRecordLayout.dispatchLayout {n m : ℕ} (L : DefectRecordLayout n m) :
    NativeWordDispatch.Layout DefectSetting (regularTagWidth n) m where
  data := L.data
  branch := L.caseLayout
  targetOff _ := L.scratchOff 2
  zeroOff _ := L.scratchOff 0
  flagsOff _ _ := L.scratchOff _
  patternOff s t ht := by
    obtain ⟨i, hi⟩ := L.cvqcPrivate1_pattern_mem s t ht
    rw [← hi]
    exact L.recordOff i

theorem DefectRecordLayout.caseLayout_pattern_length {n m : ℕ} (L : DefectRecordLayout n m)
    (s : DefectSetting) : (L.caseLayout s).pattern.length = 37 := List.length_ofFn


theorem DefectRecordLayout.matches_iff {n m : ℕ} (L : DefectRecordLayout n m)
    (s : DefectSetting) (x : Qubits m) :
    patternMatches (L.caseLayout s) x = true ↔
      ∀ i, x (L.record i) = defectRecordBit s i := by
  change (L.cvqcPrivate1_pattern s).all (fun t => x t.1 == t.2) = true ↔ _
  simp only [List.all_eq_true, beq_iff_eq]
  constructor
  · intro h i
    let t := (L.record i, defectRecordBit s i)
    have ht : t ∈ L.cvqcPrivate1_pattern s := by
      apply List.mem_ofFn.mpr
      refine ⟨defectRecordIndex.symm i, ?_⟩
      rw [Equiv.apply_symm_apply]
    exact h t ht
  · intro h t ht
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ht
    exact h (defectRecordIndex i)

/-- The case table selects exactly the decoded axes and answer whenever the
physical activation bit is set. On inactive fibers every case is disabled. -/
theorem DefectRecordLayout.matches_selected {n m : ℕ} (L : DefectRecordLayout n m)
    (s decoded : DefectSetting) (x : Qubits m)
    (hDecoded : x (L.record (.inl 0)) = true → ∀ i : (Fin 9 × Fin 3) ⊕ Fin 9,
      x (L.record (.inr i)) = defectRecordBit decoded (.inr i)) :
    patternMatches (L.caseLayout s) x =
      decide ((if x (L.record (.inl 0)) then some decoded else none) = some s) := by
  apply Bool.eq_iff_iff.mpr
  rw [L.matches_iff, decide_eq_true_eq]
  by_cases hActive : x (L.record (.inl 0)) = true
  · simp only [hActive, if_true, Option.some.injEq]
    constructor
    · intro h
      apply defectRecordBit_injective
      funext i
      cases i with
      | inl j => rfl
      | inr j => exact (hDecoded hActive j).symm.trans (h (.inr j))
    · rintro rfl i
      cases i with
      | inl j =>
        have hj : j = 0 := Subsingleton.elim _ _
        subst j
        exact hActive
      | inr j => exact hDecoded hActive j
  · simp only [hActive, if_false, reduceCtorEq]
    exact ⟨fun h => hActive (h (.inl 0)), False.elim⟩

/-- The dispatcher keeps one common set of 39 clean comparison flags,
the clean synthesis wire, and the clean branch indicator. -/
def DefectRecordLayout.dirtySpace {n m : ℕ} (L : DefectRecordLayout n m) (x : Qubits m) : Prop :=
  (x (L.scratch 0) = true ∨ ∃ j : Fin 39, x (L.scratch ⟨j.val + 3, by omega⟩) = true) ∨
    x (L.scratch 2) = true

theorem DefectRecordLayout.dirtySpace_case {n m : ℕ} (L : DefectRecordLayout n m)
    (s : DefectSetting) (x : Qubits m) :
    L.dirtySpace x ↔ dirty (L.caseLayout s) x ∨ x (L.caseLayout s).target = true := by
  have hLen : (((L.cvqcPrivate1_pattern s) ++ [(L.scratch 2, true)]).length + 1) = 39 := by
    simp [DefectRecordLayout.cvqcPrivate1_pattern]
  have hFlags : (∃ j : Fin 39, x (L.scratch ⟨j.val + 3, by omega⟩) = true) ↔
      ∃ j, x (L.cvqcPrivate1_flag s j) = true := by
    constructor
    · rintro ⟨j, h⟩
      refine ⟨j.cast hLen.symm, ?_⟩
      exact h
    · rintro ⟨j, h⟩
      refine ⟨j.cast hLen, ?_⟩
      exact h
  change ((x (L.scratch 0) = true ∨ ∃ j : Fin 39, x (L.scratch ⟨j.val + 3, by omega⟩) = true) ∨
    x (L.scratch 2) = true) ↔
      (x (L.scratch 0) = true ∨ ∃ j, x (L.cvqcPrivate1_flag s j) = true) ∨ x (L.scratch 2) = true
  rw [hFlags]

def DefectRecordLayout.circuit {n m : ℕ} (L : DefectRecordLayout n m)
    (settings : List DefectSetting) : Layered m :=
  defectDispatchCircuit L.dispatchLayout settings

theorem DefectRecordLayout.circuit_valid {n m : ℕ} (L : DefectRecordLayout n m)
    (settings : List DefectSetting) : ∀ l ∈ L.circuit settings, LayerOk l :=
  defectDispatchCircuit_valid _ _

theorem DefectRecordLayout.circuit_occupied {n m : ℕ} (D : DefectRecordLayout n m)
    (settings : List DefectSetting) (ψ : QState m) (hClean : ∀ x, D.dirtySpace x → ψ x = 0)
    (y : Qubits m) (hy : runLayered (D.circuit settings) ψ y ≠ 0) :
    ∃ z : Qubits (regularTagWidth n), ψ (Steane.replaceBits D.data y z) ≠ 0 := by
  by_contra h
  push Not at h
  exact hy (NativeWordDispatch.circuit_support D.dispatchLayout settings (cvqcPrivate1_defectDispatchWord n) D.dirtySpace
    (fun s _ x => D.dirtySpace_case s x) ψ hClean y (Or.inr h))

/-- The literal private record controls the actual G/B instrument. On a
live, active branch the question axes and answer are decoded before this
circuit. Its measurement flag contains the complete binary outcome. -/
theorem DefectRecordLayout.circuit_slice {n m : ℕ} (L : DefectRecordLayout n m)
    (settings : List DefectSetting) (hDistinct : settings.Nodup)
    (decoded : DefectSetting) (hDecodedMember : decoded ∈ settings)
    (ψ : QState m) (hψ : ∀ x, L.dirtySpace x → ψ x = 0) (x : Qubits m) (hx : ¬L.dirtySpace x)
    (hDecoded : x (L.record (.inl 0)) = true → ∀ i : (Fin 9 × Fin 3) ⊕ Fin 9,
      x (L.record (.inr i)) = defectRecordBit decoded (.inr i))
    (hClean : ∀ (y : Qubits (regularTagWidth n)) j,
      y (cleanWire (n + 1) regularTagCount j) = true → ψ (Steane.replaceBits L.data x y) = 0)
    (b : Bool) :
    let flag := retainedDefectWire n
    let y := x ∘ L.data
    let φ : QState (regularTagWidth n) := fun z => ψ (Steane.replaceBits L.data x z)
    runLayered (L.circuit settings) ψ (Function.update x (L.data flag) b) =
      if x (L.record (.inl 0)) then
        let good := applySiteEffects (retainedDefectLayout n decoded.2).rotation decoded.1 decoded.2 φ (List.finRange 9)
        (if b then good else φ - good) (Function.update y flag false)
      else if b then 0 else φ (Function.update y flag false) := by
  have hPresent : settings ≠ [] := by
    intro he
    rw [he] at hDecodedMember
    exact List.not_mem_nil hDecodedMember
  by_cases hActive : x (L.record (.inl 0)) = true
  · have hIn (s : DefectSetting) (h : some decoded = some s) : s ∈ settings :=
      (Option.some.inj h) ▸ hDecodedMember
    have hMatch (s : DefectSetting) (_ : s ∈ settings) :
        patternMatches (L.dispatchLayout.branch s) x = decide (some decoded = some s) := by
      change patternMatches (L.caseLayout s) x = _
      simpa only [hActive, if_true] using L.matches_selected s decoded x hDecoded
    have hs := defectDispatchCircuit_slice L.dispatchLayout settings hDistinct hPresent L.dirtySpace
      (fun s _ y => L.dirtySpace_case s y) ψ hψ x hx (some decoded) hIn hMatch hClean b
    simpa only [hActive, if_true, DefectRecordLayout.circuit, DefectRecordLayout.dispatchLayout] using hs
  · have hIn (s : DefectSetting) (h : none = some s) : s ∈ settings := by contradiction
    have hMatch (s : DefectSetting) (_ : s ∈ settings) :
        patternMatches (L.dispatchLayout.branch s) x = decide (none = some s) := by
      change patternMatches (L.caseLayout s) x = _
      simpa only [hActive, Bool.false_eq_true, if_false] using L.matches_selected s decoded x hDecoded
    have hs := defectDispatchCircuit_slice L.dispatchLayout settings hDistinct hPresent L.dirtySpace
      (fun s _ y => L.dirtySpace_case s y) ψ hψ x hx none hIn hMatch hClean b
    simpa only [hActive, Bool.false_eq_true, if_false, DefectRecordLayout.circuit, DefectRecordLayout.dispatchLayout] using hs

/-- The decoded record has 37 bits and at most a fixed number of gates per
possible case, independently of the prover's private memory width. -/
theorem DefectRecordLayout.circuit_numInstr_le {n m : ℕ} (L : DefectRecordLayout n m)
    (settings : List DefectSetting) :
    numInstr (L.circuit settings) ≤ settings.length * 96066 * (2 * (2 + 35 * (126 * 38 + 92)) + 75) := by
  change numInstr (NativeWordDispatch.circuit L.dispatchLayout settings (cvqcPrivate1_defectDispatchWord n)) ≤ _
  apply NativeWordDispatch.circuit_numInstr_le _ _ _ 96066 37
  · intro s _
    simpa only [cvqcPrivate1_defectDispatchWord, numInstr, List.length_flatten] using retainedDefectCircuit_numInstr_le n s.1 s.2
  · intro s _
    change (L.cvqcPrivate1_pattern s).length ≤ 37
    simp [DefectRecordLayout.cvqcPrivate1_pattern]

/-- The concrete list of settings uses mixed-radix indices. No choice
operator is needed to generate gate words for the supported settings. -/
def defectSettingIndex : DefectSetting ≃ Fin (5 ^ 9 * 2 ^ 9) :=
  (Equiv.prodCongr (finFunctionFinEquiv : (Fin 9 → Fin 5) ≃ Fin (5 ^ 9)) (ticketEquiv 9)).trans finProdFinEquiv

def defectDispatchSettings : List DefectSetting :=
  (List.finRange (5 ^ 9 * 2 ^ 9)).map defectSettingIndex.symm

theorem defectDispatchSettings_nodup : defectDispatchSettings.Nodup :=
  (List.nodup_finRange _).map defectSettingIndex.symm.injective

theorem defectDispatchSettings_complete (s : DefectSetting) : s ∈ defectDispatchSettings :=
  List.mem_map.mpr ⟨defectSettingIndex s, List.mem_finRange _, Equiv.symm_apply_apply _ _⟩

theorem defectDispatchSettings_length : defectDispatchSettings.length = 5 ^ 9 * 2 ^ 9 := by
  rw [defectDispatchSettings, List.length_map, List.length_finRange]

end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeMarkedMeasurement


set_option autoImplicit false

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeFiniteChoice NativeMarkedOutcome

/-- The physical binary measurement deposits its result in the same wire
read by the reversible failure and abort record. -/
def markedMeasurementCircuit {n m : ℕ} (D : DefectRecordLayout n m) (R : NativeMarkedOutcome.Layout m)
    (settings : List DefectSetting) : Layered m :=
  D.circuit settings ++ NativeMarkedOutcome.circuit R

theorem markedMeasurementCircuit_valid {n m : ℕ} (D : DefectRecordLayout n m) (R : NativeMarkedOutcome.Layout m)
    (settings : List DefectSetting) : ∀ l ∈ markedMeasurementCircuit D R settings, LayerOk l := by
  intro l hl
  rcases List.mem_append.mp hl with h | h
  · exact D.circuit_valid settings l h
  · exact NativeMarkedOutcome.circuit_valid R l h

/-- Report computation is an exact amplitude-preserving extension of the
literal G/B Kraus outcome, including the outcome which triggers abort. -/
theorem markedMeasurementCircuit_slice {n m : ℕ}
    (D : DefectRecordLayout n m) (R : NativeMarkedOutcome.Layout m)
    (settings : List DefectSetting) (hDistinct : settings.Nodup)
    (decoded : DefectSetting) (hDecodedMember : decoded ∈ settings)
    (ψ : QState m) (hψ : ∀ x, D.dirtySpace x → ψ x = 0) (x : Qubits m) (hx : ¬D.dirtySpace x)
    (hDecoded : x (D.record (.inl 0)) = true → ∀ i : (Fin 9 × Fin 3) ⊕ Fin 9,
      x (D.record (.inr i)) = defectRecordBit decoded (.inr i))
    (hClean : ∀ (y : Qubits (regularTagWidth n)) j,
      y (cleanWire (n + 1) regularTagCount j) = true → ψ (Steane.replaceBits D.data x y) = 0)
    (b : Bool) :
    let flag := retainedDefectWire n
    let y := x ∘ D.data
    let φ : QState (regularTagWidth n) := fun z => ψ (Steane.replaceBits D.data x z)
    runLayered (markedMeasurementCircuit D R settings) ψ
      (resultBasis R (Function.update x (D.data flag) b)) =
      if x (D.record (.inl 0)) then
        let good := applySiteEffects (retainedDefectLayout n decoded.2).rotation decoded.1 decoded.2 φ (List.finRange 9)
        (if b then good else φ - good) (Function.update y flag false)
      else if b then 0 else φ (Function.update y flag false) := by
  change runLayered (D.circuit settings ++ NativeMarkedOutcome.circuit R) ψ
    (resultBasis R (Function.update x (D.data (retainedDefectWire n)) b)) = _
  rw [show ∀ a c : Layered m, runLayered (a ++ c) ψ = runLayered c (runLayered a ψ)
    from fun _ _ => List.foldl_append .., NativeMarkedOutcome.circuit_apply]
  exact D.circuit_slice settings hDistinct decoded hDecodedMember ψ hψ x hx hDecoded hClean b

/-- Both new report bits have their literal meanings on the same basis
outcome that appears in `markedMeasurementCircuit_slice`. -/
theorem markedMeasurementCircuit_report {n m : ℕ} (D : DefectRecordLayout n m)
    (R : NativeMarkedOutcome.Layout m) (x : Qubits m) (b : Bool)
    (hGood : R .good = D.data (retainedDefectWire n))
    (hActive : R .active = D.record (.inl 0))
    (hFailure : x (R .failure) = false) (hWrong : x (R .wrong) = false)
    (hNow : x (R .abortNow) = false) (hNext : x (R .abortNext) = false) :
    let y := resultBasis R (Function.update x (D.data (retainedDefectWire n)) b)
    y (R .failure) = (x (D.record (.inl 0)) && !b) ∧
      y (R .abortNext) = (x (R .priorAbort) ||
        ((x (D.record (.inl 0)) && (b == x (R .expectedBad))) || x (R .missing))) := by
  let z := Function.update x (R .good) b
  have hKeep (w : NativeMarkedOutcome.Wire) (hw : w ≠ .good) : z (R w) = x (R w) :=
    Function.update_of_ne (R.injective.ne hw) b x
  have hB : z (R .good) = b := Function.update_self _ _ _
  have h := resultBasis_read R z
    ((hKeep .failure (by decide)).trans hFailure) ((hKeep .wrong (by decide)).trans hWrong)
    ((hKeep .abortNow (by decide)).trans hNow) ((hKeep .abortNext (by decide)).trans hNext)
  dsimp only at h ⊢
  rw [← hGood]
  rw [hB, hKeep .active (by decide), hKeep .priorAbort (by decide), hKeep .expectedBad (by decide),
    hKeep .missing (by decide), hActive] at h
  exact h

theorem markedMeasurementCircuit_numInstr_le {n m : ℕ} (D : DefectRecordLayout n m)
    (R : NativeMarkedOutcome.Layout m) (settings : List DefectSetting) :
    numInstr (markedMeasurementCircuit D R settings) ≤
      settings.length * 96066 * (2 * (2 + 35 * (126 * 38 + 92)) + 75) + 158 := by
  have hSize (a c : Layered m) : numInstr (a ++ c) = numInstr a + numInstr c := by simp [numInstr]
  rw [markedMeasurementCircuit, hSize, NativeMarkedOutcome.circuit_numInstr]
  exact Nat.add_le_add_right (D.circuit_numInstr_le settings) _

/-- The physical reported branch drives exactly the stopped counter
transition. The recorded failure bit is retained even on an aborting run. -/
theorem markedMeasurementCircuit_counter {n m rounds K d : ℕ} {F : Type*}
    (D : DefectRecordLayout n m) (R : NativeMarkedOutcome.Layout m)
    (x : Qubits m) (b : Bool) (old : SourceCounters rounds K d)
    (marked expectedBad : Bool) (family : Option F)
    (hGood : R .good = D.data (retainedDefectWire n))
    (hChosen : x (R .expectedBad) = expectedBad) (hAbort : x (R .priorAbort) = old.aborted)
    (hActive : x (R .active) = (match sourceSubstitution old.marks.val d marked family with
      | .paired _ => true
      | _ => false))
    (hMissing : x (R .missing) = (match sourceSubstitution old.marks.val d marked family with
      | .abort => true
      | _ => false))
    (hFailure : x (R .failure) = false) (hWrong : x (R .wrong) = false)
    (hNow : x (R .abortNow) = false) (hNext : x (R .abortNext) = false) :
    let report : SourceMarkedReport F := .keep marked family (!b) expectedBad
    let y := resultBasis R (Function.update x (D.data (retainedDefectWire n)) b)
    y (R .failure) = report.countedFailure old ∧ y (R .abortNext) = (report.advance old).aborted := by
  let z := Function.update x (R .good) b
  have hKeep (w : NativeMarkedOutcome.Wire) (hw : w ≠ .good) : z (R w) = x (R w) :=
    Function.update_of_ne (R.injective.ne hw) b x
  have hB : z (R .good) = !(!b) := by simp [z]
  dsimp only
  rw [← hGood]
  exact resultBasis_counter R z old marked (!b) expectedBad family hB
    ((hKeep .expectedBad (by decide)).trans hChosen) ((hKeep .priorAbort (by decide)).trans hAbort)
    ((hKeep .active (by decide)).trans hActive) ((hKeep .missing (by decide)).trans hMissing)
    ((hKeep .failure (by decide)).trans hFailure) ((hKeep .wrong (by decide)).trans hWrong)
    ((hKeep .abortNow (by decide)).trans hNow) ((hKeep .abortNext (by decide)).trans hNext)

end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeMarkedContinuation


set_option autoImplicit false

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeFiniteChoice NativePauliTag
open scoped Matrix

/-- The ideal branch averages the eighteen data Paulis and dephases
the orientation flag with an independent fair bit. -/
def nativeIdealMarkedMemoryWord (n : ℕ) (bits : Qubits 19) (phase : Bool) : Layered (regularTagWidth n) :=
  nativeTwirlOuterTapeWord n 18 false bits ++ (if phase then bitPhaseWord (retainedFlagWire n) else [])

theorem nativeIdealMarkedMemoryWord_average {n : ℕ} (ρ : RetainedDensity n) :
    (1 / 2 : ℝ) ^ 20 •
      (∑ w : Qubits 19 × Bool, nativeWordChannel (nativeIdealMarkedMemoryWord n w.1 w.2) ρ) =
      nativeDephaseTwirl ρ := by
  let P (bits : Qubits 19) := nativeWordChannel (nativeTwirlOuterTapeWord n 18 false bits) ρ
  let Z := nativeWordChannel (bitPhaseWord (retainedFlagWire n))
  have hAvg : ((1 / 2 : ℝ)^19) • (∑ t, P t) = sourceTwirlPrefix (nativeTwirlGenerator n) 18 ρ := by
    have h := nativeTwirlOuterTape_average n (18 : Fin 19) false ρ
    simpa only [P, Bool.false_eq_true, if_false, show (18 : Fin 19).val = 18 from rfl] using h
  have hSum :
      (∑ w : Qubits 19 × Bool, nativeWordChannel (nativeIdealMarkedMemoryWord n w.1 w.2) ρ) =
        (∑ t, P t) + Z (∑ t, P t) := by
    rw [Fintype.sum_prod_type, map_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro t _
    simp only [Fintype.sum_bool, nativeIdealMarkedMemoryWord, Bool.false_eq_true, if_false, if_true,
      nativeWordChannel_append, nativeWordChannel_nil, LinearMap.comp_apply, LinearMap.id_apply, P, Z]
    exact add_comm ..
  rw [hSum, nativeDephaseTwirl, fairNativeWord, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_apply, ← hAvg]
  rw [map_smul, ← smul_add, smul_smul, mul_comm, ← pow_succ]

/-- A label-only family keeps its old response on one branch and
reconstructs on the other. An ideal or forced-axis family reconstructs. -/
def markedReconstructsLabel : SourceSubstitution SourceDefectFamily → Bool
  | .ideal => true
  | .paired f => f.1.1.isSome || f.1.2
  | .real | .abort => false

def nativeMarkedMemoryWord (n : ℕ) (policy : SourceSubstitution SourceDefectFamily)
    (bits : Qubits 19) (phase : Bool) : Layered (regularTagWidth n) :=
  match policy with
  | .ideal => nativeIdealMarkedMemoryWord n bits phase
  | .paired f => f.1.1.elim [] (fun i => nativeTwirlOuterTapeWord n i f.1.2 bits)
  | .real | .abort => []

/-- The physical continuation after the G/B bit has been moved to the
history bank. Old and newly reconstructed labels use distinct records. -/
def nativeMarkedContinuationWord (n : ℕ) (policy : SourceSubstitution SourceDefectFamily)
    (axes : Fin 9 → Axis) (bits : Qubits 19) (phase : Bool) : Layered (regularTagWidth n) :=
  nativeMarkedMemoryWord n policy bits phase ++
    (if markedReconstructsLabel policy then reconstructionCircuit (retainedLabelLayout n) axes else [])

theorem nativeMarkedContinuationWord_ideal_average {n : ℕ} (axes : Fin 9 → Axis) (ρ : RetainedDensity n) :
    (1 / 2 : ℝ)^20 • (∑ w : Qubits 19 × Bool,
      nativeWordChannel (nativeMarkedContinuationWord n .ideal axes w.1 w.2) ρ) =
        nativeWordChannel (reconstructionCircuit (retainedLabelLayout n) axes) (nativeDephaseTwirl ρ) := by
  let W := nativeWordChannel (reconstructionCircuit (retainedLabelLayout n) axes)
  change _ = W (nativeDephaseTwirl ρ)
  rw [← nativeIdealMarkedMemoryWord_average ρ, map_smul, map_sum]
  apply congrArg ((_ : ℝ) • ·)
  apply Finset.sum_congr rfl
  intro w _
  simp only [nativeMarkedContinuationWord, nativeMarkedMemoryWord, markedReconstructsLabel, if_true,
    nativeWordChannel_append, LinearMap.comp_apply, W]

/-- For a forced-axis family, the physical twirl prefix is exactly the
paper's signed family average, followed by the same requested reconstruction. -/
theorem nativeMarkedContinuationWord_forced_average {n : ℕ} (axes : Fin 9 → Axis)
    (f : SourceDefectFamily) (i : Fin 19) (hi : f.1.1 = some i) (ρ : RetainedDensity n) :
    (1 / 2 : ℝ)^19 • (∑ w : Qubits 19,
      nativeWordChannel (nativeMarkedContinuationWord n (.paired f) axes w false) ρ) =
      nativeWordChannel (reconstructionCircuit (retainedLabelLayout n) axes)
        (sourceTwirlPrefix (nativeTwirlGenerator n) i.val (if f.1.2 then nativeTwirlGenerator n i.val ρ else ρ)) := by
  let W := nativeWordChannel (reconstructionCircuit (retainedLabelLayout n) axes)
  change _ = W _
  rw [← nativeTwirlOuterTape_average n i f.1.2 ρ, map_smul, map_sum]
  apply congrArg ((_ : ℝ) • ·)
  apply Finset.sum_congr rfl
  intro w _
  simp only [nativeMarkedContinuationWord, nativeMarkedMemoryWord, markedReconstructsLabel, hi, Option.elim_some,
    Option.isSome_some, Bool.true_or, if_true, nativeWordChannel_append, LinearMap.comp_apply, W]

end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeWordRecordLayout


set_option autoImplicit false

namespace QSampVerif.NativeWordDispatch

open QAlgorithms NativeLiteralMatch

/-- All words in a table can share one immutable binary record and the
same clean workspace. Their data registers are disjoint from both. -/
structure RecordLayout (n m len : ℕ) where
  data : Fin n ↪ Fin m
  record : Fin len ↪ Fin m
  scratch : Fin (len + 5) ↪ Fin m
  recordOff : ∀ i, record i ∉ Set.range data
  scratchOff : ∀ i, scratch i ∉ Set.range data
  recordScratch : ∀ i k, record i ≠ scratch k

private def RecordLayout.cvqcPrivate4_pattern {n m len : ℕ} (L : RecordLayout n m len) (s : Qubits len) :
    List (Fin m × Bool) :=
  List.ofFn (fun j => (L.record j, s j))

private theorem RecordLayout.cvqcPrivate4_pattern_mem {n m len : ℕ} (L : RecordLayout n m len)
    (s : Qubits len) (t : Fin m × Bool) (h : t ∈ L.cvqcPrivate4_pattern s) :
    ∃ j : Fin len, L.record j = t.1 := by
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp h
  exact ⟨i, rfl⟩

private def cvqcPrivate4_reserved (len : ℕ) (i : Fin 3) : Fin (len + 5) :=
  Fin.castLE (by omega) i

private theorem cvqcPrivate4_reserved_injective (len : ℕ) : Function.Injective (cvqcPrivate4_reserved len) := fun _ _ h =>
  Fin.ext (congrArg (fun j : Fin (len + 5) => j.val) h)

private def RecordLayout.cvqcPrivate4_flag {n m len : ℕ} (L : RecordLayout n m len) (s : Qubits len) :
    Fin (((L.cvqcPrivate4_pattern s) ++ [(L.scratch (cvqcPrivate4_reserved len 2), true)]).length + 1) ↪ Fin m where
  toFun j := L.scratch ⟨j.val + 3, by
    have hj := j.isLt
    simp [RecordLayout.cvqcPrivate4_pattern] at hj
    omega⟩
  inj' := by
    intro a b e
    apply Fin.ext
    have he := congrArg (fun i : Fin (len + 5) => i.val) (L.scratch.injective e)
    change a.val + 3 = b.val + 3 at he
    omega

private theorem RecordLayout.cvqcPrivate4_flag_ne_initial {n m len : ℕ} (L : RecordLayout n m len) (s : Qubits len)
    (j : Fin (((L.cvqcPrivate4_pattern s) ++ [(L.scratch (cvqcPrivate4_reserved len 2), true)]).length + 1)) (i : Fin (len + 5)) (h : i.val < 3) :
    L.cvqcPrivate4_flag s j ≠ L.scratch i := by
  intro e
  have he := congrArg (fun k : Fin (len + 5) => k.val) (L.scratch.injective e)
  change j.val + 3 = i.val at he
  omega

def RecordLayout.caseLayout {n m len : ℕ} (L : RecordLayout n m len) (s : Qubits len) :
    NativeLiteralMatch.Layout m where
  pattern := L.cvqcPrivate4_pattern s
  target := L.scratch (cvqcPrivate4_reserved len 2)
  zero := L.scratch (cvqcPrivate4_reserved len 0)
  borrow := L.scratch (cvqcPrivate4_reserved len 1)
  flags := L.cvqcPrivate4_flag s
  zero_ne_borrow := L.scratch.injective.ne ((cvqcPrivate4_reserved_injective len).ne (by decide))
  flags_ne_zero j := L.cvqcPrivate4_flag_ne_initial s j (cvqcPrivate4_reserved len 0) (show 0 < 3 by decide)
  flags_ne_borrow j := L.cvqcPrivate4_flag_ne_initial s j (cvqcPrivate4_reserved len 1) (show 1 < 3 by decide)
  data_ne_zero t ht := by
    rcases List.mem_append.mp ht with h | h
    · obtain ⟨i, hi⟩ := L.cvqcPrivate4_pattern_mem s t h
      rw [← hi]
      exact L.recordScratch i (cvqcPrivate4_reserved len 0)
    · rcases List.mem_singleton.mp h with rfl
      exact L.scratch.injective.ne ((cvqcPrivate4_reserved_injective len).ne (by decide))
  data_ne_borrow t ht := by
    rcases List.mem_append.mp ht with h | h
    · obtain ⟨i, hi⟩ := L.cvqcPrivate4_pattern_mem s t h
      rw [← hi]
      exact L.recordScratch i (cvqcPrivate4_reserved len 1)
    · rcases List.mem_singleton.mp h with rfl
      exact L.scratch.injective.ne ((cvqcPrivate4_reserved_injective len).ne (by decide))
  data_ne_flags t ht j := by
    rcases List.mem_append.mp ht with h | h
    · obtain ⟨i, hi⟩ := L.cvqcPrivate4_pattern_mem s t h
      rw [← hi]
      exact L.recordScratch i _
    · rcases List.mem_singleton.mp h with rfl
      exact (L.cvqcPrivate4_flag_ne_initial s j (cvqcPrivate4_reserved len 2) (show 2 < 3 by decide)).symm
  pattern_ne_target t ht := by
    obtain ⟨i, hi⟩ := L.cvqcPrivate4_pattern_mem s t ht
    rw [← hi]
    exact L.recordScratch i (cvqcPrivate4_reserved len 2)

def RecordLayout.dispatch {A : Type*} {n m len : ℕ} (L : RecordLayout n m len) (code : A → Qubits len) :
    NativeWordDispatch.Layout A n m where
  data := L.data
  branch a := L.caseLayout (code a)
  targetOff _ := L.scratchOff (cvqcPrivate4_reserved len 2)
  zeroOff _ := L.scratchOff (cvqcPrivate4_reserved len 0)
  flagsOff _ _ := L.scratchOff _
  patternOff s t ht := by
    obtain ⟨i, hi⟩ := L.cvqcPrivate4_pattern_mem (code s) t ht
    rw [← hi]
    exact L.recordOff i

/-- All cases share the same clean comparison and synthesis wires. -/
def RecordLayout.dirtySpace {n m len : ℕ} (L : RecordLayout n m len) (x : Qubits m) : Prop :=
  (x (L.scratch (cvqcPrivate4_reserved len 0)) = true ∨ ∃ j : Fin (len + 2), x (L.scratch ⟨j.val + 3, by omega⟩) = true) ∨
    x (L.scratch (cvqcPrivate4_reserved len 2)) = true

theorem RecordLayout.dirtySpace_case {n m len : ℕ} (L : RecordLayout n m len)
    (s : Qubits len) (x : Qubits m) :
    L.dirtySpace x ↔ dirty (L.caseLayout s) x ∨ x (L.caseLayout s).target = true := by
  have hLen : (((L.cvqcPrivate4_pattern s) ++ [(L.scratch (cvqcPrivate4_reserved len 2), true)]).length + 1) = len + 2 := by
    simp [RecordLayout.cvqcPrivate4_pattern]
  have hFlags : (∃ j : Fin (len + 2), x (L.scratch ⟨j.val + 3, by omega⟩) = true) ↔
      ∃ j, x (L.cvqcPrivate4_flag s j) = true := by
    constructor
    · rintro ⟨j, h⟩
      refine ⟨j.cast hLen.symm, ?_⟩
      exact h
    · rintro ⟨j, h⟩
      refine ⟨j.cast hLen, ?_⟩
      exact h
  change ((x (L.scratch (cvqcPrivate4_reserved len 0)) = true ∨ ∃ j : Fin (len + 2), x (L.scratch ⟨j.val + 3, by omega⟩) = true) ∨
    x (L.scratch (cvqcPrivate4_reserved len 2)) = true) ↔
      (x (L.scratch (cvqcPrivate4_reserved len 0)) = true ∨ ∃ j, x (L.cvqcPrivate4_flag s j) = true) ∨ x (L.scratch (cvqcPrivate4_reserved len 2)) = true
  rw [hFlags]

theorem RecordLayout.caseLayout_pattern_length {n m len : ℕ} (L : RecordLayout n m len)
    (code : Qubits len) : (L.caseLayout code).pattern.length = len := by
  simp [RecordLayout.caseLayout, RecordLayout.cvqcPrivate4_pattern]

theorem RecordLayout.caseLayout_match {n m len : ℕ} (L : RecordLayout n m len) (code : Qubits len) (x : Qubits m) :
    patternMatches (L.caseLayout code) x = true ↔ x ∘ L.record = code := by
  change (L.cvqcPrivate4_pattern code).all (fun t => x t.1 == t.2) = true ↔ _
  simp only [List.all_eq_true, beq_iff_eq]
  constructor
  · intro h
    funext j
    exact h (L.record j, code j) (List.mem_ofFn.mpr ⟨j, rfl⟩)
  · intro h t ht
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ht
    exact congrFun h j

end QSampVerif.NativeWordDispatch

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeMarkedFamilyReadout


set_option autoImplicit false
set_option maxRecDepth 5500
set_option maxHeartbeats 950000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix Classical

/-- Selecting a single new answer from the reconstructed chart is a
linear map on signed input operators. The copied answer is reset in the
retained register and remains available as a separate classical value. -/
noncomputable def markedAnswerRead {n : ℕ} (v : Qubits 9) :
    RetainedDensity n →ₗ[ℝ] Matrix (RetainedBasis n) (RetainedBasis n) ℂ where
  toFun := retainedAnswerBlock v
  map_add' X Y := by
    have h : retainedReportDensity v (X+Y) = retainedReportDensity v X + retainedReportDensity v Y := rfl
    simp only [retainedAnswerBlock,h,Matrix.mul_add,Matrix.add_mul]
  map_smul' c X := by
    have h : retainedReportDensity v (c • X) = c • retainedReportDensity v X := rfl
    simp only [RingHom.id_apply,retainedAnswerBlock,h,Matrix.mul_smul,Matrix.smul_mul]

theorem markedAnswerRead_apply {n : ℕ} (v : Qubits 9) (ρ : RetainedDensity n) :
    markedAnswerRead v ρ = retainedAnswerBlock v ρ := rfl

/-- A fixed measured answer already pairs equal report bits on both
density axes. Independent dephasing of that same answer has no effect. -/
theorem markedAnswerRead_reconstructed {n : ℕ} (axes : Fin 9 → Axis) (v : Qubits 9)
    (ρ : RetainedDensity n) :
    markedAnswerRead v (nativeWordChannel (reconstructionCircuit (retainedLabelLayout n) axes) ρ) =
      measureRetainedLabel n axes ρ v := by
  change retainedAnswerBlock v _ = retainedAnswerBlock v (classicalReconstruction axes ρ)
  have hRead :
      retainedReportDensity v (nativeWordChannel (reconstructionCircuit (retainedLabelLayout n) axes) ρ) =
        retainedReportDensity v (classicalReconstruction axes ρ) := by
    ext p q
    simp only [retainedReportDensity, Matrix.submatrix_apply, classicalReconstruction_apply]
    have he (z : Qubits (regularTagWidth n)) : Steane.replaceBits (retainedLabelLayout n).report z v ∘
        (retainedLabelLayout n).report = v := funext (Steane.replaceBits_inside _ _ _)
    simp only [he,if_true]
  unfold retainedAnswerBlock
  rw [hRead]

/-- The marked forced-family continuation physically twirls the exact
signed common-record operator and measures the requested new label.
The fixed-width tape gives the exact variable-length prefix average. -/
theorem nativeMarkedForced_read_average {n : ℕ} (axes : Fin 9 → Axis)
    (f : SourceDefectFamily) (i : Fin 19) (hi : f.1.1 = some i) (v : Qubits 9)
    (ρ : RetainedDensity n) :
    (1 / 2 : ℝ)^19 • (∑ w : Qubits 19,
      markedAnswerRead v (nativeWordChannel (nativeMarkedContinuationWord n (.paired f) axes w false) ρ)) =
      defectOuterMap n axes i f.1.2 ρ v := by
  rw [← map_sum (markedAnswerRead (n := n) v),← map_smul (markedAnswerRead (n := n) v),nativeMarkedContinuationWord_forced_average axes f i hi ρ]
  rw [markedAnswerRead_reconstructed]
  simp only [defectOuterMap,LinearMap.comp_apply,LinearMap.smul_apply,LinearMap.sum_apply]
  exact congrArg (fun X => measureRetainedLabel n axes X v) (nativeTwirlOuter_average n i f.1.2 ρ).symm

/-- For a label-only family, the outer native circuit either reads the
original label or reconstructs it using the original requested axes. -/
theorem nativeMarkedUnforced_read {n : ℕ} (axes : Fin 9 → Axis) (f : SourceDefectFamily)
    (hf : f.1.1 = none) (w : Qubits 19) (phase : Bool) (old v : Qubits 9)
    (ρ : RetainedDensity n) (hρ : RetainedCleanDensity ρ) :
    let c := nativeMarkedContinuationWord n (.paired f) axes w phase
    (if markedReconstructsLabel (.paired f) then markedAnswerRead v (nativeWordChannel c ρ)
      else if v = old then markedAnswerRead (fun _ => false) (nativeWordChannel c ρ) else 0) =
    (if f.1.2 then measureRetainedLabel n axes ρ v else if v = old then retainedLayoutMatrix ρ else 0) := by
  intro c
  have hWord : c = if f.1.2 then reconstructionCircuit (retainedLabelLayout n) axes else [] := by
    simp only [c,nativeMarkedContinuationWord,nativeMarkedMemoryWord,markedReconstructsLabel,hf,
      Option.elim_none,Option.isSome_none,Bool.false_or,List.nil_append]
  rw [hWord]
  simp only [markedReconstructsLabel,hf,Option.isSome_none,Bool.false_or]
  cases h : f.1.2
  · simp only [Bool.false_eq_true,if_false,nativeWordChannel_nil,LinearMap.id_apply]
    rw [markedAnswerRead_apply,retainedAnswerBlock_zero ρ hρ]
  · simp only [if_true]
    exact markedAnswerRead_reconstructed axes v ρ

/-- The physical ideal tape and reconstruction produce the same exact
labelled density on the measured quantum output. -/
theorem nativeMarkedIdeal_read_average {n : ℕ} (axes : Fin 9 → Axis) (v : Qubits 9)
    (ρ : RetainedDensity n) :
    (1 / 2 : ℝ)^20 • (∑ w : Qubits 19 × Bool,
      markedAnswerRead v (nativeWordChannel (nativeMarkedContinuationWord n .ideal axes w.1 w.2) ρ)) =
      measureRetainedLabel n axes (nativeDephaseTwirl ρ) v := by
  rw [← map_sum (markedAnswerRead (n := n) v),← map_smul (markedAnswerRead (n := n) v),nativeMarkedContinuationWord_ideal_average]
  exact markedAnswerRead_reconstructed axes v _

end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeAdaptiveTerminalEffect


set_option autoImplicit false

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity IndependentEnsembleHybrid HNTest.NativeMeasurement
open scoped Matrix MatrixOrder ComplexOrder Classical

noncomputable section

/-- Pull a history-dependent continuation effect through the actual
native rounds, using their original chronological report instrument. -/
def adaptiveTerminalEffect (P : Prover) (next : Transcript → Str)
    (finish : Transcript → Matrix (Qubits P.n) (Qubits P.n) ℂ)
    (start count : ℕ) (past : Transcript) : Matrix (Qubits P.n) (Qubits P.n) ℂ :=
  ∑ a : Path P start count,
    let K := adaptivePathKraus P next start count a past
    let transcript := past ++ (adaptiveRecords P next start count a past).map Prod.snd
    Kᴴ * finish transcript * K

theorem adaptiveTerminalEffect_bounded (P : Prover) (next : Transcript → Str)
    (finish : Transcript → Matrix (Qubits P.n) (Qubits P.n) ℂ) (hFinish : ∀ tr, IndependentEnsembleHybrid.IsEffect (finish tr))
    (start count : ℕ) (past : Transcript) : IndependentEnsembleHybrid.IsEffect (adaptiveTerminalEffect P next finish start count past) := by
  let _ : DecidableEq (Qubits P.n) := Classical.decEq _
  let K (a : Path P start count) := adaptivePathKraus P next start count a past
  let E (a : Path P start count) := finish (past ++ (adaptiveRecords P next start count a past).map Prod.snd)
  refine ⟨Matrix.posSemidef_sum _ (fun a _ => (hFinish _).1.conjTranspose_mul_mul_same (K a)),?_⟩
  have hGram : (∑ a, (K a)ᴴ * K a) = 1 := by
    refine (adaptivePathKraus_gram P next start count past).trans ?_
    ext x y
    by_cases h : x = y <;> simp only [Matrix.one_apply,h,if_true,if_false]
  change ((1 : Matrix (Qubits P.n) (Qubits P.n) ℂ) - ∑ a, (K a)ᴴ * E a * K a).PosSemidef
  rw [← hGram,← Finset.sum_sub_distrib]
  apply Matrix.posSemidef_sum
  intro a _
  have h := (hFinish (past ++ (adaptiveRecords P next start count a past).map Prod.snd)).2.conjTranspose_mul_mul_same (K a)
  simpa only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one] using h

theorem adaptiveTerminalEffect_quad (P : Prover) (next : Transcript → Str)
    (finish : Transcript → Matrix (Qubits P.n) (Qubits P.n) ℂ)
    (start count : ℕ) (past : Transcript) (ψ : QState P.n) :
    quad (adaptiveTerminalEffect P next finish start count past) ψ =
      ∑ a : Path P start count,
        let branch := adaptivePath P next start count a past ψ
        quad (finish branch.1) branch.2 := by
  unfold adaptiveTerminalEffect
  simp only [quad,Matrix.sum_mulVec,dotProduct_sum]
  apply Finset.sum_congr rfl
  intro a _
  have hTranscript : (adaptivePath P next start count a past ψ).1 =
      past ++ (adaptiveRecords P next start count a past).map Prod.snd :=
    congrArg Prod.fst (adaptivePath_eq_replay P next start count a past ψ)
  rw [hTranscript,← adaptivePathKraus_apply]
  simp only [Matrix.star_mulVec,Matrix.dotProduct_mulVec,Matrix.vecMul_vecMul]

/-- Open the first measured round of a terminal effect with the literal
raw report and the state conditioned on that report. -/
theorem adaptiveTerminalEffect_first (P : Prover) (next : Transcript → Str)
    (finish : Transcript → Matrix (Qubits P.n) (Qubits P.n) ℂ)
    (i k : ℕ) (past : Transcript) (ψ : QState P.n) (s : RoundStep P.n) (hStep : P.steps[i]? = some s) :
    (quad (adaptiveTerminalEffect P next finish i (k+1) past) ψ).re =
      ∑ a : Qubits s.outW.length,
        (quad (adaptiveTerminalEffect P next finish (i+1) k (past ++ [(next past,List.ofFn a)]))
          (rawResponse (some s) (next past) (List.ofFn a) ψ)).re := by
  rw [adaptiveTerminalEffect_quad,Complex.re_sum]
  change (∑ a : Outcome P.steps[i]? × Path P (i+1) k, _) = _
  rw [Fintype.sum_prod_type]
  let term (step : Option (RoundStep P.n)) (a : Outcome step) (b : Path P (i+1) k) :=
    let leaf := adaptivePath P next (i+1) k b (past ++ [(next past,reply step a)])
      (response step (next past) ψ a)
    (quad (finish leaf.1) leaf.2).re
  have hSplit (step : Option (RoundStep P.n)) (a : Outcome step) :
      (∑ b : Path P (i+1) k, term step a b) =
      (quad (adaptiveTerminalEffect P next finish (i+1) k (past ++ [(next past,reply step a)]))
        (rawResponse step (next past) (reply step a) ψ)).re := by
    rw [adaptiveTerminalEffect_quad,Complex.re_sum,rawResponse_reply]
  change (∑ a : Outcome P.steps[i]?, ∑ b : Path P (i+1) k, term P.steps[i]? a b) = _
  simp_rw [hSplit]
  rw [hStep]
  rfl

/-- Two earlier prefixes induce the same adaptive continuation
operator when their subsequent outgoing commands and final effects
agree on the same chronological raw reports. -/
theorem adaptiveTerminalEffect_congr_prefix (P : Prover) (A B : Transcript → Str)
    (finishA finishB : Transcript → Matrix (Qubits P.n) (Qubits P.n) ℂ)
    (i k : ℕ) (p q : Transcript)
    (hSend : ∀ tail : Transcript, tail.length < k → A (p ++ tail) = B (q ++ tail))
    (hFinish : ∀ tail : Transcript, tail.length = k → finishA (p ++ tail) = finishB (q ++ tail)) :
    adaptiveTerminalEffect P A finishA i k p = adaptiveTerminalEffect P B finishB i k q := by
  unfold adaptiveTerminalEffect
  apply Finset.sum_congr rfl
  intro a _
  have hK : adaptivePathKraus P A i k a p = adaptivePathKraus P B i k a q := by
    apply Matrix.ext_iff_mulVec.mpr
    intro ψ
    obtain ⟨tail,φ,_,hA,hB⟩ := adaptivePath_sharedSuffix P A B i k p q a ψ hSend
    rw [adaptivePathKraus_apply,adaptivePathKraus_apply,hA,hB]
  let zero := zeroState P.n
  obtain ⟨tail,φ,hLen,hA,hB⟩ := adaptivePath_sharedSuffix P A B i k p q a zero hSend
  have hTrA : p ++ (adaptiveRecords P A i k a p).map Prod.snd = p ++ tail := by
    have h := congrArg Prod.fst (adaptivePath_eq_replay P A i k a p zero)
    rw [hA] at h
    exact h.symm
  have hTrB : q ++ (adaptiveRecords P B i k a q).map Prod.snd = q ++ tail := by
    have h := congrArg Prod.fst (adaptivePath_eq_replay P B i k a q zero)
    rw [hB] at h
    exact h.symm
  dsimp only
  rw [hK,hTrA,hTrB,hFinish tail hLen]

/-- Applying one ordered continuation input marginal after the literal
adaptive rounds remains a single linear expectation on the prior marginal. -/
theorem adaptiveTerminalEffect_fibers (P : Prover) {m : ℕ} (e : Fin P.n ↪ Fin m)
    (next : Transcript → Str) (finish : Transcript → Matrix (Qubits P.n) (Qubits P.n) ℂ)
    (i k : ℕ) (past : Transcript) (ψ : QState m) :
    let split := wireSubsetBasisEquiv e
    (∑ s : {j : Fin m // j ∉ Set.range e} → Bool, ∑ a : Path P i k,
      let branch := adaptivePath P next i k a past (fun u => ψ (split.symm (u,s)))
      (quad (finish branch.1) branch.2).re) =
    ((adaptiveTerminalEffect P next finish i k past) * referenceMarginal e (Matrix.vecMulVec ψ (star ψ))).trace.re := by
  intro split
  simp_rw [← Complex.re_sum,← adaptiveTerminalEffect_quad]
  rw [referenceMarginal_quad_trace]

end

end QSampVerif.NativeFixedTranscript

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_PreparationProductReset


set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity TrapCopy MBQCPadWord
open scoped Matrix Classical

noncomputable section

private theorem cvqcPrivate7_hadamard_plus : hMat *ᵥ equatorialState 0 = (Pi.single false 1 : Bool → ℂ) := by
  have hSq : (↑(Real.sqrt 2) : ℂ)^2 = 2 := by exact_mod_cast (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2))
  have hNZ : (↑(Real.sqrt 2) : ℂ) ≠ 0 := by exact_mod_cast Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)
  funext b
  cases b <;> simp [hMat,equatorialState,Matrix.mulVec,dotProduct]
  field_simp
  linear_combination -hSq

theorem hadamard_zero : hMat *ᵥ (Pi.single false 1 : Bool → ℂ) = equatorialState 0 := by
  funext b
  cases b <;> simp [hMat,equatorialState,Matrix.mulVec,dotProduct]

theorem wireProduct_zeroState (n : ℕ) : wireProduct (fun _ : Fin n => (Pi.single false 1 : Bool → ℂ)) = zeroState n := by
  funext y
  by_cases h : y = (fun _ => false)
  · rw [h]
    simp [wireProduct,zeroState]
  · obtain ⟨i,hi⟩ : ∃ i, y i ≠ false := by simpa only [funext_iff,not_forall] using h
    rw [wireProduct,zeroState,if_neg h,Finset.prod_eq_zero (Finset.mem_univ i) (by simp [Pi.single_eq_of_ne hi])]

private def cvqcPrivate7_hadamardProduct {n : ℕ} (seen : Finset (Fin n)) (before after : Bool → ℂ) : QState n :=
  wireProduct (fun j => if j ∈ seen then after else before)

private theorem cvqcPrivate7_hadamardProduct_step {n : ℕ} (seen : Finset (Fin n)) (q : Fin n) (h : q ∉ seen)
    (before after : Bool → ℂ) (hTransform : hMat *ᵥ before = after) :
    (Instr.h q).apply (cvqcPrivate7_hadamardProduct seen before after) = cvqcPrivate7_hadamardProduct (insert q seen) before after := by
  unfold cvqcPrivate7_hadamardProduct
  change apply1 hMat q (wireProduct _) = _
  rw [apply1_wireProduct,if_neg h,hTransform]
  congr 1
  funext j
  by_cases hj : j = q
  · subst j; simp
  · simp [Finset.mem_insert,hj]

private theorem cvqcPrivate7_run_hadamardProduct {n : ℕ} (wires : List (Fin n)) (seen : Finset (Fin n))
    (before after : Bool → ℂ) (hTransform : hMat *ᵥ before = after)
    (hDistinct : wires.Nodup) (hFresh : ∀ q ∈ wires, q ∉ seen) :
    runLayer (wires.map Instr.h) (cvqcPrivate7_hadamardProduct seen before after) = cvqcPrivate7_hadamardProduct (seen ∪ wires.toFinset) before after := by
  induction wires generalizing seen with
  | nil => simp [runLayer]
  | cons q rest ih =>
    have hq : q ∉ rest := (List.nodup_cons.mp hDistinct).1
    rw [List.map_cons,runLayer,List.foldl_cons,cvqcPrivate7_hadamardProduct_step _ _ (hFresh q List.mem_cons_self) _ _ hTransform]
    change runLayer (rest.map Instr.h) (cvqcPrivate7_hadamardProduct (insert q seen) before after) = _
    rw [ih _ (List.nodup_cons.mp hDistinct).2]
    · congr 1
      ext j
      simp only [Finset.mem_union,List.toFinset_cons,Finset.mem_insert]
      tauto
    · intro j hj hmem
      obtain hEq | hOld := Finset.mem_insert.mp hmem
      · exact hq (hEq ▸ hj)
      · exact hFresh j (List.mem_cons_of_mem _ hj) hOld

/-- Each selected native Hadamard initializes its own plus input to zero,
while the original unused wires stay in their plus states. -/
theorem runLayer_hadamardReset {n : ℕ} (wires : List (Fin n)) (hDistinct : wires.Nodup) :
    runLayer (wires.map Instr.h) (MBQCRecordedCopy.plusRows n) =
      wireProduct (fun j => if j ∈ wires then Pi.single false 1 else equatorialState 0) := by
  have h := cvqcPrivate7_run_hadamardProduct wires ∅ _ _ cvqcPrivate7_hadamard_plus hDistinct (fun q _ => Finset.notMem_empty q)
  change runLayer (wires.map Instr.h) (wireProduct (fun _ => equatorialState 0)) = _
  simpa only [cvqcPrivate7_hadamardProduct,Finset.notMem_empty,if_false,Finset.empty_union,List.mem_toFinset] using h

theorem runLayer_hadamardPlus {n : ℕ} (wires : List (Fin n)) (hDistinct : wires.Nodup) :
    runLayer (wires.map Instr.h) (zeroState n) =
      wireProduct (fun j => if j ∈ wires then equatorialState 0 else Pi.single false 1) := by
  have h := cvqcPrivate7_run_hadamardProduct wires ∅ _ _ hadamard_zero hDistinct (fun q _ => Finset.notMem_empty q)
  simpa only [cvqcPrivate7_hadamardProduct,Finset.notMem_empty,if_false,Finset.empty_union,List.mem_toFinset,wireProduct_zeroState] using h

end

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeDistillationDecodedReport


set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace QSampVerif.Distillation

open QAlgorithms QAlgorithms.Complexity TrapCode CSS PauliBinary
open scoped Classical

noncomputable section

private abbrev cvqcPrivate8_Block (v : ℕ) := 3*7^v
private abbrev cvqcPrivate8_Word (n : ℕ) := Fin n → ZMod 2
private abbrev cvqcPrivate8_Key (n : ℕ) := cvqcPrivate8_Word n × cvqcPrivate8_Word n
private abbrev cvqcPrivate8_Reports (n : ℕ) := Fin 3 → cvqcPrivate8_Word n

/-- The outcome for a single block after removing the physical shift
mask from the reported copy. The original endpoint and trap permutation
are used unchanged in the strict decoder. -/
def distillationDecodedBlock {v blocks : ℕ} (orientation : Fin blocks → Bool)
    (π : Equiv.Perm (Positions v)) (r : cvqcPrivate8_Reports (blocks*cvqcPrivate8_Block v)) (child : Fin 3) (j : Fin blocks) : Option Bool :=
  (distillationBlockBasis orientation child j).decode v π ⟨0,0⟩
    (fun q => r child (finProdFinEquiv (j,finProdFinEquiv q)))

/-- The unpermuted plaintext report of one block, in the common
coordinate convention of the CSS support tests. -/
def distillationPlainBlock {v blocks : ℕ} (π : Equiv.Perm (Positions v))
    (r : cvqcPrivate8_Reports (blocks*cvqcPrivate8_Block v)) (child : Fin 3) (j : Fin blocks) : cvqcPrivate8_Word (cvqcPrivate8_Block v) :=
  trapUnpermute (flatTrapPermutation π) (fun q => r child (finProdFinEquiv (j,q)))

theorem distillationDecodedBlock_plain {v blocks : ℕ} (orientation : Fin blocks → Bool)
    (π : Equiv.Perm (Positions v)) (r : cvqcPrivate8_Reports (blocks*cvqcPrivate8_Block v)) (child : Fin 3) (j : Fin blocks) :
    let b := if child = 1 then !orientation j else orientation j
    let u := distillationPlainBlock π r child j
    distillationDecodedBlock orientation π r child j =
      if b then
        if trapBlock u 2 = 0 then strictDecX (Steane.checks v) (trapBlock u 0) else none
      else
        if trapBlock u 1 = 0 then strictDecZ (Steane.checks v) (trapBlock u 0) else none := by
  intro b u
  let raw (q : Positions v) := r child (finProdFinEquiv (j,finProdFinEquiv q))
  have hBlock (i : Fin 3) : trapBlock u i = fun q => raw (π (i,q)) := by
    funext q
    change r child (finProdFinEquiv (j,finProdFinEquiv (π (finProdFinEquiv.symm (finProdFinEquiv (i,q)))))) = _
    rw [Equiv.symm_apply_apply]
  have hZ : rawZIndex π ⟨0,0⟩ raw = raw ∘ π := by
    simp only [rawZIndex,add_zero]
  have hX : rawXIndex π ⟨0,0⟩ raw = raw ∘ π := by
    simp only [rawXIndex,add_zero]
  have hData : dataPart (raw ∘ π) = trapBlock u 0 := (hBlock 0).symm
  have hPlus : plusPart (raw ∘ π) = trapBlock u 2 := (hBlock 2).symm
  have hZero : zeroTraps (raw ∘ π) ↔ trapBlock u 1 = 0 := by
    rw [hBlock]
    exact funext_iff.symm
  change (if b then MeasurementBasis.x else .z).decode v π ⟨0,0⟩ raw = _
  cases b with
  | false =>
    simp only [Bool.false_eq_true,if_false,MeasurementBasis.decode,decodeRawZ,hZ,hData]
    exact if_congr hZero rfl rfl
  | true =>
    simp only [if_true,MeasurementBasis.decode,decodeRawX,hX,hData,hPlus]

private theorem cvqcPrivate8_decodeSome_iff (condition : Prop) [Decidable condition] (o : Option Bool) (b : Bool) :
    (if condition then o else none) = some b ↔ condition ∧ o = some b := by
  by_cases h : condition <;> simp [h]

private theorem cvqcPrivate8_decodeValid_iff (condition : Prop) [Decidable condition] (o : Option Bool) :
    (if condition then o else none).isSome ↔ condition ∧ ∃ b, o = some b := by
  by_cases h : condition <;> cases o <;> simp [h]

/-- For the ordinary zero resources, the original decoded single-block
test is the strict CSS support test in the Z/X/Z frame. -/
theorem distillationDecodedZero_plain {v blocks : ℕ} (orientation : Fin blocks → Bool)
    (π : Equiv.Perm (Positions v)) (r : cvqcPrivate8_Reports (blocks*cvqcPrivate8_Block v)) (j : Fin blocks)
    (hOrientation : orientation j = false) :
    acceptSingleDistillation (fun i => distillationDecodedBlock orientation π r i j) ↔
      trapZeroAcceptZ v (distillationPlainBlock π r 0 j) ∧
      trapZeroAcceptX v (distillationPlainBlock π r 1 j) ∧
      trapZeroAcceptZ v (distillationPlainBlock π r 2 j) := by
  unfold acceptSingleDistillation trapZeroAcceptZ trapZeroAcceptX
  simp only [distillationDecodedBlock_plain,hOrientation,show (0 : Fin 3) ≠ 1 by decide,
    show (2 : Fin 3) ≠ 1 by decide,if_false,if_true,Bool.false_eq_true,Bool.not_false,cvqcPrivate8_decodeSome_iff,
    cvqcPrivate8_decodeValid_iff]

/-- For the ordinary plus resources the original check uses X/Z/X.
The outer reports certify the logical plus outcome under the X decoder,
and the middle report is any valid Z decoding. -/
theorem distillationDecodedPlus_plain {v blocks : ℕ} (orientation : Fin blocks → Bool)
    (π : Equiv.Perm (Positions v)) (r : cvqcPrivate8_Reports (blocks*cvqcPrivate8_Block v)) (j : Fin blocks)
    (hOrientation : orientation j = true) :
    let x (i : Fin 3) := distillationPlainBlock π r i j
    acceptSingleDistillation (fun i => distillationDecodedBlock orientation π r i j) ↔
      (trapBlock (x 0) 2 = 0 ∧ strictDecX (Steane.checks v) (trapBlock (x 0) 0) = some false) ∧
      (trapBlock (x 1) 1 = 0 ∧ ∃ b, strictDecZ (Steane.checks v) (trapBlock (x 1) 0) = some b) ∧
      (trapBlock (x 2) 2 = 0 ∧ strictDecX (Steane.checks v) (trapBlock (x 2) 0) = some false) := by
  dsimp only
  unfold acceptSingleDistillation
  simp only [distillationDecodedBlock_plain,hOrientation,show (0 : Fin 3) ≠ 1 by decide,
    show (2 : Fin 3) ≠ 1 by decide,if_false,if_true,Bool.false_eq_true,Bool.not_true,cvqcPrivate8_decodeSome_iff,
    cvqcPrivate8_decodeValid_iff]

private theorem cvqcPrivate8_decodedPairValid {α : Type} (o p : Option α) :
    o.isSome ∧ o = p ↔ ∃ b, o = some b ∧ p = some b := by
  cases o <;> cases p <;> simp [eq_comm]

/-- The original decoded equal-outcome test for each pair is its
strict unpermuted pair support test, with the literal endpoint
orientation on both outer and complementary reports. -/
theorem distillationDecodedPair_plain {v blocks : ℕ} (orientation : Fin blocks → Bool)
    (π : Equiv.Perm (Positions v)) (r : cvqcPrivate8_Reports (blocks*cvqcPrivate8_Block v)) (pair : Fin 2 → Fin blocks)
    (hFirst : orientation (pair 0) = false) :
    acceptPairDistillation (fun i q => distillationDecodedBlock orientation π r i (pair q)) ↔
      ∀ i : Fin 3, trapPairAccept v (orientation (pair 1)) (decide (i = 1))
        (pairJoin (fun q => distillationPlainBlock π r i (pair q))) := by
  unfold acceptPairDistillation
  apply forall_congr'
  intro i
  rw [cvqcPrivate8_decodedPairValid]
  simp only [distillationDecodedBlock_plain,trapPairAccept,pairBlock_pairJoin]
  cases orientation (pair 1) <;> by_cases hMiddle : i = 1 <;>
    simp only [hFirst,hMiddle,if_pos,if_false,Bool.false_eq_true,
      Bool.not_false,Bool.not_true,decide_true,decide_false,Bool.xor_false,Bool.xor_true,cvqcPrivate8_decodeSome_iff] <;>
    change _ ↔ _ ∧ _ ∧ ∃ _, _ ∧ _ <;>
    aesop

private theorem cvqcPrivate8_bit_read (b : ZMod 2) : ((Bool.toNat (decide (b = 1)) : ℕ) : ZMod 2) = b := by
  rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) b with h | h <;> simp [h]

private theorem cvqcPrivate8_nativeBlockRaw_coordinate {v blocks : ℕ} (orientation : Fin blocks → Bool)
    (r : cvqcPrivate8_Reports (blocks*cvqcPrivate8_Block v)) (x z : Fin 4 → cvqcPrivate8_Word (blocks*cvqcPrivate8_Block v))
    (child : Fin 3) (j : Fin blocks) (q : Positions v) :
    (nativeDistillationBlockReport orientation (distillationRawBits r) x z child j).raw q =
      r child (finProdFinEquiv (j,finProdFinEquiv q)) := by
  unfold nativeDistillationBlockReport distillationRawBits
  simp only [Equiv.symm_apply_apply]
  exact cvqcPrivate8_bit_read _

private theorem cvqcPrivate8_decodedReport_coordinate {v blocks : ℕ} (orientation : Fin blocks → Bool)
    (k : Fin 4 → cvqcPrivate8_Key (blocks*cvqcPrivate8_Block v)) (r : cvqcPrivate8_Reports (blocks*cvqcPrivate8_Block v))
    (child : Fin 3) (j : Fin blocks) (q : Fin (cvqcPrivate8_Block v)) :
    let p := distillationBlockPattern (v := v) orientation
    let a := mixedDistillationPadUpdate p (fun m => (k m).1,fun m => (k m).2)
    decodeGadgetReport (distillationMixedKeySplit p k).2 r child (finProdFinEquiv (j,q)) =
      r child (finProdFinEquiv (j,q)) +
        if (if child = 1 then !orientation j else orientation j) then
          a.2 child.succ (finProdFinEquiv (j,q))
        else a.1 child.succ (finProdFinEquiv (j,q)) := by
  intro p a
  let i := finProdFinEquiv (j,q)
  change r child i + (distillationMixedKeySplit p k).2.1 (finProdFinEquiv (child,i)) = _
  change r child i + (if measuredPattern p (finProdFinEquiv (child,i)) then
    trapJoin (fun m => a.2 m.succ) (finProdFinEquiv (child,i)) else
    trapJoin (fun m => a.1 m.succ) (finProdFinEquiv (child,i))) = _
  simp only [p,i,distillationBlock_measuredPattern,trapJoin,Equiv.symm_apply_apply]

/-- The native typed decoder on the still-encrypted physical report
removes exactly the shift from the checked mixed-basis branch law. -/
theorem nativeDistillationBlock_decode {v blocks : ℕ} (orientation : Fin blocks → Bool)
    (π : Equiv.Perm (Positions v)) (k : Fin 4 → cvqcPrivate8_Key (blocks*cvqcPrivate8_Block v)) (r : cvqcPrivate8_Reports (blocks*cvqcPrivate8_Block v))
    (child : Fin 3) (j : Fin blocks) :
    let p := distillationBlockPattern (v := v) orientation
    let a := mixedDistillationPadUpdate p (fun m => (k m).1,fun m => (k m).2)
    let b := nativeDistillationBlockReport orientation (distillationRawBits r) a.1 a.2 child j
    b.basis.decode v π b.pad b.raw =
      distillationDecodedBlock orientation π (decodeGadgetReport (distillationMixedKeySplit p k).2 r) child j := by
  intro p a b
  let t := if child = 1 then !orientation j else orientation j
  have hBasis : b.basis = if t then .x else .z := rfl
  have hShift (q : Positions v) :
      decodeGadgetReport (distillationMixedKeySplit p k).2 r child (finProdFinEquiv (j,finProdFinEquiv q)) =
        b.raw q + if t then b.pad.z q else b.pad.x q := by
    rw [show b.raw q = r child (finProdFinEquiv (j,finProdFinEquiv q)) from
      cvqcPrivate8_nativeBlockRaw_coordinate orientation r a.1 a.2 child j q]
    exact cvqcPrivate8_decodedReport_coordinate orientation k r child j (finProdFinEquiv q)
  cases h : t
  · have hIndex : rawZIndex π b.pad b.raw = rawZIndex π ⟨0,0⟩
        (fun q => decodeGadgetReport (distillationMixedKeySplit p k).2 r child (finProdFinEquiv (j,finProdFinEquiv q))) := by
      funext q
      simp only [rawZIndex,Function.comp_apply,Pi.add_apply,add_zero]
      simpa only [h,Bool.false_eq_true,if_false] using (hShift (π q)).symm
    unfold distillationDecodedBlock
    change b.basis.decode v π b.pad b.raw = b.basis.decode v π ⟨0,0⟩ _
    simp only [hBasis,h,Bool.false_eq_true,if_false,MeasurementBasis.decode,decodeRawZ,hIndex]
  · have hIndex : rawXIndex π b.pad b.raw = rawXIndex π ⟨0,0⟩
        (fun q => decodeGadgetReport (distillationMixedKeySplit p k).2 r child (finProdFinEquiv (j,finProdFinEquiv q))) := by
      funext q
      simp only [rawXIndex,Function.comp_apply,Pi.add_apply,add_zero]
      simpa only [h,if_true] using (hShift (π q)).symm
    unfold distillationDecodedBlock
    change b.basis.decode v π b.pad b.raw = b.basis.decode v π ⟨0,0⟩ _
    simp only [hBasis,h,if_true,MeasurementBasis.decode,decodeRawX,hIndex]
    split <;> rfl

/-- The verifier's single-block or paired comparison on reports whose
physical measurement shift has already been removed. -/
def distillationDecodedCheck {v blocks : ℕ} (orientation : Fin blocks → Bool)
    (π : Equiv.Perm (Positions v)) (r : cvqcPrivate8_Reports (blocks*cvqcPrivate8_Block v)) :
    Sum (Fin blocks) (Fin 2 → Fin blocks) → Prop
  | .inl j => acceptSingleDistillation (fun child => distillationDecodedBlock orientation π r child j)
  | .inr pair => acceptPairDistillation (fun child j => distillationDecodedBlock orientation π r child (pair j))

/-- The native verdict and decoded measurement branch use the same
strict single-block and paired comparisons. -/
theorem nativeDistillationCheck_decode {v blocks : ℕ} (orientation : Fin blocks → Bool)
    (π : Equiv.Perm (Positions v)) (k : Fin 4 → cvqcPrivate8_Key (blocks*cvqcPrivate8_Block v)) (r : cvqcPrivate8_Reports (blocks*cvqcPrivate8_Block v))
    (check : Sum (Fin blocks) (Fin 2 → Fin blocks)) :
    let p := distillationBlockPattern (v := v) orientation
    let a := mixedDistillationPadUpdate p (fun m => (k m).1,fun m => (k m).2)
    PreparationTreeKind.distillationCheckAccept π orientation (distillationRawBits r) a.1 a.2 check =
      decide (distillationDecodedCheck orientation π (decodeGadgetReport (distillationMixedKeySplit p k).2 r) check) := by
  intro p a
  have hRead (i : Fin 3) (j : Fin blocks) :
      let b := nativeDistillationBlockReport orientation (distillationRawBits r) a.1 a.2 i j
      b.basis.decode v π b.pad b.raw =
        distillationDecodedBlock orientation π (decodeGadgetReport (distillationMixedKeySplit p k).2 r) i j :=
    nativeDistillationBlock_decode orientation π k r i j
  cases check <;> simp only [PreparationTreeKind.distillationCheckAccept,distillationDecodedCheck,hRead] <;>
    exact Bool.decide_congr Iff.rfl

/-- All strict tests of the original Section 7 or Section 8 resource
bundle, expressed on the decoded report in original coordinates. -/
def preparationDistillationDecodedChecks (kind : PreparationTreeKind) (secret : Bool)
    {v : ℕ} (π : Equiv.Perm (Positions v)) (r : cvqcPrivate8_Reports (kind.resourceRows v)) : Prop :=
  ∀ check ∈ kind.distillationChecks secret, distillationDecodedCheck kind.distillationBlockOrientation π r check

/-- The original typed verifier verdict is the check used by the
physical accepted-branch law for every kind of four-ary resource. -/
theorem preparationDistillationVerdict_decode (kind : PreparationTreeKind) (secret : Bool)
    {v : ℕ} (π : Equiv.Perm (Positions v)) (k : Fin 4 → cvqcPrivate8_Key (kind.resourceRows v))
    (r : cvqcPrivate8_Reports (kind.resourceRows v)) :
    let p := kind.distillationOrientation v
    let a := mixedDistillationPadUpdate p (fun m => (k m).1,fun m => (k m).2)
    ((kind.distillationChecks secret).map (PreparationTreeKind.distillationCheckAccept π
      kind.distillationBlockOrientation (distillationRawBits r) a.1 a.2)).all id = true ↔
      preparationDistillationDecodedChecks kind secret π (decodeGadgetReport (distillationMixedKeySplit p k).2 r) := by
  intro p a
  have hCheck (check : Sum (Fin kind.logicalWires) (Fin 2 → Fin kind.logicalWires)) :
      PreparationTreeKind.distillationCheckAccept π kind.distillationBlockOrientation (distillationRawBits r)
        a.1 a.2 check =
      decide (distillationDecodedCheck kind.distillationBlockOrientation π
        (decodeGadgetReport (distillationMixedKeySplit p k).2 r) check) :=
    nativeDistillationCheck_decode kind.distillationBlockOrientation π k r check
  simp [List.all_eq_true,hCheck,preparationDistillationDecodedChecks]

end

end QSampVerif.Distillation

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeFourTreeRootDensity


set_option autoImplicit false
set_option maxHeartbeats 2100000

namespace QSampVerif.Distillation

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript HNTest.NativeMeasurement CSS PauliBinary
open scoped Classical Matrix

noncomputable section

private abbrev cvqcPrivate9_Word (n : ℕ) := Fin n → ZMod 2
private abbrev cvqcPrivate9_Key (n : ℕ) := cvqcPrivate9_Word n × cvqcPrivate9_Word n
private abbrev cvqcPrivate9_Reports (n : ℕ) := Fin 3 → cvqcPrivate9_Word n

/-- The retained root occupies the original first selected leaf. -/
def firstFourLeafPlacement {depth n ambient : ℕ}
    (leaves : Fin (4^depth) × Fin n ↪ Fin ambient) : Fin n ↪ Fin ambient where
  toFun i := leaves (⟨0,Nat.pow_pos (by decide)⟩,i)
  inj' _ _ h := congrArg Prod.snd (leaves.injective h)

/-- In a complete native four-ary report branch, the first selected leaf
has the exact authenticated root density weighted by the physical
branch probability. The formula also applies to depth-zero jobs. -/
theorem nativeFourTree_honestRootDensity {depth n ambient : ℕ}
    (leaves : Fin (4^depth) × Fin n ↪ Fin ambient) (p : Fin n → Bool) (check : cvqcPrivate9_Reports n → Prop)
    (keys : ℕ → cvqcPrivate9_Key n) (report : FourTreeNode depth → cvqcPrivate9_Reports n) (send : FourTreeNode depth → Str)
    (V : AddSubgroup (cvqcPrivate9_Word n)) (a : ℂ) (physical : cvqcPrivate9_Word n → ℂ)
    (hFrame : mixedSingleWalsh (publicFrameSplit p) physical = cssAmplitudes V a)
    (hCheck : ∀ r, check r ↔ r 0 ∈ V ∧ r 1 ∈ cssPhaseStabilizers V ∧ r 2 ∈ V)
    (hNorm : vectorWeight physical = 1)
    (ref : ({i : Fin ambient // i ∉ Set.range leaves} → Bool) → ℂ) :
    let e := firstFourLeafPlacement leaves
    let initial (l : Fin (4^depth)) := wordPadMatrix (keys l.val) *ᵥ physical
    let output := (fourTreeNodeOrder depth).foldl (fun ψ node =>
      nativeDistillationAccepted p (node.placement leaves) check (node.replayedKeys p keys) (report node) (send node) ψ)
      (fourLeafBankState leaves initial ref)
    let root := (wordPadMatrix (distillationReplayKey p keys 0 depth) *ᵥ physical) ∘ (bitsEquiv n).symm
    referenceMarginal e (Matrix.vecMulVec output (star output)) =
      (bornWeight output : ℂ) • Matrix.vecMulVec root (star root) := by
  intro e initial output root
  let first : Fin (4^depth) := ⟨0,Nat.pow_pos (by decide)⟩
  let records := (fourTreeNodeOrder depth).map (fun node => (node,(send node,report node)))
  let columns := fourTreeColumns p check keys report (fourTreeNodeOrder depth) initial
  have hOutput : output = fourLeafBankState leaves columns ref := by
    simpa only [records,List.foldl_map,fourTreeColumns,output,columns] using
      (fourTreeLeafReplay leaves p check keys records initial ref)
  obtain ⟨c,hFirst⟩ := fourTreeColumns_honestRoot p check keys report V a physical hFrame hCheck
  have hKey : columns first = c • (wordPadMatrix (distillationReplayKey p keys 0 depth) *ᵥ physical) := hFirst
  let rest (x : Qubits ambient) :=
    c * ((∏ l ∈ Finset.univ.erase first, columns l (fourLeafWord leaves x l)) * ref (fun j => x j.val))
  have hRest (x : Qubits ambient) (i : Fin n) (b : Bool) : rest (Function.update x (e i) b) = rest x := by
    have hColumn (l : Fin (4^depth)) (hl : l ∈ Finset.univ.erase first) :
        fourLeafWord leaves (Function.update x (e i) b) l = fourLeafWord leaves x l := by
      unfold fourLeafWord
      apply congrArg (bitsEquiv n).symm
      funext j
      apply Function.update_of_ne
      intro h
      exact (Finset.mem_erase.mp hl).1 (congrArg Prod.fst (leaves.injective h))
    have hRef (q : {j : Fin ambient // j ∉ Set.range leaves}) :
        Function.update x (e i) b q.val = x q.val := by
      apply Function.update_of_ne
      intro h
      exact q.property ⟨(first,i),h.symm⟩
    unfold rest
    simp only [hRef]
    congr 2
    exact Finset.prod_congr rfl (fun l hl => congrArg (columns l) (hColumn l hl))
  have hNormRoot : bornWeight root = 1 := by
    let f (u : cvqcPrivate9_Word n) := ‖(wordPadMatrix (distillationReplayKey p keys 0 depth) *ᵥ physical) u‖ ^ 2
    change (∑ u, f ((bitsEquiv n).symm u)) = 1
    rw [Equiv.sum_comp (bitsEquiv n).symm f]
    exact (wordPad_weight _ _).trans hNorm
  apply referenceMarginal_of_product e root rest output ?_ hRest hNormRoot
  intro x
  rw [hOutput]
  unfold fourLeafBankState
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ first),hKey]
  change (∏ l ∈ Finset.univ.erase first, columns l (fourLeafWord leaves x l)) *
    (c * root (x ∘ e)) * ref (fun j => x j.val) = _
  unfold rest
  ac_rfl

/-- At any actual bottom-up node, summing its strict physical branch
weights gives exactly the incoming mass of the previously replayed
native tree prefix. -/
theorem nativeFourTree_nodePreservesMass {depth n ambient : ℕ}
    (leaves : Fin (4^depth) × Fin n ↪ Fin ambient) (p : Fin n → Bool) (check : cvqcPrivate9_Reports n → Prop)
    (keys : ℕ → cvqcPrivate9_Key n) (report : FourTreeNode depth → cvqcPrivate9_Reports n) (send : Str)
    (V : AddSubgroup (cvqcPrivate9_Word n)) (a : ℂ) (physical : cvqcPrivate9_Word n → ℂ)
    (hFrame : mixedSingleWalsh (publicFrameSplit p) physical = cssAmplitudes V a)
    (hCheck : ∀ r, check r ↔ r 0 ∈ V ∧ r 1 ∈ cssPhaseStabilizers V ∧ r 2 ∈ V)
    (hNorm : vectorWeight physical = 1)
    (ref : ({i : Fin ambient // i ∉ Set.range leaves} → Bool) → ℂ)
    {done future : List (FourTreeNode depth)} {node : FourTreeNode depth}
    (hOrder : fourTreeNodeOrder depth = done ++ node::future) :
    let initial (l : Fin (4^depth)) := wordPadMatrix (keys l.val) *ᵥ physical
    let ψ := fourLeafBankState leaves (fourTreeColumns p check keys report done initial) ref
    (∑ r : Qubits (3*n), bornWeight
      (nativeDistillationAccepted p (node.placement leaves) check (node.replayedKeys p keys)
        ((distillationRawEquiv n).symm r) send ψ)) = bornWeight ψ := by
  intro initial ψ
  let columns := fourTreeColumns p check keys report done initial
  let C := distillationBasisChart (node.placement leaves)
  let live := node.replayedKeys p keys
  obtain ⟨background,hFactor⟩ := node.leafBank_fiberFactor leaves columns ref
  have hChildren : ∀ j : Fin 4, ∃ d : ℂ, columns (node.childLeaf j) =
      d • (wordPadMatrix (live j) *ᵥ physical) :=
    (fourTreeColumns_honestBoundary p check keys report V a physical hFrame hCheck hOrder).1
  choose d hd using hChildren
  let rest (t : DistillationReference (node.placement leaves)) := (∏ j, d j) * background t
  have hInput (x : Qubits ambient) :
      ψ x = (∏ j : Fin 4, (wordPadMatrix (live j) *ᵥ physical) ((C x).1 j)) * rest (C x).2 := by
    change fourLeafBankState leaves columns ref x = _
    rw [hFactor]
    simp only [hd,Pi.smul_apply,smul_eq_mul,Finset.prod_mul_distrib,rest]
    ac_rfl
  exact nativeDistillationAccepted_preservesMass p (node.placement leaves) check live V a physical
    hFrame hCheck hNorm rest ψ hInput send

end

end QSampVerif.Distillation

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeFourForest


set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 2800000

namespace QSampVerif.Distillation

open QAlgorithms QAlgorithms.Complexity PauliBinary NativeFixedTranscript
open scoped Classical Matrix

noncomputable section

private abbrev cvqcPrivate10_Word (n : ℕ) := Fin n → ZMod 2
private abbrev cvqcPrivate10_Key (n : ℕ) := cvqcPrivate10_Word n × cvqcPrivate10_Word n
private abbrev cvqcPrivate10_Reports (n : ℕ) := Fin 3 → cvqcPrivate10_Word n

variable {J : Type} [Fintype J] [DecidableEq J]
    {copies width : J → ℕ} {ambient : ℕ}

/-- The amplitude of the original disjoint selected jobs, retaining the
unacted-on original preparation wires as an arbitrary joint amplitude. -/
def fourForestState (place : (Σ j, Fin (copies j) × Fin (width j)) ↪ Fin ambient)
    (columns : ∀ j, Fin (copies j) → cvqcPrivate10_Word (width j) → ℂ)
    (ref : ({i : Fin ambient // i ∉ Set.range place} → Bool) → ℂ) : QState ambient :=
  fun x => (∏ j, ∏ l, columns j l ((bitsEquiv (width j)).symm (fun q => x (place ⟨j,(l,q)⟩)))) *
    ref (fun i => x i.val)

/-- One four-ary job uses the original disclosed leaf order and row
order of the injectively placed global resource roster. -/
def fourForestJobPlacement {d : ℕ} (place : (Σ j, Fin (copies j) × Fin (width j)) ↪ Fin ambient)
    (j : J) (h : copies j = 4^d) : Fin (4^d) × Fin (width j) ↪ Fin ambient :=
  (((finCongr h.symm).toEmbedding.prodMap (Function.Embedding.refl _)).trans
    (Function.Embedding.sigmaMk (β := fun k => Fin (copies k) × Fin (width k)) j)).trans place

private theorem cvqcPrivate10_fourForestJob_off {d : ℕ} (place : (Σ j, Fin (copies j) × Fin (width j)) ↪ Fin ambient)
    (j : J) (h : copies j = 4^d) {k : J} (hk : k ≠ j)
    (l : Fin (copies k)) (q : Fin (width k)) : place ⟨k,(l,q)⟩ ∉ Set.range (fourForestJobPlacement place j h) := by
  rintro ⟨⟨l',q'⟩,he⟩
  apply hk
  have hh : place ⟨j,(Fin.cast h.symm l',q')⟩ = place ⟨k,(l,q)⟩ := he
  exact (congrArg Sigma.fst (place.injective hh)).symm

private theorem cvqcPrivate10_fourForestJob_off_ref {d : ℕ} (place : (Σ j, Fin (copies j) × Fin (width j)) ↪ Fin ambient)
    (j : J) (h : copies j = 4^d) (i : {i : Fin ambient // i ∉ Set.range place}) :
    i.val ∉ Set.range (fourForestJobPlacement place j h) := by
  rintro ⟨⟨l,q⟩,he⟩
  exact i.property ⟨⟨j,(Fin.cast h.symm l,q)⟩,he⟩

private def cvqcPrivate10_outsideWord {e : Fin ambient → Prop} [DecidablePred e] (s : {i : Fin ambient // e i} → Bool) : Qubits ambient :=
  fun i => if h : e i then s ⟨i,h⟩ else false

/-- All other jobs, including partially measured leaves, remain in the
joint spectator amplitude of the currently scheduled four-ary job. -/
def fourForestJobReference {d : ℕ} (place : (Σ j, Fin (copies j) × Fin (width j)) ↪ Fin ambient)
    (j : J) (h : copies j = 4^d) (columns : ∀ k, Fin (copies k) → cvqcPrivate10_Word (width k) → ℂ)
    (ref : ({i : Fin ambient // i ∉ Set.range place} → Bool) → ℂ)
    (s : {i : Fin ambient // i ∉ Set.range (fourForestJobPlacement place j h)} → Bool) : ℂ :=
  (∏ k ∈ Finset.univ.erase j, ∏ l, columns k l ((bitsEquiv (width k)).symm (fun q => cvqcPrivate10_outsideWord s (place ⟨k,(l,q)⟩)))) *
    ref (fun i => cvqcPrivate10_outsideWord s i.val)

theorem fourForestState_job {d : ℕ} (place : (Σ j, Fin (copies j) × Fin (width j)) ↪ Fin ambient)
    (j : J) (h : copies j = 4^d) (columns : ∀ k, Fin (copies k) → cvqcPrivate10_Word (width k) → ℂ)
    (ref : ({i : Fin ambient // i ∉ Set.range place} → Bool) → ℂ) :
    fourForestState place columns ref = fourLeafBankState (fourForestJobPlacement place j h)
      (fun l => columns j (Fin.cast h.symm l)) (fourForestJobReference place j h columns ref) := by
  funext x
  have hOff (k : J) (hk : k ∈ Finset.univ.erase j) (l : Fin (copies k)) :
      (fun q => cvqcPrivate10_outsideWord (fun i : {i : Fin ambient // i ∉ Set.range (fourForestJobPlacement place j h)} => x i.val)
        (place ⟨k,(l,q)⟩)) = fun q => x (place ⟨k,(l,q)⟩) := by
    funext q
    exact dif_pos (cvqcPrivate10_fourForestJob_off place j h (Finset.mem_erase.mp hk).1 l q)
  have hRef : (fun i : {i : Fin ambient // i ∉ Set.range place} =>
      cvqcPrivate10_outsideWord (fun q : {q : Fin ambient // q ∉ Set.range (fourForestJobPlacement place j h)} => x q.val) i.val) =
        fun i => x i.val := by
    funext i
    exact dif_pos (cvqcPrivate10_fourForestJob_off_ref place j h i)
  have hOwn : (∏ l : Fin (4^d), columns j (Fin.cast h.symm l)
      (fourLeafWord (fourForestJobPlacement place j h) x l)) =
      ∏ l : Fin (copies j), columns j l ((bitsEquiv (width j)).symm (fun q => x (place ⟨j,(l,q)⟩))) :=
    Equiv.prod_comp (finCongr h.symm)
      (fun l => columns j l ((bitsEquiv (width j)).symm (fun q => x (place ⟨j,(l,q)⟩))))
  unfold fourForestState fourLeafBankState fourForestJobReference
  rw [hRef,hOwn,← Finset.prod_erase_mul _ _ (Finset.mem_univ j)]
  rw [Finset.prod_congr rfl (fun k hk => Finset.prod_congr rfl (fun l _ =>
    congrArg (fun a => columns k l ((bitsEquiv (width k)).symm a)) (hOff k hk l)))]
  ac_rfl

theorem fourForestJobReference_update {d : ℕ} (place : (Σ j, Fin (copies j) × Fin (width j)) ↪ Fin ambient)
    (j : J) (h : copies j = 4^d) (columns : ∀ k, Fin (copies k) → cvqcPrivate10_Word (width k) → ℂ)
    (ref : ({i : Fin ambient // i ∉ Set.range place} → Bool) → ℂ)
    (new : Fin (copies j) → cvqcPrivate10_Word (width j) → ℂ) :
    fourForestJobReference place j h (Function.update columns j new) ref = fourForestJobReference place j h columns ref := by
  funext s
  unfold fourForestJobReference
  congr 1
  apply Finset.prod_congr rfl
  intro k hk
  rw [Function.update_of_ne (Finset.mem_erase.mp hk).1]

/-- A literal accepted Four projection replaces only the columns of its
addressed job. All other roster columns and the original discarded-wire
amplitude stay in the same global tensor product. -/
theorem FourTreeNode.acceptedForest {d : ℕ} (node : FourTreeNode d)
    (place : (Σ j, Fin (copies j) × Fin (width j)) ↪ Fin ambient)
    (j : J) (h : copies j = 4^d) (pattern : Fin (width j) → Bool) (check : cvqcPrivate10_Reports (width j) → Prop)
    (pads : Fin 4 → cvqcPrivate10_Key (width j)) (raw : cvqcPrivate10_Reports (width j)) (msg : Str)
    (columns : ∀ k, Fin (copies k) → cvqcPrivate10_Word (width k) → ℂ)
    (ref : ({i : Fin ambient // i ∉ Set.range place} → Bool) → ℂ) :
    let L := fourForestJobPlacement place j h
    let updated := node.updateColumns pattern check pads raw (fun l => columns j (Fin.cast h.symm l))
    nativeDistillationAccepted pattern (node.placement L) check pads raw msg (fourForestState place columns ref) =
      fourForestState place (Function.update columns j (fun l => updated (Fin.cast h l))) ref := by
  intro L updated
  rw [fourForestState_job place j h columns ref,node.acceptedLeafBank]
  rw [fourForestState_job place j h (Function.update columns j _) ref,fourForestJobReference_update]
  simp only [Function.update_self]
  apply congrArg (fun a => fourLeafBankState L a (fourForestJobReference place j h columns ref))
  funext l
  exact congrArg updated (Fin.ext rfl).symm

end

end QSampVerif.Distillation

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeFourForestLeaf


set_option autoImplicit false
set_option maxRecDepth 7500
set_option maxHeartbeats 2700000

namespace QSampVerif.Distillation

open QAlgorithms QAlgorithms.Complexity PauliBinary NativeFixedTranscript
open scoped Classical

noncomputable section

variable {J : Type} [Fintype J] [DecidableEq J] {copies width : J → ℕ} {ambient : ℕ}

private abbrev cvqcPrivate11_Word (n : ℕ) := Fin n → ZMod 2

/-- The original wire embedding of one selected leaf of one job. -/
def fourForestLeaf (place : (Σ j, Fin (copies j) × Fin (width j)) ↪ Fin ambient)
    (j : J) (l : Fin (copies j)) : Fin (width j) ↪ Fin ambient where
  toFun q := place ⟨j,(l,q)⟩
  inj' {a b} h := congrArg Prod.snd
    ((Function.Embedding.sigmaMk (β := fun k => Fin (copies k) × Fin (width k)) j).injective (place.injective h))

private theorem cvqcPrivate11_otherLeaf_wire {place : (Σ j, Fin (copies j) × Fin (width j)) ↪ Fin ambient}
    {j k : J} {p : Fin (copies j)} {l : Fin (copies k)}
    (h : (⟨k,l⟩ : Σ q, Fin (copies q)) ≠ ⟨j,p⟩) (u : Fin (width k)) :
    place ⟨k,(l,u)⟩ ∉ Set.range (fourForestLeaf place j p) := by
  rintro ⟨q,hq⟩
  apply h
  exact (congrArg (fun a : Σ k, Fin (copies k) × Fin (width k) => (⟨a.1,a.2.1⟩ : Σ k, Fin (copies k)))
    (place.injective hq)).symm

/-- Replacing the word on a single forest leaf changes exactly that
leaf's amplitude factor. All other original jobs, leaves and unknown
spectator coordinates are evaluated exactly as before. -/
theorem fourForestState_replaceLeaf (place : (Σ j, Fin (copies j) × Fin (width j)) ↪ Fin ambient)
    (j : J) (p : Fin (copies j)) (columns : ∀ k, Fin (copies k) → cvqcPrivate11_Word (width k) → ℂ)
    (ref : ({i : Fin ambient // i ∉ Set.range place} → Bool) → ℂ)
    (pull : cvqcPrivate11_Word (width j) → cvqcPrivate11_Word (width j)) (x : Qubits ambient) :
    let e := fourForestLeaf place j p
    let put := (bitsEquiv (width j)) (pull ((bitsEquiv (width j)).symm (x ∘ e)))
    let new := Function.update columns j (Function.update (columns j) p (columns j p ∘ pull))
    fourForestState place columns ref (Steane.replaceBits e x put) = fourForestState place new ref x := by
  intro e put new
  let y := Steane.replaceBits e x put
  let get (k : J) (l : Fin (copies k)) (u : Qubits ambient) :=
    (bitsEquiv (width k)).symm (fun q => u (place ⟨k,(l,q)⟩))
  have hSame : get j p y = pull (get j p x) := by
    change (bitsEquiv (width j)).symm (y ∘ e) = pull ((bitsEquiv (width j)).symm (x ∘ e))
    have hy : y ∘ e = put := by
      funext q
      exact Steane.replaceBits_inside e x put q
    rw [hy]
    exact (bitsEquiv (width j)).symm_apply_apply _
  have hOther {k : J} {l : Fin (copies k)} (h : (⟨k,l⟩ : Σ q, Fin (copies q)) ≠ ⟨j,p⟩) :
      get k l y = get k l x := by
    apply congrArg (bitsEquiv (width k)).symm
    funext q
    exact Steane.replaceBits_outside e x put _ (cvqcPrivate11_otherLeaf_wire h q)
  have hRef : (fun i : {i : Fin ambient // i ∉ Set.range place} => y i.val) = fun i => x i.val := by
    funext i
    apply Steane.replaceBits_outside e x put
    rintro ⟨q,hq⟩
    exact i.property ⟨⟨j,(p,q)⟩,hq⟩
  change (∏ k, ∏ l, columns k l (get k l y)) * ref (fun i => y i.val) =
    (∏ k, ∏ l, new k l (get k l x)) * ref (fun i => x i.val)
  rw [hRef]
  congr 1
  apply Finset.prod_congr rfl
  intro k _
  by_cases hk : k = j
  · subst k
    change (∏ l, columns j l (get j l y)) = ∏ l, Function.update columns j _ j l (get j l x)
    rw [Function.update_self]
    apply Finset.prod_congr rfl
    intro l _
    by_cases hl : l = p
    · subst l
      rw [hSame,Function.update_self]
      rfl
    · have he : (⟨j,l⟩ : Σ q, Fin (copies q)) ≠ ⟨j,p⟩ :=
        fun he => hl ((Function.Embedding.sigmaMk (β := fun k => Fin (copies k)) j).injective he)
      rw [hOther he,Function.update_of_ne hl]
  · change (∏ l, columns k l (get k l y)) = ∏ l, Function.update columns j _ k l (get k l x)
    rw [Function.update_of_ne hk]
    apply Finset.prod_congr rfl
    intro l _
    rw [hOther (fun h => hk (congrArg Sigma.fst h))]

end

end QSampVerif.Distillation

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeFourForestSelection


set_option autoImplicit false
set_option maxRecDepth 7000
set_option maxHeartbeats 2300000

namespace QSampVerif.Distillation

open QAlgorithms QAlgorithms.Complexity PauliBinary
open scoped Classical

noncomputable section

variable {J : Type} [Fintype J] [DecidableEq J] {copies width : J → ℕ} {ambient : ℕ}

/-- Selected live leaves are specified by their original job and copy,
before the within-leaf physical row is chosen. -/
def forestSelectedWires (place : (Σ j, Fin (copies j) × Fin (width j)) ↪ Fin ambient)
    (select : (Σ j, Fin (copies j)) → Prop) : Set (Fin ambient) :=
  {w | ∃ a : (Σ j, Fin (copies j) × Fin (width j)), select ⟨a.1,a.2.1⟩ ∧ place a = w}

def forestColumn (place : (Σ j, Fin (copies j) × Fin (width j)) ↪ Fin ambient)
    (columns : ∀ j, Fin (copies j) → (Fin (width j) → ZMod 2) → ℂ)
    (a : Σ j, Fin (copies j)) (x : Qubits ambient) : ℂ :=
  columns a.1 a.2 ((bitsEquiv (width a.1)).symm (fun q => x (place ⟨a.1,(a.2,q)⟩)))

def forestSelectedProduct (place : (Σ j, Fin (copies j) × Fin (width j)) ↪ Fin ambient)
    (select : (Σ j, Fin (copies j)) → Prop)
    (columns : ∀ j, Fin (copies j) → (Fin (width j) → ZMod 2) → ℂ) : QState ambient :=
  fun x => ∏ a ∈ Finset.univ.filter select, forestColumn place columns a x

def SupportedAwayFrom (W : Set (Fin ambient)) (f : QState ambient) : Prop :=
  ∀ x y, (∀ j, j ∉ W → x j = y j) → f x = f y

/-- Typed resource factors on a selected subset of the original leaves
can be removed from the forest exactly. Their scalar branch weights and
all retired wires form a residual that is independent of those selected
wires. The reference may retain arbitrary correlations among the rest. -/
theorem fourForestState_select (place : (Σ j, Fin (copies j) × Fin (width j)) ↪ Fin ambient)
    (select : (Σ j, Fin (copies j)) → Prop)
    (columns chosen : ∀ j, Fin (copies j) → (Fin (width j) → ZMod 2) → ℂ)
    (ref : ({i : Fin ambient // i ∉ Set.range place} → Bool) → ℂ)
    (scale : (Σ j, Fin (copies j)) → ℂ)
    (hSelected : ∀ a, select a → columns a.1 a.2 = scale a • chosen a.1 a.2) :
    ∃ residual : QState ambient, SupportedAwayFrom (forestSelectedWires place select) residual ∧
      ∀ x, fourForestState place columns ref x = forestSelectedProduct place select chosen x * residual x := by
  let S := Finset.univ.filter select
  let rest := fun x : Qubits ambient => (∏ a ∈ Finset.univ.filter fun b => ¬select b, forestColumn place columns a x) *
    ref (fun j => x j.val)
  let residual := fun x : Qubits ambient => (∏ a ∈ S, scale a) * rest x
  refine ⟨residual,?_,?_⟩
  · intro x y h
    change (∏ a ∈ S, scale a) * rest x = (∏ a ∈ S, scale a) * rest y
    apply congrArg ((∏ a ∈ S, scale a) * ·)
    unfold rest
    congr 1
    · apply Finset.prod_congr rfl
      intro a ha
      change columns a.1 a.2 _ = columns a.1 a.2 _
      apply congrArg (columns a.1 a.2)
      apply congrArg (bitsEquiv (width a.1)).symm
      funext q
      apply h
      rintro ⟨other,ho,he⟩
      have hp := place.injective he
      subst other
      exact (Finset.mem_filter.mp ha).2 ho
    · apply congrArg ref
      funext j
      apply h
      rintro ⟨a,_,ha⟩
      exact j.property ⟨a,ha⟩
  · intro x
    change (∏ j, ∏ l, forestColumn place columns ⟨j,l⟩ x) * ref (fun i => x i.val) = _
    rw [← Fintype.prod_sigma (fun a => forestColumn place columns a x)]
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ select (fun a => forestColumn place columns a x)]
    have hProd : (∏ a ∈ S, forestColumn place columns a x) =
        ∏ a ∈ S, scale a * forestColumn place chosen a x := by
      apply Finset.prod_congr rfl
      intro a ha
      unfold forestColumn
      rw [hSelected a (Finset.mem_filter.mp ha).2,Pi.smul_apply,smul_eq_mul]
    change ((∏ a ∈ S, forestColumn place columns a x) * _) * _ = _
    rw [hProd,Finset.prod_mul_distrib]
    unfold forestSelectedProduct residual rest S
    ac_rfl

end

end QSampVerif.Distillation

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativePreparedBlockComposition


set_option autoImplicit false

namespace QSampVerif.Distillation

open QAlgorithms QAlgorithms.Complexity
open scoped Classical

section

variable {n : ℕ} {J : Type} [Fintype J] [DecidableEq J]

/-- An amplitude depends only on the indicated physical wires. -/
def SupportedWithin (W : Set (Fin n)) (f : QState n) : Prop :=
  ∀ x y, (∀ w ∈ W, x w = y w) → f x = f y

theorem SupportedWithin.away_of_disjoint {W V : Set (Fin n)} {f : QState n}
    (hf : SupportedWithin W f) (h : Disjoint W V) : SupportedAwayFrom V f := by
  intro x y hxy
  exact hf x y (fun w hw => hxy w (fun hv => Set.disjoint_left.mp h hw hv))

theorem SupportedAwayFrom.mul {V : Set (Fin n)} {f g : QState n}
    (hf : SupportedAwayFrom V f) (hg : SupportedAwayFrom V g) :
    SupportedAwayFrom V (fun x => f x * g x) := by
  intro x y hxy
  change f x * g x = f y * g y
  rw [hf x y hxy,hg x y hxy]

omit [Fintype J] [DecidableEq J] in
/-- Independence of each set of coordinates separately implies
independence of their union, even for a correlated residual state. -/
theorem SupportedAwayFrom.union {A B : Set (Fin n)} {f : QState n}
    (hA : SupportedAwayFrom A f) (hB : SupportedAwayFrom B f) : SupportedAwayFrom (A ∪ B) f := by
  intro x y h
  let z (i : Fin n) := if i ∈ A then y i else x i
  apply (hA x z (fun i hi => (if_neg hi).symm)).trans
  apply hB z y
  intro i hi
  by_cases ha : i ∈ A
  · exact if_pos ha
  · exact (if_neg ha).trans (h i (fun hu => hu.elim ha hi))

omit [Fintype J] [DecidableEq J] in
theorem SupportedAwayFrom.of_subset {A B : Set (Fin n)} {f : QState n}
    (h : SupportedAwayFrom B f) (hSubset : A ⊆ B) : SupportedAwayFrom A f :=
  fun x y hab => h x y (fun i hi => hab i (fun ha => hi (hSubset ha)))

omit [DecidableEq J] in
/-- The selected forest product reads exactly its selected physical
packet coordinates, regardless of the other original leaves. -/
theorem forestSelectedProduct_within {copies width : J → ℕ}
    (place : (Σ j, Fin (copies j) × Fin (width j)) ↪ Fin n)
    (select : (Σ j, Fin (copies j)) → Prop)
    (columns : ∀ j, Fin (copies j) → (Fin (width j) → ZMod 2) → ℂ) :
    SupportedWithin (forestSelectedWires place select) (forestSelectedProduct place select columns) := by
  intro x y h
  unfold forestSelectedProduct
  apply Finset.prod_congr rfl
  intro a ha
  unfold forestColumn
  apply congrArg (columns a.1 a.2)
  have he : (fun j => x (place ⟨a.1,a.2,j⟩)) = (fun j => y (place ⟨a.1,a.2,j⟩)) := by
    funext j
    exact h _ ⟨⟨a.1,a.2,j⟩,(Finset.mem_filter.mp ha).2,rfl⟩
  exact congrArg (fun w => (PauliBinary.bitsEquiv (width a.1)).symm w) he

omit [Fintype J] [DecidableEq J] in
/-- Disjoint sets of original leaves have disjoint physical supports
because they use the same injective original placement. -/
theorem forestSelectedWires_disjoint {copies width : J → ℕ}
    (place : (Σ j, Fin (copies j) × Fin (width j)) ↪ Fin n)
    (left right : (Σ j, Fin (copies j)) → Prop) (h : ∀ a, left a → ¬right a) :
    Disjoint (forestSelectedWires place left) (forestSelectedWires place right) := by
  apply Set.disjoint_left.mpr
  rintro w ⟨a,ha,he⟩ ⟨b,hb,hf⟩
  have hab := place.injective (he.trans hf.symm)
  subst b
  exact h _ ha hb

/-- The physical product with the completed blocks taken at their output
boundary and the other blocks at their original prepared boundary. -/
def preparedBlockProduct (done : Finset J) (seed result : J → QState n)
    (history : QState n) : QState n := fun x =>
  (∏ j, if j ∈ done then result j x else seed j x) * history x

/-- Independent original resource blocks may be processed in any order
without changing untouched factors. Each block retains its whole measured
residue. The accumulated residue ignores the used target support and
every block still awaiting processing. -/
theorem fold_preparedBlockProduct
    (W : J → Set (Fin n)) (active : Set (Fin n))
    (seed result : J → QState n) (act : J → QState n → QState n)
    (hDisjoint : ∀ i j, i ≠ j → Disjoint (W i) (W j))
    (hSeed : ∀ i, SupportedWithin (W i) (seed i))
    (hResult : ∀ i, SupportedWithin (W i) (result i))
    (hStep : ∀ i (external : QState n), SupportedAwayFrom (W i) external →
      ∃ ρ : QState n, SupportedWithin (W i) ρ ∧ SupportedAwayFrom active ρ ∧
        act i (fun x => seed i x * external x) = fun x => result i x * (ρ x * external x))
    (schedule : List J) (hNodup : schedule.Nodup) (done : Finset J)
    (hDone : ∀ j ∈ schedule, j ∉ done) (history : QState n)
    (hHistory : SupportedAwayFrom active history)
    (hPending : ∀ j, j ∉ done → SupportedAwayFrom (W j) history) :
    ∃ residual : QState n, SupportedAwayFrom active residual ∧
      (∀ j, j ∉ done ∪ schedule.toFinset → SupportedAwayFrom (W j) residual) ∧
      schedule.foldl (fun f j => act j f) (preparedBlockProduct done seed result history) =
        preparedBlockProduct (done ∪ schedule.toFinset) seed result residual := by
  induction schedule generalizing done history with
  | nil =>
      exact ⟨history,hHistory,by simpa using hPending,by simp⟩
  | cons i is ih =>
      have hi : i ∉ done := hDone i (List.mem_cons_self ..)
      let others (x : Qubits n) : ℂ :=
        ∏ j ∈ Finset.univ.erase i, if j ∈ done then result j x else seed j x
      let external : QState n := fun x => others x * history x
      have hOthers : SupportedAwayFrom (W i) others := by
        intro x y hxy
        apply Finset.prod_congr rfl
        intro j hj
        have hji := (Finset.mem_erase.mp hj).1
        by_cases hd : j ∈ done
        · simp only [if_pos hd]
          exact (hResult j).away_of_disjoint (hDisjoint j i hji) x y hxy
        · simp only [if_neg hd]
          exact (hSeed j).away_of_disjoint (hDisjoint j i hji) x y hxy
      have hBefore : preparedBlockProduct done seed result history = fun x => seed i x * external x := by
        funext x
        unfold preparedBlockProduct external others
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),if_neg hi,mul_assoc]
      obtain ⟨ρ,hWithin,hρ,hAct⟩ := hStep i external (hOthers.mul (hPending i hi))
      let after := fun x => ρ x * history x
      have hAfter : act i (preparedBlockProduct done seed result history) =
          preparedBlockProduct (insert i done) seed result after := by
        rw [hBefore,hAct]
        funext x
        unfold preparedBlockProduct external others after
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),if_pos (Finset.mem_insert_self ..)]
        have hp : (∏ j ∈ Finset.univ.erase i, if j ∈ insert i done then result j x else seed j x) =
            ∏ j ∈ Finset.univ.erase i, if j ∈ done then result j x else seed j x := by
          apply Finset.prod_congr rfl
          intro j hj
          simp only [Finset.mem_insert,(Finset.mem_erase.mp hj).1,false_or]
        rw [hp]
        ac_rfl
      have hRest : ∀ j ∈ is, j ∉ insert i done := by
        intro j hj he
        rcases Finset.mem_insert.mp he with e | hd
        · subst j
          exact (List.nodup_cons.mp hNodup).1 hj
        · exact hDone j (List.mem_cons_of_mem _ hj) hd
      have hAfterPending : ∀ j, j ∉ insert i done → SupportedAwayFrom (W j) after := by
        intro j hj
        have hne : i ≠ j := fun h => hj (h ▸ Finset.mem_insert_self ..)
        exact (hWithin.away_of_disjoint (hDisjoint i j hne)).mul (hPending j (fun h => hj (Finset.mem_insert_of_mem h)))
      have hSet : insert i done ∪ is.toFinset = done ∪ (i::is).toFinset := by
        ext j
        simp
      obtain ⟨residual,hRes,hResPending,hFold⟩ :=
        ih (List.nodup_cons.mp hNodup).2 (insert i done) hRest after (hρ.mul hHistory) hAfterPending
      rw [hSet] at hResPending hFold
      exact ⟨residual,hRes,hResPending,by rw [List.foldl_cons,hAfter,hFold]⟩

/-- Process independent prepared blocks while retaining a fixed
prepared factor on disjoint wires. The measured residue still ignores
the fixed wires and every active wire required by the continuation. -/
theorem fold_preparedBlockProduct_fixed
    (W : J → Set (Fin n)) (active fixedW : Set (Fin n)) (fixed : QState n)
    (seed result : J → QState n) (act : J → QState n → QState n)
    (hDisjoint : ∀ i j, i ≠ j → Disjoint (W i) (W j))
    (hFixedDisjoint : ∀ j, Disjoint fixedW (W j))
    (hFixed : SupportedWithin fixedW fixed)
    (hSeed : ∀ i, SupportedWithin (W i) (seed i))
    (hResult : ∀ i, SupportedWithin (W i) (result i))
    (hStep : ∀ i (external : QState n), SupportedAwayFrom (W i) external →
      ∃ ρ : QState n, SupportedWithin (W i) ρ ∧ SupportedAwayFrom active ρ ∧
        act i (fun x => seed i x * external x) = fun x => result i x * (ρ x * external x))
    (schedule : List J) (hNodup : schedule.Nodup) (done : Finset J)
    (hDone : ∀ j ∈ schedule, j ∉ done) (history : QState n)
    (hHistory : SupportedAwayFrom active history)
    (hFixedHistory : SupportedAwayFrom fixedW history)
    (hPending : ∀ j, j ∉ done → SupportedAwayFrom (W j) history) :
    ∃ residual : QState n, SupportedAwayFrom active residual ∧ SupportedAwayFrom fixedW residual ∧
      (∀ j, j ∉ done ∪ schedule.toFinset → SupportedAwayFrom (W j) residual) ∧
      schedule.foldl (fun f j => act j f) (fun x => fixed x * preparedBlockProduct done seed result history x) =
        (fun x => fixed x * preparedBlockProduct (done ∪ schedule.toFinset) seed result residual x) := by
  let ι : J ↪ J ⊕ Unit := ⟨Sum.inl,Sum.inl_injective⟩
  let W' : J ⊕ Unit → Set (Fin n) := Sum.elim W (fun _ => fixedW)
  let seed' : J ⊕ Unit → QState n := Sum.elim seed (fun _ => fixed)
  let result' : J ⊕ Unit → QState n := Sum.elim result (fun _ => fixed)
  let act' : J ⊕ Unit → QState n → QState n := Sum.elim act (fun _ => id)
  let folded := schedule.map ι
  have hMem (s : Finset J) (j : J) : Sum.inl j ∈ s.map ι ↔ j ∈ s := by
    simp [ι]
  have hOff (s : Finset J) : Sum.inr () ∉ s.map ι := by
    simp [ι]
  have hUnion : done.map ι ∪ folded.toFinset = (done ∪ schedule.toFinset).map ι := by
    ext a
    cases a with
    | inl j => simp [folded,ι]
    | inr u => simp [folded,ι]
  have hShape (s : Finset J) (ρ : QState n) :
      preparedBlockProduct (s.map ι) seed' result' ρ = fun x => fixed x * preparedBlockProduct s seed result ρ x := by
    funext x
    unfold preparedBlockProduct
    rw [Fintype.prod_sum_type]
    simp only [Fintype.prod_unique,seed',result',Sum.elim_inl,Sum.elim_inr,hMem,ite_self]
    ac_rfl
  have hDisjoint' (i j : J ⊕ Unit) (h : i ≠ j) : Disjoint (W' i) (W' j) := by
    rcases i with i | i <;> rcases j with j | j
    · exact hDisjoint i j (fun he => h (congrArg Sum.inl he))
    · exact (hFixedDisjoint i).symm
    · exact hFixedDisjoint j
    · exact (h (congrArg Sum.inr (Subsingleton.elim i j))).elim
  have hSeed' (i : J ⊕ Unit) : SupportedWithin (W' i) (seed' i) := by
    rcases i with i | i
    · exact hSeed i
    · exact hFixed
  have hResult' (i : J ⊕ Unit) : SupportedWithin (W' i) (result' i) := by
    rcases i with i | i
    · exact hResult i
    · exact hFixed
  have hStep' (i : J ⊕ Unit) (ext : QState n) (h : SupportedAwayFrom (W' i) ext) :
      ∃ ρ : QState n, SupportedWithin (W' i) ρ ∧ SupportedAwayFrom active ρ ∧
        act' i (fun x => seed' i x * ext x) = fun x => result' i x * (ρ x * ext x) := by
    rcases i with i | i
    · exact hStep i ext h
    · refine ⟨1,fun _ _ _ => rfl,fun _ _ _ => rfl,?_⟩
      funext x
      change fixed x * ext x = fixed x * ((1 : ℂ) * ext x)
      rw [one_mul]
  have hDone' (i : J ⊕ Unit) (h : i ∈ folded) : i ∉ done.map ι := by
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
    exact fun h => hDone j hj ((hMem done j).mp h)
  have hPending' (i : J ⊕ Unit) (h : i ∉ done.map ι) : SupportedAwayFrom (W' i) history := by
    rcases i with i | i
    · exact hPending i (fun hIn => h ((hMem done i).mpr hIn))
    · exact hFixedHistory
  obtain ⟨residual,hActive,hNext,hFold⟩ := fold_preparedBlockProduct W' active seed' result' act'
    hDisjoint' hSeed' hResult' hStep' folded (hNodup.map ι.injective) (done.map ι) hDone' history hHistory hPending'
  rw [hUnion] at hNext hFold
  have hRetired := hNext (.inr ()) (hOff _)
  have hOther (j : J) (hj : j ∉ done ∪ schedule.toFinset) : SupportedAwayFrom (W j) residual :=
    hNext (.inl j) (fun h => hj ((hMem _ j).mp h))
  rw [hShape,hShape] at hFold
  dsimp only [folded] at hFold
  rw [List.foldl_map] at hFold
  exact ⟨residual,hActive,hRetired,hOther,hFold⟩

end

end QSampVerif.Distillation

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativePreparedBlockWeight


set_option autoImplicit false

namespace QSampVerif.Distillation

open QAlgorithms QAlgorithms.Complexity
open scoped Classical

variable {n : ℕ} {J : Type} [Fintype J] [DecidableEq J]

/-- Sequential physical processing of disjoint prepared blocks
multiplies the incoming Born weight by their local conditional weights. -/
theorem fold_preparedBlockProduct_fixed_weight
    (W : J → Set (Fin n)) (active fixedW : Set (Fin n)) (fixed : QState n)
    (seed result : J → QState n) (act : J → QState n → QState n) (weight : J → ℝ)
    (hDisjoint : ∀ i j, i ≠ j → Disjoint (W i) (W j))
    (hFixedDisjoint : ∀ j, Disjoint fixedW (W j)) (hFixed : SupportedWithin fixedW fixed)
    (hSeed : ∀ i, SupportedWithin (W i) (seed i)) (hResult : ∀ i, SupportedWithin (W i) (result i))
    (hStep : ∀ i (external : QState n), SupportedAwayFrom (W i) external →
      ∃ ρ : QState n, SupportedWithin (W i) ρ ∧ SupportedAwayFrom active ρ ∧
        act i (fun x => seed i x * external x) = fun x => result i x * (ρ x * external x))
    (hWeight : ∀ i (external : QState n), SupportedAwayFrom (W i) external →
      bornWeight (act i (fun x => seed i x * external x)) = weight i * bornWeight (fun x => seed i x * external x))
    (schedule : List J) (hNodup : schedule.Nodup) (done : Finset J)
    (hDone : ∀ j ∈ schedule, j ∉ done) (history : QState n)
    (hHistory : SupportedAwayFrom active history) (hFixedHistory : SupportedAwayFrom fixedW history)
    (hPending : ∀ j, j ∉ done → SupportedAwayFrom (W j) history) :
    let input := fun x => fixed x * preparedBlockProduct done seed result history x
    bornWeight (schedule.foldl (fun f j => act j f) input) = (schedule.map weight).prod * bornWeight input := by
  induction schedule generalizing done history with
  | nil => simp
  | cons i later ih =>
    intro input
    have hi : i ∉ done := hDone i (List.mem_cons_self ..)
    let others (x : Qubits n) := ∏ j ∈ Finset.univ.erase i, if j ∈ done then result j x else seed j x
    let external : QState n := fun x => fixed x * (others x * history x)
    have hOthers : SupportedAwayFrom (W i) others := by
      intro x y hxy
      apply Finset.prod_congr rfl
      intro j hj
      have hAway := hDisjoint j i (Finset.mem_erase.mp hj).1
      by_cases hd : j ∈ done
      · simp only [if_pos hd]
        exact (hResult j).away_of_disjoint hAway x y hxy
      · simp only [if_neg hd]
        exact (hSeed j).away_of_disjoint hAway x y hxy
    have hInput : input = fun x => seed i x * external x := by
      funext x
      unfold input preparedBlockProduct external others
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),if_neg hi]
      ac_rfl
    have hMass : bornWeight (act i input) = weight i * bornWeight input := by
      rw [hInput]
      exact hWeight i external ((hFixed.away_of_disjoint (hFixedDisjoint i)).mul (hOthers.mul (hPending i hi)))
    obtain ⟨after,hActive,hFixedAfter,hPendingAfter,hAfter⟩ :=
      fold_preparedBlockProduct_fixed W active fixedW fixed seed result act hDisjoint hFixedDisjoint hFixed hSeed hResult hStep
        [i] (List.nodup_singleton i) done (fun j hj => (List.mem_singleton.mp hj).symm ▸ hi)
        history hHistory hFixedHistory hPending
    have hInserted : done ∪ ([i] : List J).toFinset = insert i done := by
      ext j
      simp only [List.toFinset_cons,List.toFinset_nil,Finset.mem_union,Finset.mem_insert,Finset.notMem_empty,false_or,or_comm]
    rw [hInserted] at hPendingAfter hAfter
    change act i input = _ at hAfter
    have hLater : ∀ j ∈ later, j ∉ insert i done := by
      intro j hj hIn
      rcases Finset.mem_insert.mp hIn with rfl | hOld
      · exact (List.nodup_cons.mp hNodup).1 hj
      · exact hDone j (List.mem_cons_of_mem _ hj) hOld
    change bornWeight (later.foldl (fun f j => act j f) (act i input)) = _
    rw [hAfter,ih (List.nodup_cons.mp hNodup).2 _ hLater after hActive hFixedAfter hPendingAfter,← hAfter,hMass]
    simp only [List.map_cons,List.prod_cons]
    ring

end QSampVerif.Distillation

end


