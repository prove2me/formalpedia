-- Prove2me | Definitions.hex_8a.hex_15.Def_CVQC_QuantumCircuits_0cae396bcb
-- name    : CVQC_QuantumCircuits_0cae396bcb
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T20:44:48.965234+00:00
-- url     : https://prove2.me/theorems/8a156944-9b7e-542a-8cad-cb92e27dfa2e
-- title:
--   Four Original Roster Focused Columns
-- statement:
--   - **Four Original Roster Focused Columns.** The original Four roster moves only the currently addressed job. All its other words remain beside the original prover reference.
--   - **Four Original Roster Raw Cut.** The literal response affects only the active job's word chart. The outer operator still acts on the entire joint physical state.
--   - **Four Original Roster Raw Path.** Pull a future independent key tape back along the original mixed-width Four schedule to the current physical words.
--   - **Four Original Roster Adaptive Reference.** Carry the original adaptive replies and their private Pauli labels through the mixed-width Four roster. Any fixed clear refinement gives the same ciphertext continuation at this support.
--
--   The corresponding formal source files are [Lem_QSampVerif_NativeFourOriginalRosterFocusedColumns](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeFourOriginalRosterFocusedColumns.lean), [Lem_QSampVerif_NativeFourOriginalRosterRawCut](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeFourOriginalRosterRawCut.lean), [Lem_QSampVerif_NativeFourOriginalRosterRawPath](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeFourOriginalRosterRawPath.lean), [Lem_QSampVerif_NativeFourOriginalRosterAdaptiveReference](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeFourOriginalRosterAdaptiveReference.lean), [Lem_QSampVerif_NativeFourOriginalRosterCleanDensity](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeFourOriginalRosterCleanDensity.lean), [Lem_QSampVerif_NativeFourOriginalRosterAdaptiveRows](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeFourOriginalRosterAdaptiveRows.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeFourOriginalRosterFocusedColumns.lean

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

import Definitions.hex_47.hex_fd.Def_CVQC_Cryptography_b8e2f635c4
import Definitions.hex_00.hex_a7.Def_CVQC_QuantumCircuits_614c81a42b
import Definitions.hex_7f.hex_83.Def_CVQC_Authentication_838a0334e1
import Definitions.hex_86.hex_3d.Def_CVQC_QuantumCircuits_24f3c66b91


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeFourOriginalRosterFocusedColumns


set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 10500

namespace QSampVerif.Distillation

open scoped Classical Matrix

private abbrev cvqcPrivate1_Word (n : ℕ) := Fin n → ZMod 2
private abbrev cvqcPrivate1_Key (n : ℕ) := cvqcPrivate1_Word n × cvqcPrivate1_Word n
private abbrev cvqcPrivate1_Order (d : ℕ) := fourTreeNodeOrder d
private abbrev cvqcPrivate1_Cut (d n : ℕ) (pattern : Fin n → Bool) (V : AddSubgroup (cvqcPrivate1_Word n)) (s : ℂ) (k : ℕ) :=
  FourOriginalClearFrontier pattern V s ((cvqcPrivate1_Order d).take k)

/-! The original Four roster moves only the currently addressed job.
All its other words remain beside the original prover reference. -/

abbrev FourOriginalRosterOtherWords {jobs d k : ℕ} (width : Fin jobs → ℕ) (h : k < jobs*(cvqcPrivate1_Order d).length) :=
  ∀ i : {i : Fin jobs // i ≠ fourOriginalRosterJob h},
    FourOriginalTreeWords d (width i.val) (fourOriginalRosterProgress d k i.val)

noncomputable def fourOriginalRosterFocusBefore {jobs d k : ℕ} (width : Fin jobs → ℕ)
    (h : k < jobs*(cvqcPrivate1_Order d).length) :
    FourOriginalRosterWords d width k ≃
      FourOriginalTreeWords d (width (fourOriginalRosterJob h)) (k%(cvqcPrivate1_Order d).length) × FourOriginalRosterOtherWords width h :=
  let j := fourOriginalRosterJob h
  let split := Equiv.piSplitAt j (fun i => FourOriginalTreeWords d (width i) (fourOriginalRosterProgress d k i))
  split.trans ((Equiv.cast (congrArg (FourOriginalTreeWords d (width j))
    (fourOriginalRosterProgress_current h))).prodCongr (Equiv.refl _))

noncomputable def fourOriginalRosterFocusAfter {jobs d k : ℕ} (width : Fin jobs → ℕ)
    (h : k < jobs*(cvqcPrivate1_Order d).length) :
    FourOriginalRosterWords d width (k+1) ≃
      FourOriginalTreeWords d (width (fourOriginalRosterJob h)) (k%(cvqcPrivate1_Order d).length+1) × FourOriginalRosterOtherWords width h :=
  let j := fourOriginalRosterJob h
  let split := Equiv.piSplitAt j (fun i => FourOriginalTreeWords d (width i) (fourOriginalRosterProgress d (k+1) i))
  let active := Equiv.cast (congrArg (FourOriginalTreeWords d (width j)) (fourOriginalRosterProgress_next h))
  let rest := Equiv.piCongrRight (fun i : {i : Fin jobs // i ≠ j} => Equiv.cast
    (congrArg (FourOriginalTreeWords d (width i.val)) (fourOriginalRosterProgress_away h i.val i.property)))
  split.trans (active.prodCongr rest)

namespace FourOriginalRosterClear

variable {jobs d k : ℕ} {width : Fin jobs → ℕ} {pattern : ∀ j, Fin (width j) → Bool}
  {V : ∀ j, AddSubgroup (cvqcPrivate1_Word (width j))} {s : Fin jobs → ℂ}

noncomputable def active (F : FourOriginalRosterClear d width pattern V s k) (h : k < jobs*(cvqcPrivate1_Order d).length) :
    let j := fourOriginalRosterJob h
    cvqcPrivate1_Cut d (width j) (pattern j) (V j) (s j) (k%(cvqcPrivate1_Order d).length) :=
  cast (congrArg (cvqcPrivate1_Cut d _ _ _ _) (fourOriginalRosterProgress_current h)) (F (fourOriginalRosterJob h))

noncomputable def spectator (F : FourOriginalRosterClear d width pattern V s k) (h : k < jobs*(cvqcPrivate1_Order d).length)
    (key : FourOriginalRosterKeys d width k) {S : Type*} (aux : S → ℂ) : FourOriginalRosterOtherWords width h × S → ℂ :=
  fun x => (∏ i : {i : Fin jobs // i ≠ fourOriginalRosterJob h},
    (F i.val).padded (key i.val) (fun _ : Unit => 1) (x.1 i,())) * aux x.2

private theorem cvqcPrivate1_padded_cast {n : ℕ} {p : Fin n → Bool} {W : AddSubgroup (cvqcPrivate1_Word n)} {c : ℂ}
    {a b : ℕ} (h : a = b) (F : cvqcPrivate1_Cut d n p W c a) (key : FourOriginalTreeKeys d n a)
    (x : FourOriginalTreeWords d n a) :
    (cast (congrArg (cvqcPrivate1_Cut d n p W c) h) F).padded (cast (congrArg (FourOriginalTreeKeys d n) h) key)
      (fun _ : Unit => 1) (cast (congrArg (FourOriginalTreeWords d n) h) x,()) = F.padded key (fun _ : Unit => 1) (x,()) := by
  subst b
  rfl

/-- Reindex the actual entering vector as the local job's padded
factor with the unchanged other jobs and reference as its spectator. -/
theorem padded_focus_before (F : FourOriginalRosterClear d width pattern V s k) (h : k < jobs*(cvqcPrivate1_Order d).length)
    (key : FourOriginalRosterKeys d width k) {S : Type*} (aux : S → ℂ) (x : FourOriginalRosterWords d width k × S) :
    let j := fourOriginalRosterJob h
    let e := fourOriginalRosterFocusBefore width h
    let localKey := cast (congrArg (FourOriginalTreeKeys d (width j)) (fourOriginalRosterProgress_current h)) (key j)
    F.padded key aux x = (F.active h).padded localKey (F.spectator h key aux) ((e x.1).1,((e x.1).2,x.2)) := by
  intro j e localKey
  let z := x.1 j
  let activeWord := cast (congrArg (FourOriginalTreeWords d (width j)) (fourOriginalRosterProgress_current h)) z
  let otherWords : FourOriginalRosterOtherWords width h := fun i => x.1 i.val
  have hShape : e x.1 = (activeWord,otherWords) := rfl
  have hLocal : (F.active h).padded localKey (fun _ : Unit => 1) (activeWord,()) =
      (F j).padded (key j) (fun _ : Unit => 1) (z,()) := cvqcPrivate1_padded_cast (fourOriginalRosterProgress_current h) (F j) (key j) z
  rw [hShape]
  unfold padded
  rw [Fintype.prod_eq_mul_prod_subtype_ne _ j, ← hLocal]
  simp only [FourOriginalClearFrontier.padded, spectator, otherWords, mul_one, mul_assoc]
  rfl

theorem advance_active (F : FourOriginalRosterClear d width pattern V s k) (h : k < jobs*(cvqcPrivate1_Order d).length)
    (q : cvqcPrivate1_Key (3*width (fourOriginalRosterJob h))) (y : cvqcPrivate1_Word (3*width (fourOriginalRosterJob h))) :
    let j := fourOriginalRosterJob h
    cast (congrArg (cvqcPrivate1_Cut d (width j) (pattern j) (V j) (s j)) (fourOriginalRosterProgress_next h)) (F.advance h q y j) =
      fourOriginalClearAdvance (pattern j) (V j) (s j) (k%(cvqcPrivate1_Order d).length) (F.active h) q y := by
  simp only [advance, active, dif_pos rfl, cast_cast, cast_eq]

theorem advance_away (F : FourOriginalRosterClear d width pattern V s k) (h : k < jobs*(cvqcPrivate1_Order d).length)
    (q : cvqcPrivate1_Key (3*width (fourOriginalRosterJob h))) (y : cvqcPrivate1_Word (3*width (fourOriginalRosterJob h)))
    (i : Fin jobs) (hi : i ≠ fourOriginalRosterJob h) :
    F.advance h q y i =
      cast (congrArg (cvqcPrivate1_Cut d (width i) (pattern i) (V i) (s i)) (fourOriginalRosterProgress_away h i hi).symm) (F i) := by
  simp only [advance,dif_neg hi]

/-- After the accepted clear refinement, the local job changes and
the other physical words retain precisely the entering spectator. -/
theorem padded_focus_after (F : FourOriginalRosterClear d width pattern V s k) (h : k < jobs*(cvqcPrivate1_Order d).length)
    (q : cvqcPrivate1_Key (3*width (fourOriginalRosterJob h))) (y : cvqcPrivate1_Word (3*width (fourOriginalRosterJob h)))
    (key : FourOriginalRosterKeys d width k) {S : Type*} (aux : S → ℂ) (x : FourOriginalRosterWords d width (k+1) × S) :
    let j := fourOriginalRosterJob h
    let e := fourOriginalRosterFocusAfter width h
    let live := (fourOriginalRosterKeyAtCut width pattern h key).1
    let localKey := cast (congrArg (FourOriginalTreeKeys d (width j)) (fourOriginalRosterProgress_next h)) (live j)
    let Z := fourOriginalClearAdvance (pattern j) (V j) (s j) (k%(cvqcPrivate1_Order d).length) (F.active h) q y
    (F.advance h q y).padded live aux x = Z.padded localKey (F.spectator h key aux) ((e x.1).1,((e x.1).2,x.2)) := by
  intro j e live localKey Z
  let activeWord := cast (congrArg (FourOriginalTreeWords d (width j)) (fourOriginalRosterProgress_next h)) (x.1 j)
  let otherWords : FourOriginalRosterOtherWords width h :=
    fun i => cast (congrArg (FourOriginalTreeWords d (width i.val)) (fourOriginalRosterProgress_away h i.val i.property))
      (x.1 i.val)
  have hShape : e x.1 = (activeWord,otherWords) := rfl
  have hLocal := cvqcPrivate1_padded_cast (fourOriginalRosterProgress_next h) (F.advance h q y j) (live j) (x.1 j)
  rw [F.advance_active h q y] at hLocal
  change Z.padded localKey (fun _ : Unit => 1) (activeWord,()) =
    (F.advance h q y j).padded (live j) (fun _ : Unit => 1) (x.1 j,()) at hLocal
  have hOther (i : {i : Fin jobs // i ≠ j}) :
      (F.advance h q y i.val).padded (live i.val) (fun _ : Unit => 1) (x.1 i.val,()) =
      (F i.val).padded (key i.val) (fun _ : Unit => 1) (otherWords i,()) := by
    let he := fourOriginalRosterProgress_away h i.val i.property
    let state := cvqcPrivate1_Cut d (width i.val) (pattern i.val) (V i.val) (s i.val)
    let book := FourOriginalTreeKeys d (width i.val)
    have hClear : cast (congrArg state he) (F.advance h q y i.val) = F i.val := by
      rw [F.advance_away h q y i.val i.property]
      exact (Equiv.cast (congrArg state he)).apply_symm_apply (F i.val)
    have hKey : cast (congrArg book he) (live i.val) = key i.val := by
      change cast (congrArg book he) ((fourOriginalRosterKeyAtCut width pattern h key).1 i.val) = key i.val
      rw [fourOriginalRosterKeyAtCut_away width pattern h key i.val i.property]
      exact (Equiv.cast (congrArg book he)).apply_symm_apply (key i.val)
    have hP := cvqcPrivate1_padded_cast he (F.advance h q y i.val) (live i.val) (x.1 i.val)
    change (cast (congrArg state he) (F.advance h q y i.val)).padded (cast (congrArg book he) (live i.val))
      (fun _ : Unit => 1) (otherWords i,()) = _ at hP
    rw [hClear,hKey] at hP
    exact hP.symm
  rw [hShape]
  unfold padded
  rw [Fintype.prod_eq_mul_prod_subtype_ne _ j, ← hLocal]
  have hProduct : (∏ i : {i : Fin jobs // i ≠ j},
      (F.advance h q y i.val).padded (live i.val) (fun _ : Unit => 1) (x.1 i.val,())) =
      ∏ i : {i : Fin jobs // i ≠ j}, (F i.val).padded (key i.val) (fun _ : Unit => 1) (otherWords i,()) :=
    Finset.prod_congr rfl (fun i _ => hOther i)
  rw [hProduct]
  simp only [FourOriginalClearFrontier.padded, spectator, mul_one, mul_assoc]
  rfl

end FourOriginalRosterClear

end QSampVerif.Distillation

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeFourOriginalRosterRawCut


set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 9700
set_option cleanup.letToHave false

namespace QSampVerif.Distillation

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript CCZInjection
open FourOriginalClearFrontier
open scoped Classical Matrix

private abbrev cvqcPrivate2_Word (n : ℕ) := Fin n → ZMod 2
private abbrev cvqcPrivate2_Key (n : ℕ) := cvqcPrivate2_Word n × cvqcPrivate2_Word n
private abbrev cvqcPrivate2_Order (d : ℕ) := fourTreeNodeOrder d

variable {jobs d k ambient : ℕ} {width : Fin jobs → ℕ} {pattern : ∀ j, Fin (width j) → Bool}
  {V : ∀ j, AddSubgroup (cvqcPrivate2_Word (width j))} {s : Fin jobs → ℂ}

/-- The literal response affects only the active job's word chart.
The outer operator still acts on the entire joint physical state. -/
noncomputable def fourOriginalRosterRawResidual
    (F : FourOriginalRosterClear d width pattern V s k) (h : k < jobs*(cvqcPrivate2_Order d).length)
    {S : Type*} [Fintype S] [DecidableEq S]
    (step : RoundStep ambient) (msg : Str) (raw : Qubits step.outW.length)
    (select : Qubits step.outW.length → cvqcPrivate2_Word (3*width (fourOriginalRosterJob h)))
    (G : Matrix (Qubits ambient) (FourOriginalRosterWords d width k × S) ℂ)
    (q : cvqcPrivate2_Key (3*width (fourOriginalRosterJob h))) : Matrix (Qubits ambient) (FourOriginalRosterWords d width (k+1) × S) ℂ :=
  let j := fourOriginalRosterJob h
  let E := nativeFourLiveCoordinates (S := S) (fourOriginalRosterFocusBefore width h)
  let A := nativeFourLiveCoordinates (S := S) (fourOriginalRosterFocusAfter width h)
  (fourOriginalFixedRawResidual (pattern j) (fun _ => step) (fun _ => msg) (fun _ => raw) (fun _ => select)
    (k%(cvqcPrivate2_Order d).length) (G.submatrix id E.symm) (F.active h) q).submatrix id A

/-- The joint ciphertext response depends on the physical fault
support, with no dependence on the private clear reply. -/
theorem fourOriginalRosterRawResidual_eq_of_bad {V' : ∀ j, AddSubgroup (cvqcPrivate2_Word (width j))} {s' : Fin jobs → ℂ}
    (F : FourOriginalRosterClear d width pattern V s k) (F' : FourOriginalRosterClear d width pattern V' s' k)
    (h : k < jobs*(cvqcPrivate2_Order d).length) {S : Type*} [Fintype S] [DecidableEq S]
    (step : RoundStep ambient) (msg : Str) (raw : Qubits step.outW.length)
    (select : Qubits step.outW.length → cvqcPrivate2_Word (3*width (fourOriginalRosterJob h)))
    (G : Matrix (Qubits ambient) (FourOriginalRosterWords d width k × S) ℂ)
    (q : cvqcPrivate2_Key (3*width (fourOriginalRosterJob h))) (hBad : ∀ i, (F i).bad = (F' i).bad) :
    fourOriginalRosterRawResidual F h step msg raw select G q = fourOriginalRosterRawResidual F' h step msg raw select G q := by
  let j := fourOriginalRosterJob h
  let E := nativeFourLiveCoordinates (S := S) (fourOriginalRosterFocusBefore width h)
  let A := nativeFourLiveCoordinates (S := S) (fourOriginalRosterFocusAfter width h)
  have hClear := FourOriginalRosterClear.bad_cast_eq (d := d) (fourOriginalRosterProgress_current h) (F j) (F' j) (hBad j)
  exact congrArg (fun T => T.submatrix id A) (fourOriginalFixedRawResidual_eq_of_bad (pattern j)
    (fun _ => step) (fun _ => msg) (fun _ => raw) (fun _ => select) (k%(cvqcPrivate2_Order d).length)
    (G.submatrix id E.symm) (F.active h) (F'.active h) q hClear)

/-- The global mixed-width cut spends exactly the incoming joint
reference over all native replies and Pauli labels. -/
theorem fourOriginalRosterRawResidual_reference
    (F : FourOriginalRosterClear d width pattern V s k) (h : k < jobs*(cvqcPrivate2_Order d).length)
    {S : Type*} [Fintype S] [DecidableEq S] (Ω : Matrix S S ℂ)
    (step : RoundStep ambient) (msg : Str) (select : Qubits step.outW.length → cvqcPrivate2_Word (3*width (fourOriginalRosterJob h)))
    (G : Matrix (Qubits ambient) (FourOriginalRosterWords d width k × S) ℂ) :
    (∑ raw : Qubits step.outW.length, ∑ q : cvqcPrivate2_Key (3*width (fourOriginalRosterJob h)),
      refMass (liveReference (FourOriginalRosterWords d width (k+1)) Ω)
        (fourOriginalRosterRawResidual F h step msg raw select G q)) =
    refMass (liveReference (FourOriginalRosterWords d width k) Ω) G := by
  let j := fourOriginalRosterJob h
  let r := k%(cvqcPrivate2_Order d).length
  let Ref := FourOriginalRosterOtherWords width h
  let E := nativeFourLiveCoordinates (S := S) (fourOriginalRosterFocusBefore width h)
  let A := nativeFourLiveCoordinates (S := S) (fourOriginalRosterFocusAfter width h)
  let K := G.submatrix id E.symm
  let μ := liveReference Ref Ω
  let L (raw : Qubits step.outW.length) (q : cvqcPrivate2_Key (3*width j)) :=
    fourOriginalFixedRawResidual (pattern j) (fun _ => step) (fun _ => msg) (fun _ => raw) (fun _ => select) r K (F.active h) q
  have hMass (raw : Qubits step.outW.length) (q : cvqcPrivate2_Key (3*width j)) :
    refMass (liveReference (FourOriginalRosterWords d width (k+1)) Ω)
      (fourOriginalRosterRawResidual F h step msg raw select G q) =
        refMass (liveReference (FourOriginalTreeWords d (width j) (r+1)) μ) (L raw q) := by
    let T := L raw q
    have href := liveReference_reindex (fourOriginalRosterFocusAfter width h) Ω (T.submatrix id A)
    change refMass (liveReference (FourOriginalTreeWords d (width j) (r+1)) μ) ((T.submatrix id A).submatrix id A.symm) = _ at href
    have hReindex : (T.submatrix id A).submatrix id A.symm = T := by
      ext u v
      simp only [Matrix.submatrix_apply,id_eq,Equiv.apply_symm_apply]
    rw [hReindex] at href
    exact href.symm
  simp only [hMass]
  exact (fourOriginalFixedRawResidual_reference (pattern j) step msg select r (fourOriginalRosterNodeRange h)
    (F.active h) K μ).trans (liveReference_reindex (fourOriginalRosterFocusBefore width h) Ω G)

/-- One measured key can be averaged on the actual mixed-width Four
roster cut. This leaves the other jobs' complete live words and the
shared reference on the same observed raw branch. -/
theorem nativeFourOriginalRosterRawCut_eq
    (F : FourOriginalRosterClear d width pattern V s k) (h : k < jobs*(cvqcPrivate2_Order d).length)
    (hs : s (fourOriginalRosterJob h) ≠ 0) {S : Type*} [Fintype S] [DecidableEq S] (aux : S → ℂ)
    (step : RoundStep ambient) (msg : Str) (raw : Qubits step.outW.length)
    (select : Qubits step.outW.length → cvqcPrivate2_Word (3*width (fourOriginalRosterJob h)))
    (G : Matrix (Qubits ambient) (FourOriginalRosterWords d width k × S) ℂ)
    (live : FourOriginalRosterKeys d width (k+1)) :
    let j := fourOriginalRosterJob h
    let enter := fourOriginalRosterKeyAtCut width pattern h
    (Fintype.card (cvqcPrivate2_Key (3*width j)) : ℂ)⁻¹ • (∑ pad : cvqcPrivate2_Key (3*width j),
      if supportedCSSReport (V j) (trapBlock (select raw+pad.1)) then
        amplitudeDensity (answerOperator step msg raw *ᵥ (G *ᵥ F.padded (enter.symm (live,pad)) aux)) else 0) =
    ∑ q : cvqcPrivate2_Key (3*width j), ∑ y : cvqcPrivate2_Word (3*width j), if supportedCSSReport (V j) (trapBlock y) then
      amplitudeDensity (fourOriginalRosterRawResidual F h step msg raw select G q *ᵥ (F.advance h q y).padded live aux)
      else 0 := by
  intro j enter
  let r := k%(cvqcPrivate2_Order d).length
  let E := nativeFourLiveCoordinates (S := S) (fourOriginalRosterFocusBefore width h)
  let A := nativeFourLiveCoordinates (S := S) (fourOriginalRosterFocusAfter width h)
  let book := FourOriginalTreeKeys d (width j)
  let localLive := cast (congrArg book (fourOriginalRosterProgress_next h)) (live j)
  let localCut := fourOriginalKeyAtCut (pattern j) r (fourOriginalRosterNodeRange h)
  let key (pad : cvqcPrivate2_Key (3*width j)) := enter.symm (live,pad)
  let localAux := F.spectator h (key 0) aux
  let localG := G.submatrix id E.symm
  have hCut (pad : cvqcPrivate2_Key (3*width j)) : enter (key pad) = (live,pad) := enter.apply_symm_apply _
  have hOtherKey (pad : cvqcPrivate2_Key (3*width j)) (i : {i : Fin jobs // i ≠ j}) : key pad i.val = key 0 i.val := by
    let he := Equiv.cast (congrArg (FourOriginalTreeKeys d (width i.val))
      (fourOriginalRosterProgress_away h i.val i.property).symm)
    have hAt (b : cvqcPrivate2_Key (3*width j)) : live i.val = he (key b i.val) := by
      have h := fourOriginalRosterKeyAtCut_away width pattern h (key b) i.val i.property
      change (enter (key b)).1 i.val = he (key b i.val) at h
      rw [hCut b] at h
      exact h
    exact he.injective ((hAt pad).symm.trans (hAt 0))
  have hAux (pad : cvqcPrivate2_Key (3*width j)) : F.spectator h (key pad) aux = localAux := by
    funext x
    unfold localAux FourOriginalRosterClear.spectator
    apply congrArg (· * aux x.2)
    exact Finset.prod_congr rfl fun i _ => congrArg (fun p =>
      (F i.val).padded p (fun _ : Unit => 1) (x.1 i,())) (hOtherKey pad i)
  have hLocalKey (pad : cvqcPrivate2_Key (3*width j)) :
      cast (congrArg book (fourOriginalRosterProgress_current h)) (key pad j) = localCut.symm (localLive,pad) := by
    have hEq := fourOriginalRosterKeyAtCut_active width pattern h (key pad)
    change cast (congrArg book (fourOriginalRosterProgress_next h)) ((enter (key pad)).1 j) =
      (localCut (cast (congrArg book (fourOriginalRosterProgress_current h)) (key pad j))).1 ∧
      (enter (key pad)).2 = (localCut (cast (congrArg book (fourOriginalRosterProgress_current h)) (key pad j))).2 at hEq
    rw [hCut pad] at hEq
    exact localCut.eq_symm_apply.mpr (Prod.ext hEq.1.symm hEq.2.symm)
  have hInput (pad : cvqcPrivate2_Key (3*width j)) : G *ᵥ F.padded (key pad) aux =
      localG *ᵥ (F.active h).padded (localCut.symm (localLive,pad)) localAux := by
    have hp : F.padded (key pad) aux = ((F.active h).padded (localCut.symm (localLive,pad)) localAux) ∘ E := by
      funext x
      have he := F.padded_focus_before h (key pad) aux x
      change F.padded (key pad) aux x = (F.active h).padded
        (cast (congrArg book (fourOriginalRosterProgress_current h)) (key pad j)) (F.spectator h (key pad) aux) (E x) at he
      rw [hLocalKey pad,hAux pad] at he
      exact he
    rw [hp]
    exact (Matrix.submatrix_mulVec_equiv G ((F.active h).padded (localCut.symm (localLive,pad)) localAux) id E.symm).symm
  have hOutput (q : cvqcPrivate2_Key (3*width j)) (y : cvqcPrivate2_Word (3*width j)) :
      fourOriginalRosterRawResidual F h step msg raw select G q *ᵥ (F.advance h q y).padded live aux =
      fourOriginalFixedRawResidual (pattern j) (fun _ => step) (fun _ => msg) (fun _ => raw) (fun _ => select) r
        localG (F.active h) q *ᵥ (fourOriginalClearAdvance (pattern j) (V j) (s j) r (F.active h) q y).padded localLive localAux := by
    let Z := fourOriginalClearAdvance (pattern j) (V j) (s j) r (F.active h) q y
    have hp : (F.advance h q y).padded live aux = (Z.padded localLive localAux) ∘ A := by
      funext x
      have he := F.padded_focus_after h q y (key 0) aux x
      change (F.advance h q y).padded (enter (key 0)).1 aux x =
        Z.padded (cast (congrArg book (fourOriginalRosterProgress_next h)) ((enter (key 0)).1 j)) localAux (A x) at he
      rw [hCut 0] at he
      exact he
    rw [hp, fourOriginalRosterRawResidual, Matrix.submatrix_mulVec_equiv,
      Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id, Function.comp_id]
  have hInput' (pad : cvqcPrivate2_Key (3*width j)) : G *ᵥ F.padded (enter.symm (live,pad)) aux =
      localG *ᵥ (F.active h).padded (localCut.symm (localLive,pad)) localAux := hInput pad
  simp only [hInput', hOutput]
  exact nativeFourOriginalFixedRawCut_eq (pattern j) (V j) (s j) hs localAux (fun _ => step) (fun _ => msg)
    (fun _ => raw) (fun _ => select) r (fourOriginalRosterNodeRange h) (F.active h) localG localLive

end QSampVerif.Distillation

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeFourOriginalRosterRawPath


set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 10800
set_option cleanup.letToHave false

namespace QSampVerif.Distillation

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript CCZInjection FourOriginalClearFrontier
open scoped Classical Matrix

private abbrev cvqcPrivate3_Word (n : ℕ) := Fin n → ZMod 2
private abbrev cvqcPrivate3_Key (n : ℕ) := cvqcPrivate3_Word n × cvqcPrivate3_Word n
private abbrev cvqcPrivate3_Order (d : ℕ) := fourTreeNodeOrder d
private abbrev cvqcPrivate3_W {jobs : ℕ} (d : ℕ) (width : Fin jobs → ℕ) (k : ℕ) := 3*fourOriginalRosterWidth d width k

private theorem cvqcPrivate3_castWord_add {a b : ℕ} (h : a = b) (x y : cvqcPrivate3_Word (3*a)) :
    cast (congrArg (fun n => cvqcPrivate3_Word (3*n)) h) (x+y) =
      cast (congrArg (fun n => cvqcPrivate3_Word (3*n)) h) x + cast (congrArg (fun n => cvqcPrivate3_Word (3*n)) h) y := by
  subst b
  rfl

private theorem cvqcPrivate3_castKey_fst {a b : ℕ} (h : a = b) (p : cvqcPrivate3_Key (3*a)) :
    (cast (congrArg (fun n => cvqcPrivate3_Key (3*n)) h) p).1 = cast (congrArg (fun n => cvqcPrivate3_Word (3*n)) h) p.1 := by
  subst b
  rfl

variable {jobs d ambient : ℕ} {width : Fin jobs → ℕ} {pattern : ∀ j, Fin (width j) → Bool}
  {V : ∀ j, AddSubgroup (cvqcPrivate3_Word (width j))} {s : Fin jobs → ℂ}

/-- Pull a future independent key tape back along the original
mixed-width Four schedule to the current physical words. -/
noncomputable def fourOriginalRosterKeySuffix (pattern : ∀ j, Fin (width j) → Bool)
    (finish : ∀ k, FourOriginalRosterKeys d width k) :
    (k h : ℕ) → FutureUseMasks (cvqcPrivate3_W d width) k h → FourOriginalRosterKeys d width k
  | k,0,_ => finish k
  | k,h+1,(pad,tail) => if hk : k < jobs*(cvqcPrivate3_Order d).length then
      let hWidth : fourOriginalRosterWidth d width k = width (fourOriginalRosterJob hk) := by
        simp only [fourOriginalRosterWidth, dif_pos hk]
      (fourOriginalRosterKeyAtCut width pattern hk).symm
        (fourOriginalRosterKeySuffix pattern finish (k+1) h tail, cast (congrArg (fun n => cvqcPrivate3_Key (3*n)) hWidth) pad)
    else fun _ _ => 0

/-- The original accept predicate for each physical report of the
mixed-width Four roster, including the readiness guard. -/
noncomputable def fourOriginalRosterAccept (V : ∀ j, AddSubgroup (cvqcPrivate3_Word (width j))) (ready : ℕ → Bool)
    (k : ℕ) : Finset (cvqcPrivate3_Word (cvqcPrivate3_W d width k)) :=
  if hk : k < jobs*(cvqcPrivate3_Order d).length then
    let hWidth : fourOriginalRosterWidth d width k = width (fourOriginalRosterJob hk) := by
      simp only [fourOriginalRosterWidth, dif_pos hk]
    if ready k then Finset.univ.filter (fun y =>
      supportedCSSReport (V (fourOriginalRosterJob hk)) (trapBlock (cast (congrArg (fun n => cvqcPrivate3_Word (3*n)) hWidth) y)))
    else ∅
  else ∅

noncomputable def fourOriginalRosterResidualAt {S : Type*} [Fintype S] [DecidableEq S]
    (step : ℕ → RoundStep ambient) (msg : ℕ → Str) (raw : ∀ k, Qubits (step k).outW.length)
    (select : ∀ k, Qubits (step k).outW.length → cvqcPrivate3_Word (cvqcPrivate3_W d width k)) (k : ℕ)
    (G : Matrix (Qubits ambient) (FourOriginalRosterWords d width k × S) ℂ)
    (F : FourOriginalRosterClear d width pattern V s k) (q : cvqcPrivate3_Key (cvqcPrivate3_W d width k)) :
    Matrix (Qubits ambient) (FourOriginalRosterWords d width (k+1) × S) ℂ :=
  if hk : k < jobs*(cvqcPrivate3_Order d).length then
    let hWidth : fourOriginalRosterWidth d width k = width (fourOriginalRosterJob hk) := by
      simp only [fourOriginalRosterWidth, dif_pos hk]
    fourOriginalRosterRawResidual F hk (step k) (msg k) (raw k)
      (fun v => cast (congrArg (fun n => cvqcPrivate3_Word (3*n)) hWidth) (select k v)) G (cast (congrArg (fun n => cvqcPrivate3_Key (3*n)) hWidth) q)
  else 0

theorem fourOriginalRosterResidualAt_eq_of_bad {V' : ∀ j, AddSubgroup (cvqcPrivate3_Word (width j))} {s' : Fin jobs → ℂ}
    {S : Type*} [Fintype S] [DecidableEq S]
    (step : ℕ → RoundStep ambient) (msg : ℕ → Str) (raw : ∀ k, Qubits (step k).outW.length)
    (select : ∀ k, Qubits (step k).outW.length → cvqcPrivate3_Word (cvqcPrivate3_W d width k)) (k : ℕ)
    (G : Matrix (Qubits ambient) (FourOriginalRosterWords d width k × S) ℂ)
    (F : FourOriginalRosterClear d width pattern V s k) (F' : FourOriginalRosterClear d width pattern V' s' k)
    (q : cvqcPrivate3_Key (cvqcPrivate3_W d width k)) (hBad : ∀ i, (F i).bad = (F' i).bad) :
    fourOriginalRosterResidualAt step msg raw select k G F q = fourOriginalRosterResidualAt step msg raw select k G F' q := by
  unfold fourOriginalRosterResidualAt
  split
  · exact fourOriginalRosterRawResidual_eq_of_bad F F' _ _ _ _ _ _ _ hBad
  · rfl

/-- The exact physical average on the literal original Four clock
equals its chronological clear and ciphertext expansion. Different
jobs can have different live word widths. -/
theorem nativeFourOriginalRosterFixedRawPath_eq {S : Type*} [Fintype S] [DecidableEq S]
    (aux : S → ℂ) (hs : ∀ j, s j ≠ 0)
    (step : ℕ → RoundStep ambient) (msg : ℕ → Str) (raw : ∀ k, Qubits (step k).outW.length)
    (select : ∀ k, Qubits (step k).outW.length → cvqcPrivate3_Word (cvqcPrivate3_W d width k)) (ready : ℕ → Bool)
    (finish : ∀ k, FourOriginalRosterKeys d width k) (k h : ℕ) (hk : k+h ≤ jobs*(cvqcPrivate3_Order d).length)
    (G : Matrix (Qubits ambient) (FourOriginalRosterWords d width k × S) ℂ) (F : FourOriginalRosterClear d width pattern V s k) :
    let m := cvqcPrivate3_W d width
    let accept := fourOriginalRosterAccept (d := d) V ready
    let seed (j t : ℕ) (tape : FutureUseMasks m j t) (ψ : FourOriginalRosterClear d width pattern V s j) :=
      ψ.padded (fourOriginalRosterKeySuffix pattern finish j t tape) aux
    (Fintype.card (FutureUseMasks m k h) : ℂ)⁻¹ •
      (∑ tape : FutureUseMasks m k h, nativePacketPhysicalSuffix m step msg raw select accept k h tape
        (amplitudeDensity (G *ᵥ seed k h tape F))) =
    nativeFourFramedSuffix m accept (fourOriginalRosterResidualAt step msg raw select)
      (fun _ ψ q y => ψ.advanceAt q y) (fun j ψ => ψ.padded (finish j) aux) k h G F := by
  intro m accept seed
  apply nativeFourFramedSuffix_eq_original m step msg raw select accept _ _ seed (jobs*(cvqcPrivate3_Order d).length) _ k h hk G F
  intro j t hFit tail K ψ
  have hj : j < jobs*(cvqcPrivate3_Order d).length := by omega
  let live := fourOriginalRosterKeySuffix pattern finish (j+1) t tail
  by_cases hReady : ready j = true
  · let hWidth : fourOriginalRosterWidth d width j = width (fourOriginalRosterJob hj) := by
      simp only [fourOriginalRosterWidth, dif_pos hj]
    let E := Equiv.cast (congrArg (fun n => cvqcPrivate3_Key (3*n)) hWidth)
    let D := Equiv.cast (congrArg (fun n => cvqcPrivate3_Word (3*n)) hWidth)
    let sel := fun v => D (select j v)
    have hCastAdd (x y : cvqcPrivate3_Word (m j)) : D (x+y) = D x + D y := cvqcPrivate3_castWord_add hWidth x y
    have hCastFst (q : cvqcPrivate3_Key (m j)) : (E q).1 = D q.1 := cvqcPrivate3_castKey_fst hWidth q
    have hMem (y : cvqcPrivate3_Word (m j)) : y ∈ accept j ↔
        supportedCSSReport (V (fourOriginalRosterJob hj)) (trapBlock (D y)) := by
      simp only [accept,fourOriginalRosterAccept,dif_pos hj,hReady,if_true,Finset.mem_filter,Finset.mem_univ,true_and]
      rfl
    have hCard : Fintype.card (cvqcPrivate3_Key (m j)) = Fintype.card (cvqcPrivate3_Key (3*width (fourOriginalRosterJob hj))) := Fintype.card_congr E
    have hSeed (pad : cvqcPrivate3_Key (m j)) : seed j (t+1) (pad,tail) ψ =
        ψ.padded ((fourOriginalRosterKeyAtCut width pattern hj).symm (live,E pad)) aux := by
      change ψ.padded (fourOriginalRosterKeySuffix pattern finish j (t+1) (pad,tail)) aux = _
      rw [fourOriginalRosterKeySuffix,dif_pos hj]
      rfl
    simp only [hSeed, hMem, hCastAdd, ← hCastFst, hCard]
    let input (p : cvqcPrivate3_Key (3*width (fourOriginalRosterJob hj))) :=
      if supportedCSSReport (V (fourOriginalRosterJob hj)) (trapBlock (sel (raw j)+p.1)) then
        amplitudeDensity (answerOperator (step j) (msg j) (raw j) *ᵥ
          (K *ᵥ ψ.padded ((fourOriginalRosterKeyAtCut width pattern hj).symm (live,p)) aux)) else 0
    change ((_ : ℂ) • ∑ pad : cvqcPrivate3_Key (m j), input (E pad)) = _
    rw [E.sum_comp input]
    let out (q : cvqcPrivate3_Key (3*width (fourOriginalRosterJob hj))) (y : cvqcPrivate3_Word (3*width (fourOriginalRosterJob hj))) :=
      if supportedCSSReport (V (fourOriginalRosterJob hj)) (trapBlock y) then
        amplitudeDensity (fourOriginalRosterRawResidual ψ hj (step j) (msg j) (raw j) sel K q *ᵥ
          (ψ.advance hj q y).padded live aux) else 0
    have hRaw : (_ : ℂ) • (∑ p, input p) = ∑ q, ∑ y, out q y :=
      nativeFourOriginalRosterRawCut_eq ψ hj (hs _) aux (step j) (msg j) (raw j) sel K live
    refine hRaw.trans ?_
    rw [← E.sum_comp (fun q => ∑ y, out q y)]
    apply Finset.sum_congr rfl
    intro q _
    rw [← D.sum_comp (out (E q))]
    unfold out
    rw [← Finset.sum_filter]
    have hSet : Finset.univ.filter (fun y : cvqcPrivate3_Word (m j) => supportedCSSReport (V (fourOriginalRosterJob hj)) (trapBlock (D y))) = accept j := by
      ext y
      exact (Finset.mem_filter.trans (and_iff_right (Finset.mem_univ y))).trans (hMem y).symm
    rw [hSet]
    apply Finset.sum_congr rfl
    intro y _
    simp only [fourOriginalRosterResidualAt, FourOriginalRosterClear.advanceAt, dif_pos hj, seed, E, D, sel]
    rfl
  · have hEmpty : accept j = ∅ := by simp [accept, fourOriginalRosterAccept, hj, hReady]
    simp only [hEmpty,Finset.notMem_empty,if_false,Finset.sum_const_zero,smul_zero,Finset.sum_empty]

end QSampVerif.Distillation

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeFourOriginalRosterAdaptiveReference


set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 9700
set_option cleanup.letToHave false

namespace QSampVerif.Distillation

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript
open scoped Classical Matrix

private abbrev cvqcPrivate4_Word (n : ℕ) := Fin n → ZMod 2
private abbrev cvqcPrivate4_Key (n : ℕ) := cvqcPrivate4_Word n × cvqcPrivate4_Word n
private abbrev cvqcPrivate4_Order (d : ℕ) := fourTreeNodeOrder d
private abbrev cvqcPrivate4_W {jobs : ℕ} (d : ℕ) (width : Fin jobs → ℕ) (k : ℕ) := 3*fourOriginalRosterWidth d width k

variable {jobs d ambient : ℕ} {width : Fin jobs → ℕ} {pattern : ∀ j, Fin (width j) → Bool}
  {V : ∀ j, AddSubgroup (cvqcPrivate4_Word (width j))} {s : Fin jobs → ℂ}

/-- Carry the original adaptive replies and their private Pauli labels
through the mixed-width Four roster. Any fixed clear refinement gives
the same ciphertext continuation at this support. -/
noncomputable def nativeFourOriginalRosterAdaptiveHistory {S : Type*} [Fintype S] [DecidableEq S]
    (step : ℕ → RoundStep ambient) (next : Transcript → Str) (initial : Transcript)
    (select : ∀ k, Transcript → Qubits (step k).outW.length → cvqcPrivate4_Word (cvqcPrivate4_W d width k))
    (G : Matrix (Qubits ambient) (FourOriginalRosterWords d width 0 × S) ℂ)
    (F : FourOriginalRosterClear d width pattern V s 0) :
    (k : ℕ) → k ≤ jobs*(cvqcPrivate4_Order d).length → NativePacketPauliHistory (cvqcPrivate4_W d width) step k →
      Matrix (Qubits ambient) (FourOriginalRosterWords d width k × S) ℂ × FourOriginalRosterClear d width pattern V s k
  | 0,_,_ => (G,F)
  | k+1,hk,(prev,raw,q) =>
    let cut := Nat.lt_of_succ_le hk
    let hWidth : fourOriginalRosterWidth d width k = width (fourOriginalRosterJob cut) := by
      simp only [fourOriginalRosterWidth, dif_pos cut]
    let tr := nativePacketPauliTranscript (cvqcPrivate4_W d width) step next initial k prev
    let ψ := nativeFourOriginalRosterAdaptiveHistory step next initial select G F k (Nat.le_of_succ_le hk) prev
    let localSelect v := cast (congrArg (fun n => cvqcPrivate4_Word (3*n)) hWidth) (select k tr v)
    let localQ := cast (congrArg (fun n => cvqcPrivate4_Key (3*n)) hWidth) q
    (fourOriginalRosterRawResidual ψ.2 cut (step k) (next tr) raw localSelect ψ.1 localQ, ψ.2.advanceAt q 0)

/-- The actual adaptive raw reply and Pauli sum preserves the joint
reference on every prefix of the complete original Four roster. -/
theorem nativeFourOriginalRosterAdaptiveHistory_reference {S : Type*} [Fintype S] [DecidableEq S]
    (step : ℕ → RoundStep ambient) (next : Transcript → Str) (initial : Transcript)
    (select : ∀ k, Transcript → Qubits (step k).outW.length → cvqcPrivate4_Word (cvqcPrivate4_W d width k))
    (G : Matrix (Qubits ambient) (FourOriginalRosterWords d width 0 × S) ℂ)
    (F : FourOriginalRosterClear d width pattern V s 0) (Ω : Matrix S S ℂ) (k : ℕ) (hk : k ≤ jobs*(cvqcPrivate4_Order d).length) :
    (∑ path : NativePacketPauliHistory (cvqcPrivate4_W d width) step k, refMass (liveReference (FourOriginalRosterWords d width k) Ω)
      (nativeFourOriginalRosterAdaptiveHistory step next initial select G F k hk path).1) =
    refMass (liveReference (FourOriginalRosterWords d width 0) Ω) G := by
  induction k with
  | zero =>
    change (∑ _ : Unit, refMass (liveReference (FourOriginalRosterWords d width 0) Ω) G) = _
    simp
  | succ k ih =>
    let cut := Nat.lt_of_succ_le hk
    let H := nativeFourOriginalRosterAdaptiveHistory step next initial select G F
    let hPrev := Nat.le_of_succ_le hk
    rw [← ih hPrev]
    change (∑ path : NativePacketPauliHistory (cvqcPrivate4_W d width) step k × (Qubits (step k).outW.length × cvqcPrivate4_Key (cvqcPrivate4_W d width k)),
      refMass (liveReference (FourOriginalRosterWords d width (k+1)) Ω) (H (k+1) hk path).1) = _
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro prev _
    rw [Fintype.sum_prod_type]
    let tr := nativePacketPauliTranscript (cvqcPrivate4_W d width) step next initial k prev
    let ψ := H k hPrev prev
    let hWidth : fourOriginalRosterWidth d width k = width (fourOriginalRosterJob cut) := by
      simp only [fourOriginalRosterWidth, dif_pos cut]
    let E := Equiv.cast (congrArg (fun n => cvqcPrivate4_Key (3*n)) hWidth)
    let localSelect v := cast (congrArg (fun n => cvqcPrivate4_Word (3*n)) hWidth) (select k tr v)
    let mass raw q := refMass (liveReference (FourOriginalRosterWords d width (k+1)) Ω)
      (fourOriginalRosterRawResidual ψ.2 cut (step k) (next tr) raw localSelect ψ.1 q)
    change (∑ raw : Qubits (step k).outW.length, ∑ q : cvqcPrivate4_Key (cvqcPrivate4_W d width k), mass raw (E q)) = _
    calc
      _ = ∑ raw : Qubits (step k).outW.length, ∑ q : cvqcPrivate4_Key (3*width (fourOriginalRosterJob cut)), mass raw q :=
        Finset.sum_congr rfl fun raw _ => E.sum_comp (mass raw)
      _ = _ := fourOriginalRosterRawResidual_reference ψ.2 cut Ω (step k) (next tr) localSelect ψ.1

end QSampVerif.Distillation

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeFourOriginalRosterCleanDensity


set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 11200
set_option cleanup.letToHave false

namespace QSampVerif.Distillation

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript CCZInjection
open scoped Classical Matrix

private abbrev cvqcPrivate5_Word (n : ℕ) := Fin n → ZMod 2
private abbrev cvqcPrivate5_Key (n : ℕ) := cvqcPrivate5_Word n × cvqcPrivate5_Word n
private abbrev cvqcPrivate5_Order (d : ℕ) := fourTreeNodeOrder d
private abbrev cvqcPrivate5_W {jobs : ℕ} (d : ℕ) (width : Fin jobs → ℕ) (k : ℕ) := 3*fourOriginalRosterWidth d width k

variable {jobs d ambient : ℕ} {width : Fin jobs → ℕ} {pattern : ∀ j, Fin (width j) → Bool}
  {V : ∀ j, AddSubgroup (cvqcPrivate5_Word (width j))} {s : Fin jobs → ℂ}

/-- Run the same complete raw Four roster with independently chosen
Pauli labels and with its actual clear refinements. -/
noncomputable def fourOriginalRosterFramedHistory {S : Type*} [Fintype S] [DecidableEq S]
    (step : ℕ → RoundStep ambient) (msg : ℕ → Str) (raw : ∀ k, Qubits (step k).outW.length)
    (select : ∀ k, Qubits (step k).outW.length → cvqcPrivate5_Word (cvqcPrivate5_W d width k))
    (G : Matrix (Qubits ambient) (FourOriginalRosterWords d width 0 × S) ℂ)
    (F : FourOriginalRosterClear d width pattern V s 0) (q : ∀ k, cvqcPrivate5_Key (cvqcPrivate5_W d width k))
    (k : ℕ) (y : ∀ i : Fin k, cvqcPrivate5_Word (cvqcPrivate5_W d width i.val)) :
    Matrix (Qubits ambient) (FourOriginalRosterWords d width k × S) ℂ × FourOriginalRosterClear d width pattern V s k :=
  let next (j : ℕ) (X : Matrix (Qubits ambient) (FourOriginalRosterWords d width j × S) ℂ ×
      FourOriginalRosterClear d width pattern V s j) (record : cvqcPrivate5_Key (cvqcPrivate5_W d width j) × cvqcPrivate5_Word (cvqcPrivate5_W d width j)) :=
    (fourOriginalRosterResidualAt step msg raw select j X.1 X.2 record.1, X.2.advanceAt record.1 record.2)
  fourVariableChronologicalPath next (G,F) k (fun i => (q i.val,y i))

theorem fourOriginalRosterFramedHistory_clear {S : Type*} [Fintype S] [DecidableEq S]
    (step : ℕ → RoundStep ambient) (msg : ℕ → Str) (raw : ∀ k, Qubits (step k).outW.length)
    (select : ∀ k, Qubits (step k).outW.length → cvqcPrivate5_Word (cvqcPrivate5_W d width k))
    (G : Matrix (Qubits ambient) (FourOriginalRosterWords d width 0 × S) ℂ)
    (F : FourOriginalRosterClear d width pattern V s 0) (q : ∀ k, cvqcPrivate5_Key (cvqcPrivate5_W d width k))
    (k : ℕ) (y : ∀ i : Fin k, cvqcPrivate5_Word (cvqcPrivate5_W d width i.val)) :
    (fourOriginalRosterFramedHistory step msg raw select G F q k y).2 = F.history q k y := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change ((fourOriginalRosterFramedHistory step msg raw select G F q k (fun i => y i.castSucc)).2).advanceAt
      (q k) (y (Fin.last k)) = (F.history q k (fun i => y i.castSucc)).advanceAt (q k) (y (Fin.last k))
    rw [ih]

/-- At fixed physical replies and Pauli labels, the full ciphertext
history does not depend on the discarded clear refinements. -/
theorem fourOriginalRosterFramedHistory_outer {S : Type*} [Fintype S] [DecidableEq S]
    {V' : ∀ j, AddSubgroup (cvqcPrivate5_Word (width j))} {s' : Fin jobs → ℂ}
    (step : ℕ → RoundStep ambient) (msg : ℕ → Str) (raw : ∀ k, Qubits (step k).outW.length)
    (select : ∀ k, Qubits (step k).outW.length → cvqcPrivate5_Word (cvqcPrivate5_W d width k))
    (G : Matrix (Qubits ambient) (FourOriginalRosterWords d width 0 × S) ℂ)
    (F : FourOriginalRosterClear d width pattern V s 0) (F' : FourOriginalRosterClear d width pattern V' s' 0)
    (hBad : ∀ i, (F i).bad = (F' i).bad) (q : ∀ k, cvqcPrivate5_Key (cvqcPrivate5_W d width k))
    (k : ℕ) (y y' : ∀ i : Fin k, cvqcPrivate5_Word (cvqcPrivate5_W d width i.val)) :
    (fourOriginalRosterFramedHistory step msg raw select G F q k y).1 =
      (fourOriginalRosterFramedHistory step msg raw select G F' q k y').1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    let Y := fourOriginalRosterFramedHistory step msg raw select G F q k (fun i => y i.castSucc)
    let Z := fourOriginalRosterFramedHistory step msg raw select G F' q k (fun i => y' i.castSucc)
    change fourOriginalRosterResidualAt step msg raw select k Y.1 Y.2 (q k) =
      fourOriginalRosterResidualAt step msg raw select k Z.1 Z.2 (q k)
    have hG : Y.1 = Z.1 := ih _ _
    rw [hG]
    apply fourOriginalRosterResidualAt_eq_of_bad
    intro i
    rw [show Y.2 = F.history q k (fun i => y i.castSucc) from fourOriginalRosterFramedHistory_clear _ _ _ _ _ _ _ _ _,
      show Z.2 = F'.history q k (fun i => y' i.castSucc) from fourOriginalRosterFramedHistory_clear _ _ _ _ _ _ _ _ _]
    exact F.history_bad_eq F' q q k _ _ hBad i

private def cvqcPrivate5_rosterFiniteKey {N : ℕ} (q : ∀ i : Fin N, cvqcPrivate5_Key (cvqcPrivate5_W d width i.val)) (k : ℕ) : cvqcPrivate5_Key (cvqcPrivate5_W d width k) :=
  if hk : k < N then q ⟨k,hk⟩ else 0

/-- The clear branch coefficient of a fixed public Four path. It
depends on the raw-width readiness and decoded CSS checks and retains
no dependence on the outer ciphertext or its spectator state. -/
noncomputable def fourOriginalRosterAcceptedClearWeight (ready : ℕ → Bool)
    (F : FourOriginalRosterClear d width pattern V s 0)
    (q : ∀ i : Fin (jobs*(cvqcPrivate5_Order d).length), cvqcPrivate5_Key (cvqcPrivate5_W d width i.val)) : ℝ :=
  let N := jobs*(cvqcPrivate5_Order d).length
  let accept := fourOriginalRosterAccept (d := d) V ready
  ∑ y : (∀ i : Fin N, cvqcPrivate5_Word (cvqcPrivate5_W d width i.val)),
    if ∀ i : Fin N, y i ∈ accept i.val then (F.history (cvqcPrivate5_rosterFiniteKey q) N y).weight else 0

/-- Every below-threshold accepted raw Four roster ends with the exact
original ideal padded roots. On each fixed Pauli continuation the sum
of the clear weights is bounded by the entire entering clear weight. -/
theorem nativeFourOriginalRosterFixedRawPath_cleanDensity_allRoots {S : Type*} [Fintype S] [DecidableEq S]
    (aux : S → ℂ) (hs : ∀ j, s j ≠ 0)
    (step : ℕ → RoundStep ambient) (msg : ℕ → Str) (raw : ∀ k, Qubits (step k).outW.length)
    (select : ∀ k, Qubits (step k).outW.length → cvqcPrivate5_Word (cvqcPrivate5_W d width k)) (ready : ℕ → Bool)
    (G : Matrix (Qubits ambient) (FourOriginalRosterWords d width 0 × S) ℂ)
    (F : FourOriginalRosterClear d width pattern V s 0) (fault : Fin jobs → Fin (4^d) → Bool)
    (hF : ∀ j, (F j).SupportBound (fault j)) (hLow : ∀ j, (Finset.univ.filter fun i => fault j i = true).card < 2^d)
    (hUnit : ∀ j, vectorWeight (mixedSingleWalsh (publicFrameSplit (pattern j)) (cssAmplitudes (V j) (s j))) = 1) :
    let N := jobs*(cvqcPrivate5_Order d).length
    let m := cvqcPrivate5_W d width
    let accept := fourOriginalRosterAccept (d := d) V ready
    let Q := ∀ i : Fin N, cvqcPrivate5_Key (m i.val)
    let outer (q : Q) := (fourOriginalRosterFramedHistory step msg raw select G F (cvqcPrivate5_rosterFiniteKey q) N (fun _ => 0)).1
    let κ (q : Q) := fourOriginalRosterAcceptedClearWeight ready F q
    (∀ q, 0 ≤ κ q ∧ κ q ≤ F.weight) ∧ ∀ root : ∀ j, cvqcPrivate5_Key (width j),
      let finish (k : ℕ) : FourOriginalRosterKeys d width k := fun j _ => root j
      let clearRoot := (fourOriginalRosterIdealRoots d width pattern V s).padded (finish N) aux
      (Fintype.card (FutureUseMasks m 0 N) : ℂ)⁻¹ •
        (∑ tape : FutureUseMasks m 0 N, nativePacketPhysicalSuffix m step msg raw select accept 0 N tape
          (amplitudeDensity (G *ᵥ F.padded (fourOriginalRosterKeySuffix pattern finish 0 N tape) aux))) =
      ∑ q : Q, (κ q : ℂ) • amplitudeDensity (outer q *ᵥ clearRoot) := by
  intro N m accept Q outer κ
  let Y := ∀ i : Fin N, cvqcPrivate5_Word (m i.val)
  let history (q : Q) (y : Y) := F.history (cvqcPrivate5_rosterFiniteKey q) N y
  have hC (q : Q) (y : Y) := (history q y).padded_terminal_eq fault
    (F.history_support (cvqcPrivate5_rosterFiniteKey q) N le_rfl y fault hF) hLow hUnit
  choose c hWeight hRoot using hC
  let good (y : Y) := ∀ j : Fin N, y j ∈ accept j.val
  let weight (q : Q) (y : Y) : ℝ := if good y then (history q y).weight else 0
  have h0 (q : Q) (y : Y) : 0 ≤ weight q y := by
    unfold weight
    split
    · exact (history q y).weight_nonneg
    · exact le_rfl
  have hLe (q : Q) (y : Y) : weight q y ≤ (history q y).weight := by
    unfold weight
    split
    · exact le_rfl
    · exact (history q y).weight_nonneg
  have hTotal (q : Q) : κ q ≤ F.weight :=
    (Finset.sum_le_sum (fun y _ => hLe q y)).trans (F.history_weight_sum_le (cvqcPrivate5_rosterFiniteKey q) hs N le_rfl)
  refine ⟨fun q => ⟨Finset.sum_nonneg (fun y _ => h0 q y),hTotal q⟩,?_⟩
  intro root finish clearRoot
  rw [nativeFourOriginalRosterFixedRawPath_eq aux hs step msg raw select ready finish 0 N (by simp [N]) G F,
    nativeFourFramedSuffix_complete_variableHistories]
  apply Finset.sum_congr rfl
  intro q _
  rw [show (κ q : ℂ) = ∑ y : Y, (weight q y : ℂ) from Complex.ofReal_sum _ _, Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro y _
  let X := fourOriginalRosterFramedHistory step msg raw select G F (cvqcPrivate5_rosterFiniteKey q) N y
  have hQ : (fun i : Fin N => cvqcPrivate5_rosterFiniteKey q i.val) = q := by
    funext i
    simp only [cvqcPrivate5_rosterFiniteKey, dif_pos i.isLt, Fin.eta]
  have hPath : (fun i : Fin N => (cvqcPrivate5_rosterFiniteKey q i.val,y i)) = fun i => (q i,y i) :=
    congrArg (fun z i => (z i,y i)) hQ
  have hX : X.2 = history q y := fourOriginalRosterFramedHistory_clear step msg raw select G F _ N y
  have hG : X.1 = outer q := fourOriginalRosterFramedHistory_outer step msg raw select G F F (fun _ => rfl) _ N y _
  change (if good y then _ else 0) = _
  by_cases hy : good y
  · simp only [weight,if_pos hy,hWeight]
    rw [← hPath]
    change amplitudeDensity (X.1 *ᵥ X.2.padded (finish N) aux) = _
    have he := hRoot q y root aux
    change (history q y).padded (finish N) aux = c q y • clearRoot at he
    rw [hG,hX,he, Matrix.mulVec_smul, fourDensity_smul]
  · simp only [weight,if_neg hy,Complex.ofReal_zero,zero_smul]

/-- On fixed kept roots, the guarded density is the weighted sum of
the original clean survivor dyads. -/
theorem nativeFourOriginalRosterFixedRawPath_cleanDensity {S : Type*} [Fintype S] [DecidableEq S]
    (aux : S → ℂ) (hs : ∀ j, s j ≠ 0)
    (step : ℕ → RoundStep ambient) (msg : ℕ → Str) (raw : ∀ k, Qubits (step k).outW.length)
    (select : ∀ k, Qubits (step k).outW.length → cvqcPrivate5_Word (cvqcPrivate5_W d width k)) (ready : ℕ → Bool)
    (root : ∀ j, cvqcPrivate5_Key (width j)) (G : Matrix (Qubits ambient) (FourOriginalRosterWords d width 0 × S) ℂ)
    (F : FourOriginalRosterClear d width pattern V s 0) (fault : Fin jobs → Fin (4^d) → Bool)
    (hF : ∀ j, (F j).SupportBound (fault j)) (hLow : ∀ j, (Finset.univ.filter fun i => fault j i = true).card < 2^d)
    (hUnit : ∀ j, vectorWeight (mixedSingleWalsh (publicFrameSplit (pattern j)) (cssAmplitudes (V j) (s j))) = 1) :
    let N := jobs*(cvqcPrivate5_Order d).length
    let m := cvqcPrivate5_W d width
    let accept := fourOriginalRosterAccept (d := d) V ready
    let finish (k : ℕ) : FourOriginalRosterKeys d width k := fun j _ => root j
    let clearRoot := (fourOriginalRosterIdealRoots d width pattern V s).padded (finish N) aux
    let Q := ∀ i : Fin N, cvqcPrivate5_Key (m i.val)
    let outer (q : Q) := (fourOriginalRosterFramedHistory step msg raw select G F (cvqcPrivate5_rosterFiniteKey q) N (fun _ => 0)).1
    ∃ κ : Q → ℝ, (∀ q, 0 ≤ κ q ∧ κ q ≤ F.weight) ∧
      (Fintype.card (FutureUseMasks m 0 N) : ℂ)⁻¹ •
        (∑ tape : FutureUseMasks m 0 N, nativePacketPhysicalSuffix m step msg raw select accept 0 N tape
          (amplitudeDensity (G *ᵥ F.padded (fourOriginalRosterKeySuffix pattern finish 0 N tape) aux))) =
      ∑ q : Q, (κ q : ℂ) • amplitudeDensity (outer q *ᵥ clearRoot) := by
  obtain ⟨hBound,hDensity⟩ := nativeFourOriginalRosterFixedRawPath_cleanDensity_allRoots aux hs step msg raw select
    ready G F fault hF hLow hUnit
  exact ⟨fourOriginalRosterAcceptedClearWeight ready F,hBound,hDensity root⟩

end QSampVerif.Distillation

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeFourOriginalRosterAdaptiveRows


set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 9600
set_option cleanup.letToHave false

namespace QSampVerif.Distillation

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript
open scoped Classical Matrix

private abbrev cvqcPrivate6_Word (n : ℕ) := Fin n → ZMod 2
private abbrev cvqcPrivate6_Key (n : ℕ) := cvqcPrivate6_Word n × cvqcPrivate6_Word n
private abbrev cvqcPrivate6_Order (d : ℕ) := fourTreeNodeOrder d
private abbrev cvqcPrivate6_W {jobs : ℕ} (d : ℕ) (width : Fin jobs → ℕ) (k : ℕ) := 3*fourOriginalRosterWidth d width k

variable {jobs d ambient : ℕ} {width : Fin jobs → ℕ} {pattern : ∀ j, Fin (width j) → Bool}
  {V : ∀ j, AddSubgroup (cvqcPrivate6_Word (width j))} {s : Fin jobs → ℂ}

/-- On a fixed full physical reply tape, the outer operator of the
original Four expansion is exactly the adaptive history operator. -/
theorem nativeFourOriginalRosterAdaptiveHistory_fromRows {S : Type*} [Fintype S] [DecidableEq S]
    (step : ℕ → RoundStep ambient) (next : Transcript → Str) (initial : Transcript)
    (select : ∀ k, Transcript → Qubits (step k).outW.length → cvqcPrivate6_Word (cvqcPrivate6_W d width k))
    (G : Matrix (Qubits ambient) (FourOriginalRosterWords d width 0 × S) ℂ)
    (F : FourOriginalRosterClear d width pattern V s 0)
    (raw : ∀ j, Qubits (step j).outW.length) (q : ∀ j, cvqcPrivate6_Key (cvqcPrivate6_W d width j)) (k : ℕ) (hk : k ≤ jobs*(cvqcPrivate6_Order d).length) :
    let tr := nativePacketTranscriptFromRows step next initial raw
    nativeFourOriginalRosterAdaptiveHistory step next initial select G F k hk
      (nativePacketPauliHistoryFromRows (cvqcPrivate6_W d width) step raw q k) =
      fourOriginalRosterFramedHistory step (fun j => next (tr j)) raw (fun j => select j (tr j)) G F q k (fun _ => 0) := by
  intro tr
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [nativePacketPauliHistoryFromRows,nativeFourOriginalRosterAdaptiveHistory,
      nativePacketPauliTranscript_fromRows,ih (Nat.le_of_succ_le hk)]
    simp only [fourOriginalRosterFramedHistory,fourVariableChronologicalPath,fourOriginalRosterResidualAt,
      dif_pos (Nat.lt_of_succ_le hk)]
    rfl

/-- The exact finite native replies, with empty binary values beyond
the observed original clock. -/
def fourOriginalRosterRawRow {step : ℕ → RoundStep ambient} {k : ℕ}
    (raw : ∀ i : Fin k, Qubits (step i.val).outW.length) (j : ℕ) : Qubits (step j).outW.length :=
  if hj : j < k then raw ⟨j,hj⟩ else fun _ => false

/-- The exact finite native Pauli labels, neutral beyond the observed
original clock. -/
def fourOriginalRosterPauliRow {k : ℕ} (q : ∀ i : Fin k, cvqcPrivate6_Key (cvqcPrivate6_W d width i.val)) (j : ℕ) : cvqcPrivate6_Key (cvqcPrivate6_W d width j) :=
  if hj : j < k then q ⟨j,hj⟩ else 0

/-- Summing exactly the fixed raw and Pauli tables of the original
Four roster spends the same reference as the adaptive history sum. -/
theorem nativeFourOriginalRosterFramedRows_reference {S : Type*} [Fintype S] [DecidableEq S]
    (step : ℕ → RoundStep ambient) (next : Transcript → Str) (initial : Transcript)
    (select : ∀ k, Transcript → Qubits (step k).outW.length → cvqcPrivate6_Word (cvqcPrivate6_W d width k))
    (G : Matrix (Qubits ambient) (FourOriginalRosterWords d width 0 × S) ℂ)
    (F : FourOriginalRosterClear d width pattern V s 0) (Ω : Matrix S S ℂ) (k : ℕ) (hk : k ≤ jobs*(cvqcPrivate6_Order d).length) :
    let Rows := ∀ i : Fin k, Qubits (step i.val).outW.length
    let Pauli := ∀ i : Fin k, cvqcPrivate6_Key (cvqcPrivate6_W d width i.val)
    (∑ raw : Rows, ∑ q : Pauli,
      let tr := nativePacketTranscriptFromRows step next initial (fourOriginalRosterRawRow raw)
      refMass (liveReference (FourOriginalRosterWords d width k) Ω)
        (fourOriginalRosterFramedHistory step (fun j => next (tr j)) (fourOriginalRosterRawRow raw)
          (fun j => select j (tr j)) G F (fourOriginalRosterPauliRow q) k (fun _ => 0)).1) =
    refMass (liveReference (FourOriginalRosterWords d width 0) Ω) G := by
  intro Rows Pauli
  let e : Rows × Pauli ≃ ∀ i : Fin k, Qubits (step i.val).outW.length × cvqcPrivate6_Key (cvqcPrivate6_W d width i.val) :=
    { toFun := fun p i => (p.1 i,p.2 i)
      invFun := fun t => (fun i => (t i).1,fun i => (t i).2)
      left_inv := fun _ => rfl
      right_inv := fun t => funext (fun i => Prod.eta (t i)) }
  let E := e.trans (nativePacketPauliHistoryTapeEquiv (cvqcPrivate6_W d width) step k).symm
  let mass p := refMass (liveReference (FourOriginalRosterWords d width k) Ω)
    (nativeFourOriginalRosterAdaptiveHistory step next initial select G F k hk p).1
  have hRow (raw : Rows) (q : Pauli) : E (raw,q) = nativePacketPauliHistoryFromRows (cvqcPrivate6_W d width) step
      (fourOriginalRosterRawRow raw) (fourOriginalRosterPauliRow q) k := by
    apply (nativePacketPauliHistoryTapeEquiv (cvqcPrivate6_W d width) step k).injective
    funext i
    simp only [E, Equiv.trans_apply, Equiv.apply_symm_apply, nativePacketPauliHistoryTapeEquiv_fromRows,
      e, Equiv.coe_fn_mk, fourOriginalRosterRawRow, fourOriginalRosterPauliRow, dif_pos i.isLt, Fin.eta]
  calc
    _ = ∑ raw : Rows, ∑ q : Pauli, mass (E (raw,q)) := by
      refine Finset.sum_congr rfl fun raw _ => Finset.sum_congr rfl fun q _ => ?_
      rw [hRow]
      exact congrArg (refMass (liveReference (FourOriginalRosterWords d width k) Ω) ·)
        (congrArg Prod.fst (nativeFourOriginalRosterAdaptiveHistory_fromRows step next initial select G F
          (fourOriginalRosterRawRow raw) (fourOriginalRosterPauliRow q) k hk)).symm
    _ = ∑ a : Rows × Pauli, mass (E a) := (Fintype.sum_prod_type (fun a : Rows × Pauli => mass (E a))).symm
    _ = ∑ p : NativePacketPauliHistory (cvqcPrivate6_W d width) step k, mass p := E.sum_comp mass
    _ = _ := nativeFourOriginalRosterAdaptiveHistory_reference step next initial select G F Ω k hk

end QSampVerif.Distillation

end


