-- Prove2me | Definitions.hex_f8.hex_da.Def_CVQC_GraphState_9bcf070723
-- name    : CVQC_GraphState_9bcf070723
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T19:04:16.507613+00:00
-- url     : https://prove2.me/theorems/f8daec3f-a0eb-5c16-a6be-8fc82f036fa0
-- title:
--   MBQC Original Roster Chart
-- statement:
--   - **MBQC Original Roster Chart.** All original live graph vertices, retained columns and encrypted auxiliary registers occupy the same joint chart at each native cut.
--
--   The corresponding formal source files are [Lem_QSampVerif_NativeMBQCOriginalRosterChart](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeMBQCOriginalRosterChart.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeMBQCOriginalRosterChart.lean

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

import Definitions.hex_c3.hex_33.Def_CVQC_GraphState_270b30585d
import Definitions.hex_ae.hex_40.Def_CVQC_GraphState_638aee9bad



set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 9300

namespace QSampVerif

@[instance_reducible] private noncomputable def rosterCopyDecidableEq (rows cols k : ℕ) :
    DecidableEq (MBQCOriginalLiveVertex rows cols ((brickworkEdges rows cols).take k) → Bool) :=
  fun a b => Classical.propDecidable (a = b)

attribute [local instance 2000] rosterCopyDecidableEq

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript
open scoped Matrix Classical MatrixOrder ComplexOrder

private abbrev CopyWords (p : MBQCCopyPlan) (k : ℕ) :=
  MBQCOriginalLiveVertex p.shape.rows p.shape.columns ((brickworkEdges p.shape.rows p.shape.columns).take k) → Bool

/-- All original live graph vertices, retained columns and encrypted
auxiliary registers occupy the same joint chart at each native cut. -/
abbrev MBQCOriginalRosterBasis (plans : List MBQCCopyPlan) (S : Type*) (k : ℕ) :=
  (∀ j : Fin plans.length, CopyWords plans[j] (mbqcOriginalCopyProgress plans k j)) × S

noncomputable instance (plans : List MBQCCopyPlan) (S : Type*) [Fintype S] (k : ℕ) :
    Fintype (MBQCOriginalRosterBasis plans S k) := Fintype.ofFinite _

/-- The reference carried while the addressed original copy takes a step,
including the complete earlier and later copy charts. -/
abbrev MBQCOriginalRosterRest (plans : List MBQCCopyPlan) (S : Type*) (k : ℕ) (i : Fin plans.length) :=
  (∀ j : {a : Fin plans.length // a ≠ i}, CopyWords plans[j.val] (mbqcOriginalCopyProgress plans k j.val)) × S

/-- Focus an original copy in the complete live roster basis. -/
noncomputable def mbqcOriginalRosterFocus (plans : List MBQCCopyPlan) (S : Type*) (k : ℕ) (i : Fin plans.length) :
    MBQCOriginalRosterBasis plans S k ≃ CopyWords plans[i] (mbqcOriginalCopyProgress plans k i) ×
      MBQCOriginalRosterRest plans S k i :=
  ((Equiv.piSplitAt i _).prodCongr (Equiv.refl S)).trans (Equiv.prodAssoc _ _ _)

/-- Before the actual original graph edge, focus its addressed copy with
all other copy coordinates in a common unchanged reference. -/
noncomputable def mbqcOriginalRosterEdgeBefore (plans : List MBQCCopyPlan) (S : Type*) {k : ℕ}
    (hk : k < mbqcPlanEdgeRounds plans) :
    let i := mbqcOriginalEdgeCopy plans hk
    let offset := (mbqcCopyAtRound (mbqcOriginalEdgeSizes plans) k).2
    MBQCOriginalRosterBasis plans S k ≃
      MBQCOriginalCopyBasis plans[i].shape.rows plans[i].shape.columns (MBQCOriginalRosterRest plans S k i) offset := by
  intro i offset
  have hi : mbqcOriginalCopyProgress plans k i = offset := (mbqcOriginalCopyProgress_current plans hk).1
  exact (mbqcOriginalRosterFocus plans S k i).trans
    ((Equiv.cast (congrArg (CopyWords plans[i]) hi)).prodCongr (Equiv.refl _))

/-- The next original chart changes only the addressed copy's live word.
All other original physical ciphertext stays in the preceding reference. -/
noncomputable def mbqcOriginalRosterEdgeAfter (plans : List MBQCCopyPlan) (S : Type*) {k : ℕ}
    (hk : k < mbqcPlanEdgeRounds plans) :
    let i := mbqcOriginalEdgeCopy plans hk
    let offset := (mbqcCopyAtRound (mbqcOriginalEdgeSizes plans) k).2
    MBQCOriginalRosterBasis plans S (k+1) ≃
      MBQCOriginalCopyBasis plans[i].shape.rows plans[i].shape.columns (MBQCOriginalRosterRest plans S k i) (offset+1) := by
  intro i offset
  have hi : mbqcOriginalCopyProgress plans (k+1) i = offset+1 := (mbqcOriginalCopyProgress_current plans hk).2
  let er := Equiv.piCongrRight (fun j : {a : Fin plans.length // a ≠ i} =>
    Equiv.cast (congrArg (CopyWords plans[j.val]) (mbqcOriginalCopyProgress_away plans hk j.val j.property)))
  exact (mbqcOriginalRosterFocus plans S (k+1) i).trans
    ((Equiv.cast (congrArg (CopyWords plans[i]) hi)).prodCongr (er.prodCongr (Equiv.refl S)))

/-- Express a native step on the exact preceding and succeeding roster
charts, preserving its original raw or measured label. -/
def rosterLayoutPullback {A B C D : Type*} (e : A ≃ C) (f : B ≃ D) :
    NativeMBQCReferenceLayout C D → NativeMBQCReferenceLayout A B
  | .raw g => .raw ((f.trans g).trans e.symm)
  | .measured g => .measured ((((Equiv.refl _).prodCongr f).trans g).trans e.symm)

/-- The entire original edge sweep, with its actual variable-width
measured schedule and the complete dependent physical survivor chart. -/
noncomputable def mbqcOriginalRosterReferenceLayout (plans : List MBQCCopyPlan) (S : Type*) (k : ℕ) :
    NativeMBQCReferenceLayout (MBQCOriginalRosterBasis plans S k) (MBQCOriginalRosterBasis plans S (k+1)) :=
  if hk : k < mbqcPlanEdgeRounds plans then
    let i := mbqcOriginalEdgeCopy plans hk
    let offset := (mbqcCopyAtRound (mbqcOriginalEdgeSizes plans) k).2
    rosterLayoutPullback (mbqcOriginalRosterEdgeBefore plans S hk) (mbqcOriginalRosterEdgeAfter plans S hk)
      (mbqcOriginalCopyReferenceLayout plans[i].shape.rows plans[i].shape.columns
        (MBQCOriginalRosterRest plans S k i) offset)
  else
    have hk' : mbqcPlanEdgeRounds plans ≤ k := Nat.le_of_not_gt hk
    have hCut : (fun j => mbqcOriginalCopyProgress plans (k+1) j) = (fun j => mbqcOriginalCopyProgress plans k j) := by
      funext j
      rw [mbqcOriginalCopyProgress_terminal plans (hk'.trans (Nat.le_succ k)),
        mbqcOriginalCopyProgress_terminal plans hk']
    .raw (Equiv.cast (congrArg (fun pos => (∀ j : Fin plans.length, CopyWords plans[j] (pos j)) × S) hCut))

/-- The prescribed public inverse placed in the original joint graph
chart of the selected copy, leaving every spectator coordinate intact. -/
noncomputable def mbqcOriginalRosterPlacedUndo (plans : List MBQCCopyPlan) (S : Type*) [DecidableEq S]
    (angle : ℕ → ZMod 8) (k : ℕ) :
    Matrix (MBQCOriginalRosterBasis plans S k) (MBQCOriginalRosterBasis plans S k) ℂ :=
  if hk : k < mbqcPlanEdgeRounds plans then
    let i := mbqcOriginalEdgeCopy plans hk
    let offset := (mbqcCopyAtRound (mbqcOriginalEdgeSizes plans) k).2
    let e := mbqcOriginalRosterEdgeBefore plans S hk
    (mbqcOriginalCopyPlacedUndo plans[i].shape.rows plans[i].shape.columns (MBQCOriginalRosterRest plans S k i)
      (fun _ => angle k) (fun _ => 0) offset).submatrix e e
  else 1

/-- The exact placed public inverse sequence preserves the complete
original roster as one joint ciphertext register. -/
theorem mbqcOriginalRosterPlacedUndo_isometry (plans : List MBQCCopyPlan) (S : Type*) [Fintype S] [DecidableEq S]
    (angle : ℕ → ZMod 8) (k : ℕ) :
    (mbqcOriginalRosterPlacedUndo plans S angle k)ᴴ * mbqcOriginalRosterPlacedUndo plans S angle k = 1 := by
  unfold mbqcOriginalRosterPlacedUndo
  split
  · rename_i hk
    let R := MBQCOriginalRosterRest plans S k (mbqcOriginalEdgeCopy plans hk)
    let _ : Fintype R := Fintype.ofFinite _
    let e := mbqcOriginalRosterEdgeBefore plans S hk
    let i := mbqcOriginalEdgeCopy plans hk
    let offset := (mbqcCopyAtRound (mbqcOriginalEdgeSizes plans) k).2
    let A := mbqcOriginalCopyPlacedUndo plans[i].shape.rows plans[i].shape.columns R (fun _ => angle k) (fun _ => 0) offset
    change (A.submatrix e e)ᴴ * A.submatrix e e = 1
    rw [Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,
      mbqcOriginalCopyPlacedUndo_isometry,Matrix.submatrix_one_equiv]
  · simp

end QSampVerif


