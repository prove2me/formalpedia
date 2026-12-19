-- Prove2me | Definitions.hex_22.hex_69.Def_CVQC_OriginalGraphPolarizedLeafTransport
-- name    : CVQC_OriginalGraphPolarizedLeafTransport
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-19T10:55:34.387899+00:00
-- url     : https://prove2.me/theorems/226962a1-e249-5187-8163-fa04e7c11634
-- title:
--   Original Graph CCZ Polarized Locality
-- statement:
--   - **Original Graph CCZ Polarized Locality.** The actual clear columns on the selected leaves of a polarized graph row.
--
--   The corresponding formal source files are [Lem_QSampVerif_ProtocolOriginalGraphCCZPolarizedLocality](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolOriginalGraphCCZPolarizedLocality.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolOriginalGraphCCZPolarizedLocality.lean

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

import Definitions.hex_e3.hex_7d.Def_CVQC_OriginalGraphSelectedLeafMarginals


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolOriginalGraphCCZPolarizedLocality


set_option autoImplicit false
set_option maxHeartbeats 7500000
set_option maxRecDepth 15000

namespace QSampVerif.HNTest.NativeMeasurement.FourRosterReplay

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript Distillation CCZInjection
open scoped Classical Matrix

noncomputable section

private abbrev cvqcPrivate8_Plans (v d bits : ℕ) (π : Equiv.Perm (Fin (3*7^v)))
    (jobs : List PreparationTreeKind) (tapes : List Str) := preparationRosterPlans v d bits π jobs tapes
private abbrev cvqcPrivate8_Drop {A I : Type*} (e : A ↪ I) := {i : I // i ∉ Set.range e}

section

variable {v d bits base ambient sourceRounds gates reports : ℕ}
  {π : Equiv.Perm (Fin (3*7^v))} {jobs : List PreparationTreeKind} {tapes keys : List Str}
  {P : Prover} {S : Type*} [Fintype S] [DecidableEq S] {cap start : ℕ}

/-- The actual clear columns on the selected leaves of a polarized graph row. -/
def originalRosterGraphPolarizedColumns
    (R : FourRosterReplay v d bits base ambient sourceRounds gates reports π jobs tapes keys)
    {J : Type*} [DecidableEq J]
    (r : MBQCOriginalRankedGraphRecord P (cvqcPrivate8_Plans v d bits π jobs tapes) S cap start)
    (copies : J ≃ Fin (cvqcPrivate8_Plans v d bits π jobs tapes).length)
    (columns : ∀ i : Fin (cvqcPrivate8_Plans v d bits π jobs tapes).length, 0 < (cvqcPrivate8_Plans v d bits π jobs tapes)[i].shape.columns)
    (left right : MBQCOriginalRosterCoherentSide P.n (cvqcPrivate8_Plans v d bits π jobs tapes) S 0)
    (l b : ℕ → Bool) (support : Finset J) (phase : support → Fin 4)
    (reply : NativeFramedOutcomes r.width r.accepts 0 r.count)
    (z : cvqcPrivate8_Drop R.originalRosterTerminalByLeaf → Bool) :=
  let u := copywisePolarizedVector support (fun i => r.copyVector columns l left (copies i))
    (fun i => r.copyVector columns b right (copies i)) phase
  let W := copies.piCongr (Z := fun i => EuclideanSpace ℂ (r.RecordedCopyBasis i)) (fun _ => Equiv.refl _) u
  R.originalRosterGraphRecordColumns (fun i x => (W i).ofLp (r.decodedCopies reply i,x)) z

end

/-- At a fixed code, every original CCZ leaf has the same polarized
clear column on a common admitted graph word and common discarded record,
throughout the private auxiliary order choices. -/
theorem originalRosterGraphCCZPolarizedColumn_transport
    {v d bits base ambient sourceRounds sourceRounds' gates reports : ℕ}
    {π π' : Equiv.Perm (Fin (3*7^v))} {jobs : List PreparationTreeKind} {tapes keys tapes' keys' : List Str}
    (L : FourRosterReplay v d bits base ambient sourceRounds gates reports π jobs tapes keys)
    (R : FourRosterReplay v d bits base ambient sourceRounds' gates reports π' jobs tapes' keys')
    (hCode : π = π')
    (h : (cvqcPrivate8_Plans v d bits π jobs tapes).map MBQCCopyPlan.dimensions =
      (cvqcPrivate8_Plans v d bits π' jobs tapes').map MBQCCopyPlan.dimensions)
    (hSelect : ∀ j, (L.originalRosterJobLeaves j).selected = (R.originalRosterJobLeaves j).selected)
    (hRows : ∀ a, mbqcOriginalRosterGeometryRows h (L.originalRosterTerminalByLeaf a) = R.originalRosterTerminalByLeaf a)
    {P : Prover} {S J : Type*} [Fintype S] [DecidableEq S] [DecidableEq J] {cap start : ℕ}
    (leaf : PreparationRosterLeaf d jobs) (hKind : jobs[leaf.1] = .ccz) :
    let p := cvqcPrivate8_Plans v d bits π jobs tapes
    let q := cvqcPrivate8_Plans v d bits π' jobs tapes'
    ∀ (r : MBQCOriginalRankedGraphRecord P p S cap start) (copies : J ≃ Fin p.length)
      (cp : ∀ i : Fin p.length, 0 < p[i].shape.columns) (cq : ∀ i : Fin q.length, 0 < q[i].shape.columns)
      (left right : MBQCOriginalRosterCoherentSide P.n p S 0)
      (left' right' : MBQCOriginalRosterCoherentSide P.n q S 0),
    mbqcOriginalRosterGeometryCharacters h 0 left.charge = left'.charge →
    mbqcOriginalRosterGeometryCharacters h 0 right.charge = right'.charge →
    ∀ (l b : ℕ → Bool) (support : Finset J) (phase : support → Fin 4)
      (reply : NativeFramedOutcomes r.width r.accepts 0 r.count),
    let t := r.transport h
    let copies' := copies.trans (mbqcOriginalRosterGeometryCopies h)
    ∀ (reply' : NativeFramedOutcomes t.width t.accepts 0 t.count),
    (mbqcOriginalStrictRecordEquiv t.width t.accepts 0 t.count reply').val =
      cast (r.decodedWords_geometry h) (mbqcOriginalStrictRecordEquiv r.width r.accepts 0 r.count reply).val →
    ∀ z : cvqcPrivate8_Drop L.originalRosterTerminalByLeaf → Bool,
    let carry := mbqcOriginalTerminalDiscardedWordsEquiv (mbqcOriginalRosterGeometryRows h)
      L.originalRosterTerminalByLeaf R.originalRosterTerminalByLeaf hRows
    L.originalRosterGraphPolarizedColumns r copies cp left right l b support phase reply z leaf.1 leaf.2 =
      R.originalRosterGraphPolarizedColumns t copies' cq left' right' l b support phase reply' (carry z) leaf.1 leaf.2 := by
  intro p q r copies cp cq left right left' right' hl hr l b support phase reply t copies' reply' hWord z carry
  let u := copywisePolarizedVector support (fun i => r.copyVector cp l left (copies i))
    (fun i => r.copyVector cp b right (copies i)) phase
  let u' := copywisePolarizedVector support (fun i => t.copyVector cq l left' (copies' i))
    (fun i => t.copyVector cq b right' (copies' i)) phase
  let W := copies.piCongr (Z := fun i => EuclideanSpace ℂ (r.RecordedCopyBasis i)) (fun _ => Equiv.refl _) u
  let W' := copies'.piCongr (Z := fun i => EuclideanSpace ℂ (t.RecordedCopyBasis i)) (fun _ => Equiv.refl _) u'
  let f (i : Fin p.length) (x : Fin p[i].shape.rows → Bool) := (W i).ofLp (r.decodedCopies reply i,x)
  let g (i : Fin q.length) (x : Fin q[i].shape.rows → Bool) := (W' i).ofLp (t.decodedCopies reply' i,x)
  change L.originalRosterGraphRecordColumns f z leaf.1 leaf.2 =
    R.originalRosterGraphRecordColumns g (carry z) leaf.1 leaf.2
  let i := L.originalRosterLeafCopyEmbedding leaf
  have hCopy := originalRosterLeafCopyEmbedding_of_selection L R hSelect h leaf
  have hPlan := originalRosterCCZLeafCopy_plan_of_code L R hCode leaf hKind
  have hReal : p[i].shape.trapColor = none :=
    (congrArg (fun c : MBQCCopyPlan => c.shape.trapColor) (L.originalRosterLeafCopy_plan leaf)).trans rfl
  have samePlan : p[i] = q[mbqcOriginalRosterGeometryCopies h i] :=
    hPlan.trans (congrArg (fun k : Fin q.length => q[k]) hCopy.symm)
  have entry (j : Fin q.length) (hj : mbqcOriginalRosterGeometryCopies h i = j) :
      let row := finCongr ((congrArg Prod.fst (mbqcOriginalRosterGeometry_copy_dimensions h i)).trans
        (congrArg (fun k : Fin q.length => q[k].shape.rows) hj))
      ∀ x, f i x = g j (x ∘ row.symm) := by
    subst j
    exact r.polarizedPhysicalCopy_transport h copies cp cq i samePlan hReal
      left right left' right' hl hr l b support phase reply reply' hWord
  exact originalRosterGraphRecordColumn_transport L R h hRows leaf hCopy f g z
    (entry _ hCopy)

end

end QSampVerif.HNTest.NativeMeasurement.FourRosterReplay

end


