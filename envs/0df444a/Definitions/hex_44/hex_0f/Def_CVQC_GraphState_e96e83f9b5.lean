-- Prove2me | Definitions.hex_44.hex_0f.Def_CVQC_GraphState_e96e83f9b5
-- name    : CVQC_GraphState_e96e83f9b5
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-19T10:06:22.108838+00:00
-- url     : https://prove2.me/theorems/440f5fca-b031-5ec3-8f96-413754d6a87e
-- title:
--   Graph Profile Frame Transport
-- statement:
--   - **Graph Profile Frame Transport.** Reindexing a supported original Fourier frame keeps every physical clock bit, using the original edge-count equality.
--   - **Original Ranked Graph Code Order Selection.** The pristine roster disclosures keep each job's exact ordered selection throughout a conditional code and order average.
--   - **Original Ranked Graph Physical Coins.** The released code coordinate is the original physical trap-code permutation used by the native CCZ and target readers.
--   - **Graph Canonical Profile Marks.** The original marked raw positions are common to the canonical roster charts, even after converting to the physical tag address.
--
--   The corresponding formal source files are [Lem_QSampVerif_ProtocolNativeGraphProfileFrameTransport](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativeGraphProfileFrameTransport.lean), [Lem_QSampVerif_ProtocolOriginalRankedGraphCodeOrderSelection](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolOriginalRankedGraphCodeOrderSelection.lean), [Lem_QSampVerif_ProtocolOriginalRankedGraphPhysicalCoins](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolOriginalRankedGraphPhysicalCoins.lean), [Lem_QSampVerif_ProtocolNativeGraphCanonicalProfileMarks](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativeGraphCanonicalProfileMarks.lean), [Lem_QSampVerif_ProtocolNativePristineReticketedReference](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativePristineReticketedReference.lean), [Lem_QSampVerif_ProtocolOriginalRankedGraphForestCoins](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolOriginalRankedGraphForestCoins.lean), [Lem_QSampVerif_ProtocolOriginalRankedGraphPackedFrameSupport](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolOriginalRankedGraphPackedFrameSupport.lean), [Lem_QSampVerif_ProtocolNativeGraphCanonicalProfileCharts](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativeGraphCanonicalProfileCharts.lean), [Lem_QSampVerif_ProtocolNativePristineRankedCanonicalCell](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativePristineRankedCanonicalCell.lean), [Lem_QSampVerif_ProtocolNativePristineRecordedAxisReference](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativePristineRecordedAxisReference.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativeGraphProfileFrameTransport.lean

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

import Definitions.hex_62.hex_0e.Def_CVQC_GraphState_776d939768
import Definitions.hex_ba.hex_83.Def_CVQC_GraphState_c74891f816
import Definitions.hex_ce.hex_ab.Def_CVQC_GraphState_078557653b
import Definitions.hex_05.hex_a4.Def_CVQC_Protocol_72fbdd92c0
import Definitions.hex_b1.hex_1c.Def_CVQC_GraphState_d9ad512927
import Definitions.hex_98.hex_7f.Def_CVQC_FourState_71e8c8eced
import Definitions.hex_b9.hex_02.Def_CVQC_GraphState_210b05c854
import Definitions.hex_be.hex_76.Def_CVQC_GraphState_a3e0107484
import Definitions.hex_01.hex_92.Def_CVQC_CCZ_e0dacab20d
import Definitions.hex_28.hex_44.Def_CVQC_GraphState_0b599fc7cd


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativeGraphProfileFrameTransport


set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 11800

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms
open scoped Classical

noncomputable section

private abbrev cvqcPrivate1_Inputs (p : List MBQCCopyPlan) := Σ i : Fin p.length, MBQCOriginalRosterVertex p 0 i

/-- Reindexing a supported original Fourier frame keeps every physical
clock bit, using the original edge-count equality. -/
theorem mbqcOriginalMarkedFrames_geometry_apply {p q : List MBQCCopyPlan} {e e' : ℕ}
    (h : p.map MBQCCopyPlan.dimensions = q.map MBQCCopyPlan.dimensions)
    (E : Fin e ↪ cvqcPrivate1_Inputs p) (F : Fin e' ↪ cvqcPrivate1_Inputs q)
    (hClock : mbqcOriginalMarkedFrameClocks F = mbqcOriginalMarkedFrameClocks E)
    (frame : MBQCOriginalFourierChoice (fun j : Fin (mbqcPlanEdgeRounds p) =>
      decide (j.val ∈ mbqcOriginalMarkedFrameClocks E))) (j : Fin (mbqcPlanEdgeRounds p)) :
    let hCount : mbqcPlanEdgeRounds p = mbqcPlanEdgeRounds q :=
      congrArg (fun d : List MBQCDimensions => (d.map MBQCDimensions.edgeRounds).sum) h
    (mbqcOriginalMarkedFrames_geometry h E F hClock frame).val (Fin.cast hCount j) = frame.val j := by
  intro hCount
  change frame.val ((finCongr hCount).symm (Fin.cast hCount j)) = frame.val j
  exact congrArg frame.val (Fin.ext rfl)

private theorem cvqcPrivate1_originalFrameTable_cast {n n' : ℕ} (h : n = n') (left : Qubits n) (right : Qubits n')
    (hEq : ∀ j, right (Fin.cast h j) = left j) :
    MBQCOriginalCopyChoices.table (fun _ => false) 0 n
      (MBQCOriginalCopyChoices.ofArray (fun _ => Bool) 0 n left) =
    MBQCOriginalCopyChoices.table (fun _ => false) 0 n'
      (MBQCOriginalCopyChoices.ofArray (fun _ => Bool) 0 n' right) := by
  subst n'
  have hBook : right = left := funext fun j => hEq j
  exact congrArg (fun data : Qubits n =>
    MBQCOriginalCopyChoices.table (fun _ => false) 0 n
      (MBQCOriginalCopyChoices.ofArray (fun _ => Bool) 0 n data)) hBook.symm

/-- The supported physical frame can be used as one chronological
table in every original rank/color realization of its mode profile. -/
theorem originalGraphProfileFrames_transport {p q : List MBQCCopyPlan} {K : ℕ}
    (h : p.map MBQCCopyPlan.dimensions = q.map MBQCCopyPlan.dimensions)
    (hp : mbqcPlanVertices p ≤ K) (hq : mbqcPlanVertices q ≤ K)
    (marks : Finset (Fin K)) (profile : Fin marks.card → Bool) :
    ∃ E : originalGraphProfileFrames p hp marks profile ≃ originalGraphProfileFrames q hq marks profile,
      ∀ frame,
      MBQCOriginalCopyChoices.table (fun _ => false) 0 (mbqcPlanEdgeRounds p)
        (MBQCOriginalCopyChoices.ofArray (fun _ => Bool) 0 (mbqcPlanEdgeRounds p) frame.val) =
      MBQCOriginalCopyChoices.table (fun _ => false) 0 (mbqcPlanEdgeRounds q)
        (MBQCOriginalCopyChoices.ofArray (fun _ => Bool) 0 (mbqcPlanEdgeRounds q) (E frame).val) := by
  let equatorial := originalGraphProfileEquatorial marks profile
  let pEquator := mbqcOriginalGraphMarkedEmbedding p (originalGraphSourceEquator p hp marks equatorial)
  let qEquator := mbqcOriginalGraphMarkedEmbedding q (originalGraphSourceEquator q hq marks equatorial)
  obtain ⟨I,_,_,_,hEq,_,_⟩ := mbqcOriginalGraphMarkedCharge_geometry h hp hq marks
    equatorial equatorial (fun _ _ => Iff.rfl)
  have hClock := mbqcOriginalMarkedFrameClocks_geometry h I pEquator qEquator hEq
  let E := mbqcOriginalMarkedFrames_geometry h pEquator qEquator hClock
  refine ⟨E,?_⟩
  intro frame
  exact cvqcPrivate1_originalFrameTable_cast (congrArg (fun d : List MBQCDimensions => (d.map MBQCDimensions.edgeRounds).sum) h)
    frame.val (E frame).val (fun i => mbqcOriginalMarkedFrames_geometry_apply h pEquator qEquator hClock frame i)

end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolOriginalRankedGraphCodeOrderSelection


set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 14500
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout Distillation
open scoped Classical Matrix

noncomputable section

attribute [local irreducible] protocolScale protocolPreparationJobs protocolPreparationGeometry
  protocolPreparationFrontSetup

private abbrev cvqcPrivate2_Jobs (lam : ℕ) (C : TargetCircuit) := Fin (protocolPreparationJobs lam C).length
private abbrev cvqcPrivate2_Copies (lam : ℕ) (C : TargetCircuit) (j : cvqcPrivate2_Jobs lam C) :=
  (protocolPreparationJobs lam C)[j].copies (TargetOriginalTreeDepth lam C)
private abbrev cvqcPrivate2_Rows (p : List MBQCCopyPlan) := Σ i : Fin p.length, Fin p[i].shape.rows
private abbrev cvqcPrivate2_Drop {A I : Type*} (e : A ↪ I) := {i : I // i ∉ Set.range e}

private theorem cvqcPrivate2_preparationRunMask {k : PreparationTreeKind} {d bits : ℕ} (v : ℕ)
    (π : Equiv.Perm (Fin (3*7^v))) (tape : PreparationRunTape k d bits) :
    mbqcRealMask (preparationRunPlans v π tape) = List.ofFn (fun i => !(tape.trapMask.val i)) := by
  simp only [mbqcRealMask,preparationRunPlans,mbqcPrivateCopyPlans,List.map_ofFn]
  congr 1
  funext i
  change (mbqcPrivateCopyPlan _ _ _ (tape.trapMask.val i) (tape.colors i)).choice.isReal = !(tape.trapMask.val i)
  cases tape.trapMask.val i <;> rfl

/-- The pristine roster disclosures keep each job's exact ordered
selection throughout a conditional code and order average. -/
theorem originalRankedGraphCodeOrderFiber_pristineReveal (lam : ℕ) (C : TargetCircuit) (boundary : ℕ)
    (x y : OriginalRankedGraphCoins lam C)
    (hBackground : (originalRankedGraphCodeOrderFiber lam C x).1 = (originalRankedGraphCodeOrderFiber lam C y).1)
    (j : cvqcPrivate2_Jobs lam C) :
    let v := TargetOriginalCodeLevel lam C
    let d := TargetOriginalTreeDepth lam C
    let bits := protocolCoinPrecision (protocolScale lam C.encode.length)
    let jobs := protocolPreparationJobs lam C
    let reveal (r : OriginalRankedGraphCoins lam C) :=
      let tape := protocolNativePristineRankedRosterTape lam C boundary r
      preparationRosterRevealRows v d bits (protocolPrivatePermutation lam C boundary tape)
        jobs (protocolPreparationRunTapes lam C boundary tape)
    (reveal x).getD j.val ([],[]) = (reveal y).getD j.val ([],[]) := by
  intro v d bits jobs reveal
  let k := jobs[j]
  let slot : PreparationCoinSlot := ⟨1,cvqcPrivate2_Copies lam C j,cvqcPrivate2_Copies lam C j⟩
  let rank (r : OriginalRankedGraphCoins lam C) := (protocolPreparationPermutationFields lam C r.2).2 j
  let ex (r : OriginalRankedGraphCoins lam C) := protocolPreparationExactCoinFields lam C r.1
  let seed (r : OriginalRankedGraphCoins lam C) := slot.encode bits ((fun _ => (ex r).2.1 j),(ex r).2.2 j) (rank r)
  let run (r : OriginalRankedGraphCoins lam C) := preparationRunTapeFromWord k d bits (List.ofFn (seed r))
  let priv (r : OriginalRankedGraphCoins lam C) := protocolNativePristineRankedRosterTape lam C boundary r
  let code (r : OriginalRankedGraphCoins lam C) := protocolPrivatePermutation lam C boundary (priv r)
  let plans (r : OriginalRankedGraphCoins lam C) := preparationRunPlans v (code r) (run r)
  have hRanks : rank x = rank y :=
    congrArg (fun b : OriginalRankedGraphCodeOrderBackground lam C => b.2.2.2 j) hBackground
  have hRow (r : OriginalRankedGraphCoins lam C) :
      (reveal r).getD j.val ([],[]) = (mbqcRealMask (plans r),mbqcRealPositions (plans r)) := by
    have hTape : (protocolPreparationRunTapes lam C boundary (priv r))[j.val]? = some (List.ofFn (seed r)) := by
      have h := protocolPreparationRunTapes_encodedField lam C (List.replicate boundary false) r j
      simpa only [priv,protocolNativePristineRankedRosterTape,List.length_replicate] using h
    have hPair : (jobs.zip (protocolPreparationRunTapes lam C boundary (priv r)))[j.val]? =
        some (k,List.ofFn (seed r)) := List.getElem?_zip_eq_some.mpr ⟨List.getElem?_eq_getElem j.isLt,hTape⟩
    change (preparationRosterRevealRows v d bits (code r) jobs (protocolPreparationRunTapes lam C boundary (priv r))).getD
      j.val ([],[]) = _
    rw [List.getD_eq_getElem?_getD]
    simp only [preparationRosterRevealRows,List.getElem?_map,hPair,Option.map_some,Option.getD_some]
    rfl
  have hFit : k.realCopies d ≤ k.copies d := by unfold PreparationTreeKind.copies; omega
  have hMask (r : OriginalRankedGraphCoins lam C) : (run r).trapMask = permutationSelection hFit (rank r) := by
    have h := (preparationRunTapeFromWord_decoded k d bits (seed r)).2.2
    change (run r).trapMask = permutationSelection hFit (slot.decode bits (seed r)).2 at h
    simpa only [seed,PreparationCoinSlot.decode_encode] using h
  have hReal : mbqcRealMask (plans x) = mbqcRealMask (plans y) :=
    (cvqcPrivate2_preparationRunMask v (code x) (run x)).trans
      ((congrArg (fun m => List.ofFn (fun i => !(m.val i)))
        ((hMask x).trans ((congrArg (permutationSelection hFit) hRanks).trans (hMask y).symm))).trans
          (cvqcPrivate2_preparationRunMask v (code y) (run y)).symm)
  have hLen : (plans x).length = (plans y).length :=
    (List.length_ofFn : (plans x).length = k.copies d).trans
      (List.length_ofFn : (plans y).length = k.copies d).symm
  exact (hRow x).trans ((Prod.ext hReal (by simp only [mbqcRealPositions,hReal,hLen])).trans (hRow y).symm)

/-- The original reveal message is identical throughout the hidden
code and order fiber of its actual public roster selection. -/
theorem originalRankedGraphCodeOrderFiber_pristineDisclosure (lam : ℕ) (C : TargetCircuit) (boundary : ℕ)
    (x y : OriginalRankedGraphCoins lam C)
    (hBackground : (originalRankedGraphCodeOrderFiber lam C x).1 = (originalRankedGraphCodeOrderFiber lam C y).1) :
    protocolPreparationReveal lam C boundary (protocolNativePristineRankedRosterTape lam C boundary x) =
      protocolPreparationReveal lam C boundary (protocolNativePristineRankedRosterTape lam C boundary y) := by
  let tape (r : OriginalRankedGraphCoins lam C) := protocolNativePristineRankedRosterTape lam C boundary r
  let rows (r : OriginalRankedGraphCoins lam C) := protocolPreparationRevealRows lam C boundary (tape r)
  have hLen (r : OriginalRankedGraphCoins lam C) : (rows r).length = (protocolPreparationJobs lam C).length :=
    protocolPreparationRevealRows_length lam C boundary (tape r)
  have hRows : rows x = rows y := by
    apply List.ext_getElem ((hLen x).trans (hLen y).symm)
    intro i hx hy
    let j : cvqcPrivate2_Jobs lam C := ⟨i,hLen x ▸ hx⟩
    have h : (rows x).getD i ([],[]) = (rows y).getD i ([],[]) :=
      originalRankedGraphCodeOrderFiber_pristineReveal lam C boundary x y hBackground j
    rwa [List.getD_eq_getElem _ _ hx,List.getD_eq_getElem _ _ hy] at h
  rw [protocolPreparationReveal_eq,protocolPreparationReveal_eq]
  exact congrArg (fun r => tup (r.map preparationRevealRowCode)) hRows

private theorem cvqcPrivate2_rows_eq {p : List MBQCCopyPlan} (x y : cvqcPrivate2_Rows p)
    (hCopy : x.1.val = y.1.val) (hRow : x.2.val = y.2.val) : x = y := by
  rcases x with ⟨i,a⟩
  rcases y with ⟨j,b⟩
  obtain rfl := Fin.ext hCopy
  exact congrArg (Sigma.mk i) (Fin.ext hRow)

/-- Pull back a selected row from one reference roster and carry it
through the common master chart to another roster. -/
theorem mbqcOriginalRosterGeometryRows_pullback {p q q' : List MBQCCopyPlan}
    (h : p.map MBQCCopyPlan.dimensions = q.map MBQCCopyPlan.dimensions)
    (h' : p.map MBQCCopyPlan.dimensions = q'.map MBQCCopyPlan.dimensions) (a : cvqcPrivate2_Rows q) :
    mbqcOriginalRosterGeometryRows h' ((mbqcOriginalRosterGeometryRows h).symm a) =
      mbqcOriginalRosterGeometryRows (h.symm.trans h') a := cvqcPrivate2_rows_eq _ _ rfl rfl

private theorem cvqcPrivate2_terminalByLeaf_geometry {v d bits base ambient start start' gates reports : ℕ}
    {π π' : Equiv.Perm (Fin (3*7^v))} {jobs : List PreparationTreeKind} {tapes tapes' keys keys' : List Str}
    (R : FourRosterReplay v d bits base ambient start gates reports π jobs tapes keys)
    (T : FourRosterReplay v d bits base ambient start' gates reports π' jobs tapes' keys')
    (hGeo : (preparationRosterPlans v d bits π jobs tapes).map MBQCCopyPlan.dimensions =
      (preparationRosterPlans v d bits π' jobs tapes').map MBQCCopyPlan.dimensions)
    (hSelected : ∀ j, (R.originalRosterJobLeaves j).selected = (T.originalRosterJobLeaves j).selected)
    (a : Σ a : PreparationRosterLeaf d jobs, Fin (jobs[a.1].resourceRows v)) :
    mbqcOriginalRosterGeometryRows hGeo (R.originalRosterTerminalByLeaf a) = T.originalRosterTerminalByLeaf a := by
  let j := a.1.1
  let L := R.originalRosterJobLeaves j
  let M := T.originalRosterJobLeaves j
  let i := R.originalRosterSelectedIndex j a.1.2
  let i' := T.originalRosterSelectedIndex j a.1.2
  have hFirst : L.first = M.first :=
    (preparationRevealCopyOffset_eq _ _ _ _ _ _ R.rows j.val).trans
      (preparationRevealCopyOffset_eq _ _ _ _ _ _ T.rows j.val).symm
  have hGet : L.selected[i] = M.selected[i'] := by
    have h := congrArg (fun s : List ℕ => s.getD a.1.2.val 0) (hSelected j)
    have hL : a.1.2.val < L.selected.length := i.isLt
    have hM : a.1.2.val < M.selected.length := i'.isLt
    rw [List.getD_eq_getElem _ _ hL,List.getD_eq_getElem _ _ hM] at h
    exact h
  apply cvqcPrivate2_rows_eq
  · change L.first+L.selected[i] = M.first+M.selected[i']
    exact congrArg₂ Nat.add hFirst hGet
  · rfl

/-- In the literal pristine graph charts, changing the hidden code
and two order words carries selected leaves to the same physical
copy and row numbers. -/
theorem protocolNativeOriginalGraph_selectedRows_codeOrderFiber
    {Pprep : ℕ → TargetCircuit → Prover} {offset geometry physicalBase : Str → Str}
    (hLayout : ProtocolNativePreparationLayoutSpec Pprep offset geometry physicalBase)
    (family : ℕ → TargetCircuit → PublicSource) (b : ℕ) (suffix : Str → Str)
    (lam : ℕ) (C : TargetCircuit) (x y : OriginalRankedGraphCoins lam C)
    (hBackground : (originalRankedGraphCodeOrderFiber lam C x).1 = (originalRankedGraphCodeOrderFiber lam C y).1)
    (a : OriginalRecordedSelectedRows lam C) :
    let boundary := (offset (commonInput lam C)).length
    let left := protocolNativePristineRankedRosterTape lam C boundary x
    let right := protocolNativePristineRankedRosterTape lam C boundary y
    let hGeo := (protocolRosterPlansFromTape_geometry lam C boundary left).trans
      (protocolRosterPlansFromTape_geometry lam C boundary right).symm
    mbqcOriginalRosterGeometryRows hGeo (protocolNativeOriginalGraph_selectedRows hLayout family b suffix lam C left a) =
      protocolNativeOriginalGraph_selectedRows hLayout family b suffix lam C right a := by
  intro boundary left right hGeo
  let R := protocolNativeOriginalGraph_geometryRoster hLayout family b suffix lam C left
  let T := protocolNativeOriginalGraph_geometryRoster hLayout family b suffix lam C right
  exact cvqcPrivate2_terminalByLeaf_geometry R T hGeo
    (fun j => congrArg Prod.snd (originalRankedGraphCodeOrderFiber_pristineReveal lam C boundary x y hBackground j)) a

/-- The actual ciphertext chart in a positive forest row is pulled
back to the common raw master chart. Transport of a discarded word
therefore gives exactly the same effective ciphertext submatrix. -/
theorem mbqcOriginalRosterGeometryCipherSlice_transport {A O : Type*} {p q q' : List MBQCCopyPlan}
    (h : p.map MBQCCopyPlan.dimensions = q.map MBQCCopyPlan.dimensions)
    (h' : p.map MBQCCopyPlan.dimensions = q'.map MBQCCopyPlan.dimensions)
    (selected : A ↪ cvqcPrivate2_Rows q) (selected' : A ↪ cvqcPrivate2_Rows q')
    (hSelected : ∀ a, mbqcOriginalRosterGeometryRows (h.symm.trans h') (selected a) = selected' a)
    (N : Matrix O (cvqcPrivate2_Rows p → Bool) ℂ) (z : cvqcPrivate2_Drop selected → Bool) :
    let e := mbqcOriginalRosterGeometryRows (h.symm.trans h')
    let carry := mbqcOriginalTerminalDiscardedWordsEquiv e selected selected' hSelected
    let cipher := (Equiv.arrowCongr (mbqcOriginalRosterGeometryRows h) (Equiv.refl Bool)).symm
    let cipher' := (Equiv.arrowCongr (mbqcOriginalRosterGeometryRows h') (Equiv.refl Bool)).symm
    N.submatrix id (cipher ∘ mbqcOriginalTerminalMergedWord selected z) =
      N.submatrix id (cipher' ∘ mbqcOriginalTerminalMergedWord selected' (carry z)) := by
  intro e carry cipher cipher'
  let m := Equiv.arrowCongr e (Equiv.refl Bool)
  have hCipher : (cipher : (cvqcPrivate2_Rows q → Bool) → (cvqcPrivate2_Rows p → Bool)) ∘ m.symm = cipher' := by
    funext w i
    change w (e (mbqcOriginalRosterGeometryRows h i)) = w (mbqcOriginalRosterGeometryRows h' i)
    exact congrArg w (cvqcPrivate2_rows_eq _ _ rfl rfl)
  have hSlice := mbqcOriginalTerminalCipherSlice_transport e selected selected' hSelected cipher N z
  exact hSlice.trans (congrArg (fun f => N.submatrix id (f ∘ mbqcOriginalTerminalMergedWord selected' (carry z))) hCipher)

end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolOriginalRankedGraphPhysicalCoins


set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 13500
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout Distillation TrapCode TriorthogonalCCZ
open scoped Classical

noncomputable section

private abbrev cvqcPrivate3_V (lam : ℕ) (C : TargetCircuit) := TargetOriginalCodeLevel lam C

/-- The released code coordinate is the original physical trap-code
permutation used by the native CCZ and target readers. -/
abbrev OriginalRankedGraphPhysicalHidden (lam : ℕ) (C : TargetCircuit) :=
  Equiv.Perm (Positions (cvqcPrivate3_V lam C)) × (OriginalForestOrderControl lam C → Bool) × ((TargetCCZIndex lam C × Fin 3) → Bool)

/-- The full preparation lattice can be averaged on the original
physical code together with the two independent order words. -/
def originalRankedGraphPhysicalCodeOrderFiber (lam : ℕ) (C : TargetCircuit) :
    OriginalRankedGraphCoins lam C ≃ OriginalRankedGraphCodeOrderBackground lam C × OriginalRankedGraphPhysicalHidden lam C :=
  let e : Positions (cvqcPrivate3_V lam C) ≃ Fin (3*7^cvqcPrivate3_V lam C) := finProdFinEquiv
  (originalRankedGraphCodeOrderFiber lam C).trans ((Equiv.refl _).prodCongr (e.symm.permCongr.prodCongr (Equiv.refl _)))

/-- The physical code, Section 10 control, and target control are the
coordinates read at the actual original private tape addresses. -/
theorem originalRankedGraphPhysicalCodeOrderFiber_pristine (lam : ℕ) (C : TargetCircuit) (boundary : ℕ)
    (x : OriginalRankedGraphCoins lam C) :
    let hidden := (originalRankedGraphPhysicalCodeOrderFiber lam C x).2
    let tape := protocolNativePristineRankedRosterTape lam C boundary x
    let orders := protocolDistillationOrderTable lam C boundary tape
    protocolPrivatePermutation lam C boundary tape = flatTrapPermutation hidden.1 ∧
      (∀ a, orders.getD (originalForestCCZOrderJob lam C a).val false = hidden.2.1 a) ∧
      ∀ i g, targetCCZSecretOrder (targetInstructionRosterBase lam C i.val.val) orders g = hidden.2.2 (i,g) := by
  intro hidden tape orders
  have h := originalRankedGraphCodeOrderFiber_pristine lam C boundary x
  have hChart : hidden.1 = PreparationTreeKind.reportPerm (cvqcPrivate3_V lam C) (originalRankedGraphCodeOrderFiber lam C x).2.1 := rfl
  refine ⟨h.1.trans ?_,h.2⟩
  rw [hChart,flatTrapPermutation_reportPerm]

end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativeGraphCanonicalProfileMarks


set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 11600

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeLabel
open scoped Classical

/-- The original marked raw positions are common to the canonical
roster charts, even after converting to the physical tag address. -/
theorem nativeSourceCanonicalRawCell_markedPositions {K L : ℕ} (h : L = K)
    (T : Finset (Fin K)) (f : ↥T → SourceDefectFamily) {r : ℕ} [NeZero r] (hK : K = r*r) :
    let actual := nativeSourceCastFamily h.symm T f
    let mark := actual.1.map ((rspTagVertexOrder r).trans (finCongr (h.trans hK).symm)).symm.toEmbedding
    mark.map (rspTagVertexOrder r).toEmbedding = T.map (finCongr hK).toEmbedding := by
  intro actual mark
  cases h
  unfold mark actual nativeSourceCastFamily
  rw [Finset.map_map]
  apply congrArg (fun E : Fin K ↪ Fin (r*r) => T.map E)
  ext j
  simp only [Function.Embedding.trans_apply,Equiv.toEmbedding_apply,Equiv.symm_trans_apply,Equiv.apply_symm_apply]
  rfl

/-- A marked source input occupies its exact original retained
position after installing the authentic roster's mode book. -/
theorem nativeSourceCanonicalRawCell_family_marked {K L : ℕ} (T : Finset (Fin K)) (f : ↥T → SourceDefectFamily)
    (h : L = K) :
    let defect (i : Fin L) := if h' : Fin.cast h i ∈ T then some (f ⟨Fin.cast h i,h'⟩) else none
    ∀ j : ↥T, (defect (Fin.cast h.symm j.val)).isSome = true := by
  intro defect j
  have back : Fin.cast h (Fin.cast h.symm j.val) = j.val := Fin.ext rfl
  unfold defect
  rw [back,dif_pos j.property]
  rfl

/-- At the exact roster selected by a fixed profile, the canonical
raw cell uses precisely that profile's supported Fourier type sets. -/
theorem nativeSourceCanonicalRawCell_profileSlots {K L r : ℕ} [NeZero r]
    (T : Finset (Fin K)) (f : ↥T → SourceDefectFamily) (h : L = K) (hK : K = r*r)
    (plans : List MBQCCopyPlan) (hFit : mbqcPlanVertices plans ≤ K) (modes : List RSPComputationMode)
    (profile : Fin T.card → Bool) (hProfile : originalGraphMarkedModeProfile T modes = profile) :
    let mode (j : Fin (mbqcPlanVertices plans)) := decide (modes.getD j.val .computational = .computational)
    let actual := nativeSourceCastFamily h.symm T f
    let mark := actual.1.map ((rspTagVertexOrder r).trans (finCongr (h.trans hK).symm)).symm.toEmbedding
    let charged := mbqcOriginalActiveMarkedSlots plans (hFit.trans hK.le) (mark.map (rspTagVertexOrder r).toEmbedding)
    let equatorial := originalGraphProfileEquatorial T profile
    originalGraphSourceEquator plans hFit T equatorial = charged.filter (fun j => mode j = false) ∧
    originalGraphSourceComp plans hFit T equatorial = charged.filter (fun j => mode j = true) := by
  intro mode actual mark charged equatorial
  have hEqual := nativeSourceCanonicalRawCell_markedPositions h T f hK
  have same : charged = mbqcOriginalActiveMarkedSlots plans hFit T := by
    unfold charged
    rw [hEqual]
    cases hK
    have hId : (finCongr (show r*r = r*r from rfl)).toEmbedding = Function.Embedding.refl _ := by
      ext j
      rfl
    rw [hId,Finset.map_refl]
  rw [same]
  exact originalGraphSourceProfileSlots_eq plans hFit T modes profile hProfile

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativePristineReticketedReference


set_option autoImplicit false
set_option maxHeartbeats 5700000
set_option maxRecDepth 15300

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript NativeLabel Distillation
open NativeLabel.MarkedSourcePrepass
open scoped Classical Matrix MatrixOrder ComplexOrder

private abbrev cvqcPrivate5_Density (n j : ℕ) := Matrix (Qubits (nativeSourceWidth n j)) (Qubits (nativeSourceWidth n j)) ℂ

private theorem cvqcPrivate5_sourceReticketReferenceAux_side
    {S : QFHEScheme} {κ L r : ℕ} [NeZero r] {P : Prover} {windows : RSPKeepWindows}
    {family : Fin windows.before.length → Option SourceDefectFamily}
    (path : NativeSourceLowFixedPath P S κ L windows family)
    (hFull : windows.before.length = r*r) (hKeep : r*r ≤ (path.log (r*r)).retained.length)
    (input : Matrix (Qubits P.n) (Qubits P.n) ℂ) (hInput : 0 ≤ input)
    (marks : Finset (RSPTagVertex r)) (tags : Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel)
    (copied : Fin (r*r) → Bool) (right : Bool) :
    ({path.orientationHistory hFull hKeep input hInput right with copied := copied}).computationReferenceAux marks tags =
      ({path.orientationHistory hFull hKeep input hInput false with copied := copied}).computationReferenceAux marks tags := by
  let left := {path.orientationHistory hFull hKeep input hInput right with copied := copied}
  let base := {path.orientationHistory hFull hKeep input hInput false with copied := copied}
  have hInputEq : left.input = base.input := rfl
  have hOrientation : left.orientation marks = base.orientation marks := by
    funext v
    unfold NativeSourceOrientationHistory.orientation
    rfl
  have hLabels (p : RSPTagVertex r × Fin 8) : left.labels marks tags p.1 p.2.succ =
      base.labels marks tags p.1 p.2.succ := by
    by_cases h : p.1 ∈ marks
    · simp only [NativeSourceOrientationHistory.labels,if_pos h]
    · simp only [NativeSourceOrientationHistory.labels,if_neg h,Fin.cons_succ]
      rfl
  exact left.computationReferenceAux_eq base marks tags hInputEq hOrientation hLabels

/-- The normalized rectangle at a reticketed first axis has the same
original source score and the same source reference as its baseline
physical record. Only the original rectangular operator changes. -/
def NativeSourceOriginalGraphAxisReferenceReticketOnSchedule {S : QFHEScheme} {κ L bits N r m : ℕ} [NeZero r]
    (P : Prover) (calibration defect : ℕ) (modes : List RSPComputationMode)
    (coins : ℕ → RSPAttemptCoins S κ L bits) (pick : ℕ → Bool) : Prop :=
    let windows := rspSourceKeepWindows pick (r*r) N
    ∀ {family : Fin windows.before.length → Option SourceDefectFamily}
      (base : NativeSourceLowFixedPath P S κ L windows family)
      (hFull : windows.before.length = r*r) (hSlot : m ≤ windows.before.length)
      (hKeep : r*r ≤ (base.log (r*r)).retained.length)
      (hRequest : base.request = rspIndexedRequest calibration defect modes coins)
      (marks : Finset (RSPTagVertex r)) (tags : Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel)
      (copied : Fin (r*r) → Bool) (right : Bool)
      (tickets : Fin m → (Qubits 2 × Bool) × Qubits 4) (answer : Fin windows.before.length → Bool),
    let hFit : m ≤ (rspKeptIndices pick (r*r) N).length :=
      hSlot.trans (by rw [← (rspSourceKeepWindows_spec pick (r*r) N).1,List.length_map])
    let site := originalGraphRetainedAttemptEmbedding pick (r*r) N m hFit
    let request := rspIndexedRequest calibration defect modes (originalGraphReticketCoins site tickets coins)
    let refill := base.withFreshLabels request (base.computationReplies answer)
    ∀ (hRefill : r*r ≤ (refill.log (r*r)).retained.length),
    let input := amplitudeDensity (zeroState P.n)
    let hInput : 0 ≤ input := (Matrix.posSemidef_vecMulVec_self_star (zeroState P.n)).nonneg
    let I (i : Fin (r*r)) := NativeSourceMarkedSideKrausIndex S κ L (nativeOriginalRetainedStep P windows false i.val)
    let X : NativeSourceOrientationHistory S κ L P.n r I :=
      {base.orientationHistory hFull hKeep input hInput false with copied := copied}
    let Y : NativeSourceOrientationHistory S κ L P.n r I :=
      {refill.orientationHistory hFull hRefill input hInput right with copied := copied}
    let T : cvqcPrivate5_Density P.n (r*r) := cast (congrArg (cvqcPrivate5_Density P.n) hFull) refill.trailing.2
    nativeSourceOriginalGraphAxisReference refill hFull hRefill marks tags copied calibration defect right =
      if rspAttemptChecks calibration defect (r*r) ((base.log (r*r)).withCheckedTags r marks tags) then
        ∑ j, refMass (liveReference (RSPTagVertex r → Bool) (X.computationReferenceAux marks tags))
          (Y.computationReferenceOperator marks T j)
      else 0

set_option cleanup.letToHave false in
theorem nativeSourceOriginalGraphAxisReference_reticketOnSchedule {S : QFHEScheme} {κ L bits N r m : ℕ} [NeZero r]
    (P : Prover) (calibration defect : ℕ) (modes : List RSPComputationMode)
    (coins : ℕ → RSPAttemptCoins S κ L bits) (pick : ℕ → Bool)
    (hPick : rspIndexedChoice calibration modes.length defect coins = pick) :
    NativeSourceOriginalGraphAxisReferenceReticketOnSchedule (N := N) (r := r) (m := m) P calibration defect modes coins pick := by
  unfold NativeSourceOriginalGraphAxisReferenceReticketOnSchedule
  intro windows family base hFull hSlot hKeep hRequest marks tags copied right tickets answer hFit site request refill hRefill
    input hInput I X Y T
  have hBefore : sourceRequestPrepares base.request = pick :=
    (congrArg sourceRequestPrepares hRequest).trans ((nativeSourceIndexedRequest_prepares calibration defect modes coins).trans hPick)
  have hAfter : sourceRequestPrepares request = pick :=
    (nativeSourceIndexedRequest_prepares calibration defect modes (originalGraphReticketCoins site tickets coins)).trans hPick
  have hSchedule : windows.before.map Prod.snd = rspKeptIndices (sourceRequestPrepares base.request) (r*r) N := by
    rw [hBefore]
    exact (rspSourceKeepWindows_spec pick (r*r) N).1
  have hClock : windows.flatten = List.range N := (rspSourceKeepWindows_spec pick (r*r) N).2
  have hTest (j : ℕ) (hj : sourceRequestPrepares base.request j = false) : base.request j = request j := by
    have hAway : j ∉ Set.range site := by
      rintro ⟨a,ha⟩
      have hAt : site a ∈ rspKeptIndices pick (r*r) N := List.getElem_mem (a.isLt.trans_le hFit)
      have hYes := (List.mem_filter.mp (List.mem_of_mem_take hAt)).2
      rw [hBefore,← ha,hYes] at hj
      contradiction
    exact (congrFun hRequest j).trans (originalGraphReticket_request_off calibration defect modes site tickets coins j hAway).symm
  have hAxes (i : Fin windows.before.length) (j : Fin 8) :
      sourceRequestAxes (request (windows.before.get i).2) j.succ =
        sourceRequestAxes (base.request (windows.before.get i).2) j.succ := by
    let clock := (windows.before.get i).2
    let old := rspIndexedRequest calibration defect modes coins
    have h := originalGraphReticket_request calibration defect modes site tickets coins clock
    change request clock = (match old clock with
      | .test t => .test t
      | .prepare axes => .prepare (Fin.cons _ (Fin.tail axes))) at h
    change sourceRequestAxes (request clock) j.succ = sourceRequestAxes (base.request clock) j.succ
    rw [h,hRequest]
    change _ = sourceRequestAxes (old clock) j.succ
    cases old clock <;> rfl
  have hGuard := base.withComputationReplies_guards calibration defect hFull hClock hSchedule request answer
    (hBefore.trans hAfter.symm) hTest hAxes marks tags
  have hAux := (base.withComputationReplies_referenceAux hFull hClock hSchedule request answer
    (hBefore.trans hAfter.symm) hAxes marks tags input hInput copied right hKeep hRefill).2
  have hSame : Y.computationReferenceAux marks tags = X.computationReferenceAux marks tags :=
    hAux.trans (cvqcPrivate5_sourceReticketReferenceAux_side base hFull hKeep input hInput marks tags copied right)
  unfold nativeSourceOriginalGraphAxisReference
  dsimp only
  change (if rspAttemptChecks calibration defect (r*r) ((refill.log (r*r)).withCheckedTags r marks tags) then
    ∑ j, refMass (liveReference (RSPTagVertex r → Bool) (Y.computationReferenceAux marks tags))
      (Y.computationReferenceOperator marks T j) else 0) = _
  rw [hGuard.1,hSame]

abbrev NativeSourceOriginalGraphAxisReferenceReticket {S : QFHEScheme} {κ L bits N r m : ℕ} [NeZero r]
    (P : Prover) (calibration defect : ℕ) (modes : List RSPComputationMode)
    (coins : ℕ → RSPAttemptCoins S κ L bits) : Prop :=
  NativeSourceOriginalGraphAxisReferenceReticketOnSchedule (N := N) (r := r) (m := m) P calibration defect modes coins
    (rspIndexedChoice calibration modes.length defect coins)

/-- Read the new physical rectangle on the original source
keep schedule before Bell. -/
theorem nativeSourceOriginalGraphAxisReference_reticket {S : QFHEScheme} {κ L bits N r m : ℕ} [NeZero r]
    (P : Prover) (calibration defect : ℕ) (modes : List RSPComputationMode)
    (coins : ℕ → RSPAttemptCoins S κ L bits) :
    NativeSourceOriginalGraphAxisReferenceReticket (N := N) (r := r) (m := m) P calibration defect modes coins :=
  nativeSourceOriginalGraphAxisReference_reticketOnSchedule P calibration defect modes coins
    (rspIndexedChoice calibration modes.length defect coins) rfl

/-- The same checked private tag table gives the same workspace
reference for the physical source rectangles across ranked rosters. -/
theorem nativeSourceComputationReferenceAux_of_checkedTags {S : QFHEScheme} {κ L n r : ℕ} [NeZero r]
    {I : Fin (r*r) → Type} (left right : NativeSourceOrientationHistory S κ L n r I)
    (marks : Finset (RSPTagVertex r)) (tags : Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel)
    (hInput : left.input = right.input) (hOrientation : left.orientation marks = right.orientation marks)
    (hTags : rspTagPrivateLabel r (left.log.withCheckedTags r marks tags) =
      rspTagPrivateLabel r (right.log.withCheckedTags r marks tags)) :
    left.computationReferenceAux marks tags = right.computationReferenceAux marks tags := by
  refine left.computationReferenceAux_eq right marks tags hInput hOrientation fun p => ?_
  by_cases h : p.1 ∈ marks
  · simp only [NativeSourceOrientationHistory.labels,if_pos h]
  · simpa only [NativeSourceOrientationHistory.labels,if_neg h,Fin.cons_succ] using congrFun hTags (p.1,p.2)

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolOriginalRankedGraphForestCoins


set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 13100
set_option backward.isDefEq.respectTransparency true
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout Distillation TrapCode TriorthogonalCCZ
open scoped Classical

noncomputable section

attribute [local irreducible] protocolScale protocolPreparationJobs

private abbrev cvqcPrivate6_V (lam : ℕ) (C : TargetCircuit) := TargetOriginalCodeLevel lam C
private abbrev cvqcPrivate6_D (lam : ℕ) (C : TargetCircuit) := TargetOriginalTreeDepth lam C
private abbrev cvqcPrivate6_Jobs (lam : ℕ) (C : TargetCircuit) := protocolPreparationJobs lam C
private abbrev cvqcPrivate6_Code (lam : ℕ) (C : TargetCircuit) := Equiv.Perm (Positions (cvqcPrivate6_V lam C))
private abbrev cvqcPrivate6_Target (lam : ℕ) (C : TargetCircuit) := (TargetCCZIndex lam C × Fin 3) → Bool
private abbrev cvqcPrivate6_Pick := Fin 14 → Fin 3 → Bool

/-- The genuine native secret table on a pristine ranked tape is the
reassembled order word of the background, chronological forest, and target. -/
theorem originalRankedGraphForest_orderTable {lam ambient : ℕ} {C : TargetCircuit}
    (R : NativeCCZRun (cvqcPrivate6_V lam C) (cvqcPrivate6_D lam C) ambient) (hJobs : R.jobs = cvqcPrivate6_Jobs lam C)
    (boundary : ℕ) (x : OriginalRankedGraphCoins lam C) :
    let fields := originalRankedGraphPhysicalCodeOrderFiber lam C x
    let code := fields.2
    let chronological := (R.originalCCZForestChronologicalOrders hJobs) code.2.1
    protocolDistillationOrderTable lam C boundary (protocolNativePristineRankedRosterTape lam C boundary x) =
      List.ofFn ((originalForestTargetDecodedOrderFields lam C).symm
        ((R.originalCCZForestChronologicalOrders hJobs).symm chronological,code.2.2,fields.1.2.1)) := by
  intro fields code chronological
  let slots := protocolPreparationCoinSlots lam C
  let bits := protocolCoinPrecision (protocolScale lam C.encode.length)
  let word := encodePreparationCoins slots bits x.1 x.2
  let pre := List.replicate boundary false
  let tape := protocolNativePristineRankedRosterTape lam C boundary x
  let orders := protocolDistillationOrderTable lam C boundary tape
  let exactOrder := (protocolPreparationExactCoinFields lam C x.1).2.1
  let E := originalForestTargetDecodedOrderFields lam C
  have hAt (j : Fin (cvqcPrivate6_Jobs lam C).length) : orders.getD j.val false = exactOrder j := by
    have he := protocolPreparationExactCoinFields_order lam C pre word j
    rw [show decodePreparationCoins slots bits word = (x.1,x.2) from decodePreparationCoins_encode _ _ _ _] at he
    simpa only [pre,orders,tape,exactOrder,word,protocolNativePristineRankedRosterTape,List.length_replicate] using he
  have hLength : orders.length = (cvqcPrivate6_Jobs lam C).length := by
    simp only [orders,protocolDistillationOrderTable,List.length_map,protocolPreparationRunTapes_length]
  have hTable : orders = List.ofFn exactOrder := by
    apply List.ext_getElem (hLength.trans List.length_ofFn.symm)
    intro i hi hi'
    let j : Fin (cvqcPrivate6_Jobs lam C).length := ⟨i,hLength ▸ hi⟩
    have hj := hAt j
    rw [List.getD_eq_getElem _ _ hi] at hj
    simpa only [List.getElem_ofFn] using hj
  have hFields : E exactOrder = (code.2.1,code.2.2,fields.1.2.1) := rfl
  have hPacked : exactOrder = E.symm (code.2.1,code.2.2,fields.1.2.1) := by
    rw [← hFields,E.symm_apply_apply]
  change orders = _
  rw [hTable,hPacked]
  simp only [chronological,Equiv.symm_apply_apply,E]

/-- Reindex the exact uniform private graph fiber in the order used by the
physical forest and target means. -/
def originalRankedGraphForestMeanEquiv {lam ambient : ℕ} {C : TargetCircuit}
    (R : NativeCCZRun (cvqcPrivate6_V lam C) (cvqcPrivate6_D lam C) ambient) (hJobs : R.jobs = cvqcPrivate6_Jobs lam C) :
    OriginalRankedGraphPhysicalHidden lam C ≃ cvqcPrivate6_Target lam C × cvqcPrivate6_Code lam C × (Fin R.nodes → cvqcPrivate6_Pick) where
  toFun x := (x.2.2,x.1,R.originalCCZForestChronologicalOrders hJobs x.2.1)
  invFun x := (x.2.1,(R.originalCCZForestChronologicalOrders hJobs).symm x.2.2,x.1)
  left_inv x := by
    rcases x with ⟨c,a,s⟩
    exact congrArg (fun u => (c,u,s)) ((R.originalCCZForestChronologicalOrders hJobs).symm_apply_apply a)
  right_inv x := by
    rcases x with ⟨s,c,a⟩
    exact congrArg (fun u => (s,c,u)) ((R.originalCCZForestChronologicalOrders hJobs).apply_symm_apply a)

theorem originalRankedGraphForestMean {lam ambient : ℕ} {C : TargetCircuit}
    (R : NativeCCZRun (cvqcPrivate6_V lam C) (cvqcPrivate6_D lam C) ambient) (hJobs : R.jobs = cvqcPrivate6_Jobs lam C)
    {M : Type*} [AddCommMonoid M] [Module ℂ M] (read : OriginalRankedGraphPhysicalHidden lam C → M) :
    let E := originalRankedGraphForestMeanEquiv R hJobs
    (Fintype.card (OriginalRankedGraphPhysicalHidden lam C) : ℂ)⁻¹ • ∑ x, read x =
      (Fintype.card (cvqcPrivate6_Target lam C) : ℂ)⁻¹ • ∑ s : cvqcPrivate6_Target lam C,
        (Fintype.card (cvqcPrivate6_Code lam C) : ℂ)⁻¹ • ∑ π : cvqcPrivate6_Code lam C,
          (Fintype.card (Fin R.nodes → cvqcPrivate6_Pick) : ℂ)⁻¹ • ∑ a : Fin R.nodes → cvqcPrivate6_Pick, read (E.symm (s,π,a)) := by
  intro E
  rw [nativeMBQCUniform_reindex_split E read (fun s ca => read (E.symm (s,ca))) (fun _ _ => rfl)]
  apply congrArg (_ • ·)
  refine Finset.sum_congr rfl fun s _ => ?_
  exact nativeMBQCUniform_reindex_split (Equiv.refl _) (fun ca => read (E.symm (s,ca)))
    (fun π a => read (E.symm (s,π,a))) (fun _ _ => rfl)

end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolOriginalRankedGraphPackedFrameSupport


set_option autoImplicit false
set_option maxHeartbeats 1100000

namespace QSampVerif

open QAlgorithms
open scoped Classical

/-- Read a chronological choice at one of its actual physical clocks. -/
theorem MBQCOriginalCopyChoices.table_ofFunction_at {D : ℕ → Type} (fallback choices : ∀ j, D j)
    (k h j : ℕ) (hStart : k ≤ j) (hEnd : j < k+h) :
    table fallback k h (ofFunction choices k h) j = choices j := by
  induction h generalizing k with
  | zero => omega
  | succ h ih =>
    by_cases here : k = j
    · subst j
      simp [ofFunction,table]
    · have later : k+1 ≤ j := by omega
      simp only [ofFunction,table,dif_neg here]
      exact ih (k+1) later (by omega)

namespace HNTest.NativeMeasurement

/-- A fixed supported profile frame has its original chronological
support after decoding any private roster of the common geometry. -/
theorem originalGraphSourceFrameTable_support {p q : List MBQCCopyPlan} {K : ℕ}
    (geometry : p.map MBQCCopyPlan.dimensions = q.map MBQCCopyPlan.dimensions)
    (hp : mbqcPlanVertices p ≤ K) (hq : mbqcPlanVertices q ≤ K) (marks : Finset (Fin K))
    (equatorial : Fin K → Prop) :
    let E := mbqcOriginalGraphMarkedEmbedding p (originalGraphSourceEquator p hp marks equatorial)
    let F := mbqcOriginalGraphMarkedEmbedding q (originalGraphSourceEquator q hq marks equatorial)
    ∀ (b : MBQCOriginalFourierChoice (fun j : Fin (mbqcPlanEdgeRounds p) =>
      decide (j.val ∈ mbqcOriginalMarkedFrameClocks E))) (j : ℕ), j < mbqcPlanEdgeRounds q →
      MBQCOriginalCopyChoices.table (fun _ => false) 0 (mbqcPlanEdgeRounds p)
        (MBQCOriginalCopyChoices.ofArray (fun _ => Bool) 0 (mbqcPlanEdgeRounds p) b.val) j = true →
        j ∈ mbqcOriginalMarkedFrameClocks F := by
  intro E F b j hj hOdd
  obtain ⟨I,_,_,_,hI,_,_⟩ := mbqcOriginalGraphMarkedCharge_geometry geometry hp hq marks
    equatorial equatorial (fun _ _ => Iff.rfl)
  have hClock := mbqcOriginalMarkedFrameClocks_geometry geometry I E F hI
  have hCount : mbqcPlanEdgeRounds p = mbqcPlanEdgeRounds q :=
    congrArg List.sum (mbqcOriginalRoster_geometry_clocks geometry).1
  have hj' := hCount.symm ▸ hj
  have here : j ∈ mbqcOriginalMarkedFrameClocks E := by
    apply mbqcOriginalMarkedFrame_ofFunction_support E b j hj'
    rw [mbqcOriginalFrame_ofArray,
      MBQCOriginalCopyChoices.table_ofFunction_at _ _ 0 (mbqcPlanEdgeRounds p) j (Nat.zero_le _)
        (by simpa only [Nat.zero_add] using hj')] at hOdd
    exact hOdd
  exact (congrArg (fun s : Finset ℕ => j ∈ s) hClock).mpr here

end HNTest.NativeMeasurement
end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativeGraphCanonicalProfileCharts


set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 11600
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms MBQCPadWord
open scoped Classical

private abbrev cvqcPrivate8_Rows (p : List MBQCCopyPlan) := Σ i : Fin p.length, MBQCOriginalRosterVertex p 0 i
private abbrev cvqcPrivate8_Frames {p : List MBQCCopyPlan} {e : ℕ} (charges : Fin e ↪ cvqcPrivate8_Rows p) :=
  MBQCOriginalFourierChoice (fun j : Fin (mbqcPlanEdgeRounds p) => decide (j.val ∈ mbqcOriginalMarkedFrameClocks charges))
private abbrev cvqcPrivate8_FrameTable {p : List MBQCCopyPlan} {e : ℕ} {charges : Fin e ↪ cvqcPrivate8_Rows p} (frame : cvqcPrivate8_Frames charges) :=
  MBQCOriginalCopyChoices.table (fun _ => false) 0 (mbqcPlanEdgeRounds p)
    (MBQCOriginalCopyChoices.ofArray (fun _ => Bool) 0 (mbqcPlanEdgeRounds p) frame.val)
private abbrev cvqcPrivate8_Letters (e z : ℕ) := (Fin e → ZMod 8) × (Fin z → ZMod 2)

/-- The actual canonical raw cell's marked Fourier letters and
frames are indexed by its common profile representatives. Both
transports preserve the literal source word or chronological tape. -/
theorem nativeSourceCanonicalRawCell_profileCharts {K N r : ℕ} [NeZero r]
    {p q : List MBQCCopyPlan} (geometry : p.map MBQCCopyPlan.dimensions = q.map MBQCCopyPlan.dimensions)
    (hp : mbqcPlanVertices p ≤ K) (hq : mbqcPlanVertices q ≤ K)
    (T : Finset (Fin K)) (f : ↥T → SourceDefectFamily) (h : N = K) (hK : K = r*r)
    (modes : List RSPComputationMode) (profile : Fin T.card → Bool)
    (hProfile : originalGraphMarkedModeProfile T modes = profile) :
    let actual := nativeSourceCastFamily h.symm T f
    let mark := actual.1.map ((rspTagVertexOrder r).trans (finCongr (h.trans hK).symm)).symm.toEmbedding
    let charged := mbqcOriginalActiveMarkedSlots q (hq.trans hK.le) (mark.map (rspTagVertexOrder r).toEmbedding)
    let mode (j : Fin (mbqcPlanVertices q)) := decide (modes.getD j.val .computational = .computational)
    let equator := charged.filter fun j => mode j = false
    let comp := charged.filter fun j => mode j = true
    let E := mbqcOriginalGraphMarkedEmbedding q equator
    let C := mbqcOriginalGraphMarkedEmbedding q comp
    let profileE := originalGraphProfileEquatorial T profile
    let pEquator := originalGraphSourceEquator p hp T profileE
    let _pComp := originalGraphSourceComp p hp T profileE
    ∃ frames : originalGraphProfileFrames p hp T profile ≃ cvqcPrivate8_Frames E,
      (∀ f, cvqcPrivate8_FrameTable (p := p) (charges := mbqcOriginalGraphMarkedEmbedding p pEquator) f =
        cvqcPrivate8_FrameTable (p := q) (charges := E) (frames f)) ∧
      ∃ letters : OriginalGraphSourceLabels p hp T profileE ≃ cvqcPrivate8_Letters equator.card comp.card,
        ∀ key : Fin (mbqcPlanVertices p) → Key,
          let ciphertext := key ∘ (finCongr (congrArg mbqcVertexCount geometry)).symm
          let qBook := (mbqcOriginalRosterInputKeysEquiv q).symm ciphertext
          mbqcOriginalRosterSourceDescriptions E C qBook = letters (originalGraphSourceWord p hp T profileE key) := by
  intro actual mark charged mode equator comp E C profileE pEquator pComp
  have hSlots := nativeSourceCanonicalRawCell_profileSlots T f h hK q hq modes profile hProfile
  let qEquator := originalGraphSourceEquator q hq T profileE
  let qComp := originalGraphSourceComp q hq T profileE
  have hEq : qEquator = equator := hSlots.1
  have hComp : qComp = comp := hSlots.2
  unfold E C
  rw [← hEq,← hComp]
  obtain ⟨φ,hφ⟩ := originalGraphProfileFrames_transport geometry hp hq T profile
  refine ⟨φ,hφ,?_⟩
  obtain ⟨I,J,_,_,hI,hJ,_⟩ := mbqcOriginalGraphMarkedCharge_geometry geometry hp hq T
    profileE profileE (fun _ _ => Iff.rfl)
  let char := mbqcOriginalMarkedLabelEquiv I J
  refine ⟨char,?_⟩
  exact mbqcOriginalRosterSourceDescriptions_geometry geometry I J
    (mbqcOriginalGraphMarkedEmbedding p pEquator) (mbqcOriginalGraphMarkedEmbedding p pComp)
    (mbqcOriginalGraphMarkedEmbedding q qEquator) (mbqcOriginalGraphMarkedEmbedding q qComp) hI hJ

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativePristineRankedCanonicalCell


set_option autoImplicit false
set_option maxHeartbeats 3900000
set_option maxRecDepth 15200
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript NativeLabel
open NativeLabel.MarkedSourcePrepass
open scoped Classical

attribute [local irreducible] protocolPreparationPublicSetup protocolPreparationGeometry protocolCoinPrecision protocolScale
  protocolPreparationFrontSetup protocolRosterPlansFromTape commonInput TargetCircuit.encode

private abbrev cvqcPrivate9_Roster (lam : ℕ) (C : TargetCircuit) :=
  PreparationExactCoins (protocolPreparationCoinSlots lam C) × PreparationPermutations (protocolPreparationCoinSlots lam C)
private abbrev cvqcPrivate9_K (lam : ℕ) (C : TargetCircuit) :=
  (protocolPreparationPublicSetup lam C).side*(protocolPreparationPublicSetup lam C).side
private abbrev cvqcPrivate9_M (lam : ℕ) (C : TargetCircuit) := mbqcVertexCount (protocolPreparationGeometry lam C)
private abbrev cvqcPrivate9_cutoff (lam : ℕ) (C : TargetCircuit) := 256*(8*protocolScale lam C.encode.length)

/-- Move one shared raw cell to the actual original roster without
altering any of its raw data. The exact reader becomes the canonical
physical mode-book reader for that roster and the minority cutoff
is preserved. -/
def ProtocolNativePristineRankedRosterRawReaderOriginalCell {S : QFHEScheme}
    (front prior V : ClassicalVerifier) (source : PublicSource) (b lam : ℕ) (C : TargetCircuit)
    (P : Prover) (suffixCap boundary : ℕ) (referenceTape : Str)
    (p : RSPPublicSetup) [NeZero p.side] (hK : cvqcPrivate9_K lam C = p.side*p.side) (hSize : cvqcPrivate9_M lam C ≤ p.side*p.side)
    (_hp : p = protocolPreparationFrontSetup source b lam C suffixCap
      (protocolRosterPlansFromTape lam C boundary referenceTape))
    (reference : Question 9) (width : ℕ) (T : Finset (Fin (cvqcPrivate9_K lam C))) (f : ↥T → SourceDefectFamily)
    (majority : Bool) (q : Fin (cvqcPrivate9_cutoff lam C) → Fin 4) (word : ↥T → Qubits 9) (neg : Bool) (roster : cvqcPrivate9_Roster lam C) :
    Prop :=
    let N := rspAttemptCount p.calibration (cvqcPrivate9_K lam C) p.defect
    let tape := protocolNativePristineRankedRosterTape lam C boundary roster
    let plans := protocolRosterPlansFromTape lam C boundary tape
    let actual := protocolPreparationFrontSetup source b lam C suffixCap plans
    let book : RSPPublicSetup := {p with modes := actual.modes}
    let valid := protocolPreparationFrontSetup_valid source b lam C suffixCap plans
    let hGeo := protocolRosterPlansFromTape_geometry lam C boundary tape
    let hSide := (protocolPreparationPublicSetup_sameSizes source b lam C suffixCap plans hGeo).1
    let hModes : book.modes.length = cvqcPrivate9_K lam C := valid.2.2.2.2.trans (congrArg (fun n : ℕ => n*n) hSide).symm
    let hGrid := hModes.trans hK
    let hPlace : mbqcPlanVertices plans ≤ book.side*book.side := (congrArg mbqcVertexCount hGeo).le.trans hSize
    let N' := rspAttemptCount book.calibration book.modes.length book.defect
    let hN : N = N' := congrArg (fun n => rspAttemptCount p.calibration n p.defect) hModes.symm
    let hm : cvqcPrivate9_M lam C = mbqcPlanVertices plans := (congrArg mbqcVertexCount hGeo).symm
    let marked := nativeSourceCastFamily hModes.symm T f
    let _ : NeZero book.side := inferInstanceAs (NeZero p.side)
    let after := List.ofFn (encodePreparationCoins (protocolPreparationCoinSlots lam C)
      (protocolCoinPrecision (protocolScale lam C.encode.length)) roster.1 roster.2)
    let read (n m : ℕ) (o : Qubits width) :=
      protocolNativePristineRankedPhysicalRawReader (S := S) front prior V lam C P book n m (cvqcPrivate9_K lam C) hModes.symm
        hGrid plans hPlace after width T f majority q word neg o
    let native (o : Qubits width) :=
      nativeSourcePristineGraphModeCellReader (S := S) P book N' book.modes.length (mbqcPlanVertices plans) hGrid
        hPlace book.modes rfl (fun _ => default) reference (fun _ => 0) marked.1 marked.2 (read N' (mbqcPlanVertices plans) o)
    let rankRead := protocolNativePristineRankedRosterRawReader (S := S) front prior V source b lam C P suffixCap boundary p hK hSize
      reference width T f majority q word neg roster
    let move := nativeSourcePristineGraphRawCell_originalBook (S := S) P p hN hm hK hSize book.modes hModes
      (fun _ _ => default) reference T f
    (book = actual ∧ tape.drop boundary = after) ∧
    ∀ cell : NativeSourcePristineGraphRawCell (S := S) P p N (cvqcPrivate9_K lam C) (cvqcPrivate9_M lam C) hK hSize (fun _ => default) reference T f,
      (move cell).minority = cell.minority ∧ ∀ o, cell.eval rankRead o = (move cell).eval (native o)

/-- Exact evaluation of the shared source cell on the original roster. -/
theorem protocolNativePristineRankedRosterRawReader_originalCell {S : QFHEScheme}
    (front prior V : ClassicalVerifier) (source : PublicSource) (b lam : ℕ) (C : TargetCircuit)
    (P : Prover) (suffixCap boundary : ℕ) (referenceTape : Str)
    (p : RSPPublicSetup) [NeZero p.side] (hK : cvqcPrivate9_K lam C = p.side*p.side) (hSize : cvqcPrivate9_M lam C ≤ p.side*p.side)
    (hp : p = protocolPreparationFrontSetup source b lam C suffixCap
      (protocolRosterPlansFromTape lam C boundary referenceTape))
    (reference : Question 9) (width : ℕ) (T : Finset (Fin (cvqcPrivate9_K lam C))) (f : ↥T → SourceDefectFamily)
    (majority : Bool) (q : Fin (cvqcPrivate9_cutoff lam C) → Fin 4) (word : ↥T → Qubits 9) (neg : Bool) (roster : cvqcPrivate9_Roster lam C) :
    ProtocolNativePristineRankedRosterRawReaderOriginalCell (S := S) front prior V source b lam C P suffixCap boundary
      referenceTape p hK hSize hp reference width T f majority q word neg roster := by
  unfold ProtocolNativePristineRankedRosterRawReaderOriginalCell
  intro N tape plans actual book valid hGeo hSide hModes hGrid hPlace N' hN hm marked inst after read native rankRead move
  have hBook : book = actual :=
    (congrArg (fun v : RSPPublicSetup => {v with modes := actual.modes}) hp).trans
      (protocolNativePristineGraphSetup_modes b lam C source suffixCap boundary referenceTape tape).1
  have hDrop : tape.drop boundary = after := by
    unfold tape after protocolNativePristineRankedRosterTape
    exact List.drop_left' List.length_replicate
  refine ⟨⟨hBook,hDrop⟩,?_⟩
  intro cell
  have hEval := nativeSourcePristineGraphRawCell_originalBook_eval (S := S) (Y := ℂ) P p hN hm hK hSize
    book.modes hModes (fun _ _ => default) reference T f cell
  refine ⟨hEval.1,?_⟩
  intro o
  have hMode := nativeSourcePristineGraphModeCellReader_originalBook (S := S) (Y := ℂ) P p hN hm hK hSize
    book.modes hModes (fun _ _ => default) reference (fun _ _ => 0) T f (fun n m => read n m o)
  have hSame := hEval.2 (native o)
  have hSameAt := (congrArg (fun reader => cell.eval reader) hMode).trans hSame
  exact (NativeSourcePristineGraphRawCell.eval_apply cell rankRead o).trans hSameAt

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativePristineRecordedAxisReference


set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 15300
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript NativeLabel Distillation
open NativeLabel.MarkedSourcePrepass
open scoped Classical Matrix MatrixOrder ComplexOrder

private abbrev cvqcPrivate10_Density (n j : ℕ) := Matrix (Qubits (nativeSourceWidth n j)) (Qubits (nativeSourceWidth n j)) ℂ
private abbrev cvqcPrivate10_PhysicalSourceRawArm (n r : ℕ) (I : Fin (r*r) → Type) :=
  (∀ i : Fin (r*r), Qubits 9 ⊕ (I i × Qubits 9)) ×
    ({j : Fin (nativeSourceWidth n (r*r)) // j ∉ Set.range (nativeSourceLiveCore n (r*r))} → Bool)

/-- The scored positive reference in a canonical raw cell evaluates
the same physical first-axis rectangles as the recorded graph arm. -/
def NativeSourcePristineCanonicalRawAxisReference {S : QFHEScheme}
    (P : Prover) (p : RSPPublicSetup) [NeZero p.side] (N m : ℕ) (hK : p.modes.length = p.side*p.side)
    (hSize : m ≤ p.side*p.side) (reference : Question 9) (anchor : Fin N → Fin 9)
    (bg : Fin N → Qubits p.bits × Qubits (p.bits+120))
    (cipher : Fin N → RSPAttemptCipherCoins S p.security p.depth)
    (T : Finset (Fin p.modes.length)) (f : ↥T → SourceDefectFamily) : Prop :=
    let r := p.side
    let K := r*r
    let pick := rspIndexedChoice p.calibration p.modes.length p.defect
      (rspSourceSectionCoins (nativeSourceSetupFromTagAxes p.bits N (fun i => (bg i,fun _ => false)) (fun _ _ => Z)) cipher)
    let windows := rspSourceKeepWindows pick K N
    ∀ (hFull : windows.before.length = K),
    let marks := T.map ((rspTagVertexOrder r).trans (finCongr hK.symm)).symm.toEmbedding
    let family (i : Fin windows.before.length) :=
      if h : Fin.cast (hFull.trans hK.symm) i ∈ T then some (f ⟨Fin.cast (hFull.trans hK.symm) i,h⟩) else none
    let order := nativeSourcePristineRetainedOrder pick hFull
    let hMarked : ∀ i, (family i).isSome = true ↔ order.symm i ∈ marks :=
      (nativeSourceLowCanonicalGraphFamily (d := T.card+1) pick hK hFull T (Nat.lt_succ_self _) f).2.1
    let first := nativeOriginalRetainedStep P windows false
    let next := nativeOriginalRetainedStep P windows true
    let hSlot : m ≤ windows.before.length := hSize.trans hFull.symm.le
    let hSource : m ≤ (rspSourceKeepWindows pick p.modes.length N).before.length := by rw [hK]; exact hSlot
    let clock := (finCongr (Nat.min_eq_left hSource).symm).toEmbedding.trans
      (nativeSourceOriginalGraphAxisClock pick p.modes.length N m)
    let hFit : m ≤ (rspKeptIndices pick K N).length :=
      hSlot.trans (by rw [← (rspSourceKeepWindows_spec pick K N).1,List.length_map])
    let site := originalGraphRetainedAttemptEmbedding pick K N m hFit
    let e := nativeSourcePristineAttemptEmbedding marks pick N hFull
    ∀ (outside : {j : Fin N // j ∉ Set.range clock} → Qubits 2)
      (raw : ∀ i : Fin windows.before.length, NativeSourceLowWindowBackgroundRaw P S p.security p.depth i.val
        (first i.val) (next i.val) reference (windows.before.get i).1 (family i))
      (outsideTags : {j : Fin N // j ∉ Set.range e} → Fin 8 → Axis)
      (unchecked : NativeSourcePristineUncheckedPort r marks → Axis × Bool)
      (tail : NativeSourceRawWindow (fun j => NativeUnretainedAttemptRecord S p.security p.depth
        (nativeOriginalSourceStep P windows.before.length j false) (nativeOriginalSourceStep P windows.before.length j true))
        windows.after),
    let initial : Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel := fun _ => ((Z,false),(Z,false))
    let baseAxis : Fin m → Qubits 2 := fun _ _ => false
    let baseReply : NativeSourcePristineSite r marks → Bool := fun _ => false
    let chart := nativeSourcePristineLabelEquiv r marks
    let baseTags := (nativeSourceExactTagTicketSplit e).symm
      ((fun v => (chart.symm ((initial,unchecked),baseReply) v).1),outsideTags)
    let axes (active : Fin m → Qubits 2) := (nativeSourceComputationTicketSplit clock).symm (active,outside)
    let setup (active : Fin m → Qubits 2) := nativeSourceSetupFromTagAxes p.bits N (fun i => (bg i,axes active i))
    let coins := rspSourceSectionCoins (setup baseAxis baseTags) cipher
    let request (active : Fin m → Qubits 2) (tag : Fin N → Fin 8 → Axis) :=
      rspIndexedRequest p.calibration p.defect p.modes (rspSourceSectionCoins (setup active tag) cipher)
    let path (active : Fin m → Qubits 2) :=
      nativeSourcePristineComputationCell P pick reference marks hFull (sourceFirstDecoder p.evalCode)
        (nativeSourceWindowKeptAnchor windows anchor) (request active) family hMarked raw tail outsideTags unchecked initial
    let base := path baseAxis baseReply
    let address := nativeSourceGraphPrefixAddresses hSize
    let marked := Finset.univ.filter (fun i : Fin m => address (.inl i) ∈ marks)
    let F := nativeSourceOriginalGraphPristineAnswerEquiv hSize marks
    let word (j : ↥marked) := nativeSourceLowActiveKeptLabel (family (j.val.castLE hSlot))
      (base.raw (j.val.castLE hSlot)).2 0
    let activeReply (comp : NativeSourcePristineSite r marks → Bool) (j : {i : Fin m // i ∉ marked}) :=
      (F comp).1 ⟨j.val,by simpa only [marked,Finset.mem_filter,Finset.mem_univ,true_and] using j.property⟩
    let unused (comp : NativeSourcePristineSite r marks → Bool) (i : Fin windows.before.length) :=
      nativeSourceGraphUnusedReply hSize marks (F comp).2 ((rspTagVertexOrder r).symm (Fin.cast hFull i))
    let tickets (active : Fin m → Qubits 2) (comp : NativeSourcePristineSite r marks → Bool) (pad : Fin m → Qubits 4) (j : Fin m) :=
      ((active j,nativeSourceComputationMarkedAnswers marked word (activeReply comp) j),pad j)
    let answer (active : Fin m → Qubits 2) (comp : NativeSourcePristineSite r marks → Bool) (pad : Fin m → Qubits 4)
        (i : Fin windows.before.length) :=
      if hi : i.val < m then (tickets active comp pad ⟨i.val,hi⟩).1.2 else unused comp i
    let replay (active : Fin m → Qubits 2) (comp : NativeSourcePristineSite r marks → Bool) (pad : Fin m → Qubits 4) :=
      rspIndexedRequest p.calibration p.defect p.modes (originalGraphReticketCoins site (tickets active comp pad) coins)
    let I (i : Fin K) := NativeSourceMarkedSideKrausIndex S p.security p.depth (nativeOriginalRetainedStep P windows false i.val)
    let Raw := cvqcPrivate10_PhysicalSourceRawArm P.n r I
    let Src := Matrix (Qubits P.n) ((RSPTagVertex r → Bool) × (Qubits P.n × (RSPTagVertex r × Fin 8 → Bool))) ℂ
    ∀ (copied : Fin K → Bool) (tags : Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel) (right : Bool)
      (axisCipher : (Fin m → Axis) → Raw → Src),
    let keep (active : Fin m → Qubits 2) : K ≤ ((path active baseReply).log K).retained.length := by
      let g := (nativeSourceComputationTicketSplit clock).symm (active,outside)
      let prepared := rspSourceSectionCoins (setup active baseTags) cipher
      have hPrep : sourceRequestPrepares (path active baseReply).request = pick :=
        (nativeSourceIndexedRequest_prepares p.calibration p.defect p.modes prepared).trans
          ((nativeSourceOriginalComputationSetup_controls bg g (fun _ _ => false) baseTags cipher
            p.calibration p.defect p.modes).1.trans
            (nativeSourceOriginalTagSetup_controls (fun i => (bg i,fun _ => false)) baseTags (fun _ _ => Z) cipher
              p.calibration p.defect p.modes).1)
      have hSchedule : windows.before.map Prod.snd =
          rspKeptIndices (sourceRequestPrepares (path active baseReply).request) K N := by
        rw [hPrep]
        exact (rspSourceKeepWindows_spec pick K N).1
      exact ((((path active baseReply).retained_length K N (rspSourceKeepWindows_spec pick K N).2 hSchedule).trans hFull)).ge
    let input := amplitudeDensity (zeroState P.n)
    let hInput : 0 ≤ input := (Matrix.posSemidef_vecMulVec_self_star (zeroState P.n)).nonneg
    let originalHistory : NativeSourceOrientationHistory S p.security p.depth P.n r I :=
      {base.orientationHistory hFull (keep baseAxis) input hInput false with copied := copied}
    let sourceOp (c : Fin m → (Qubits 2 × Bool) × Qubits 4) (fresh : ∀ i, NativeSourceLowFreshLabel (family i)) (z : Raw) : Src :=
      let newRequest := rspIndexedRequest p.calibration p.defect p.modes (originalGraphReticketCoins site c coins)
      let v := base.withFreshLabels newRequest fresh
      (nativeSourceOrientationPathOperator (fun i => (v.retained (Fin.cast hFull.symm i) right).ideal)
        (marks.map (rspTagVertexOrder r).toEmbedding) I (fun i => (v.retained (Fin.cast hFull.symm i) right).marked) copied
        (cast (congrArg (cvqcPrivate10_Density P.n) hFull) v.trailing.2) z).submatrix id (nativeSourceMajorityOperatorBasis P.n r)
    (∀ (c : Fin m → (Qubits 2 × Bool) × Qubits 4) (fresh : ∀ i, NativeSourceLowFreshLabel (family i)),
      let axes (j : Fin m) := (p.modes.getD j.val .computational).axis (bitsEquivFin 2 (c j).1.1)
      axisCipher axes = sourceOp c fresh) →
    let Comp := NativeSourcePristineSite r marks → Bool
    let AxisBook := Fin m → Qubits 2
    let Ω := liveReference (RSPTagVertex r → Bool) (originalHistory.computationReferenceAux marks tags)
    let scored := rspAttemptChecks p.calibration p.defect K ((base.log K).withCheckedTags r marks tags)
    nativeSourcePristineGraphReferenceReader P p N p.modes.length m hK hSize rfl cipher reference anchor T f right
      bg hFull outside raw outsideTags unchecked tail copied tags =
    (Fintype.card Comp : ℝ) * ((Fintype.card AxisBook : ℝ)⁻¹ * ∑ axis : AxisBook,
      if scored then ∑ z : Raw, refMass Ω (axisCipher
        (fun j => (p.modes.getD j.val .computational).axis (bitsEquivFin 2 (axis j))) z) else 0)

/-- The original frame coefficient reference uses exactly the same
source rectangles as the normalized first-axis reference. -/
theorem nativeSourcePristineCanonicalRawAxisReference_recorded {S : QFHEScheme}
    (P : Prover) (p : RSPPublicSetup) [NeZero p.side] (N m : ℕ) (hK : p.modes.length = p.side*p.side)
    (hSize : m ≤ p.side*p.side) (reference : Question 9) (anchor : Fin N → Fin 9)
    (bg : Fin N → Qubits p.bits × Qubits (p.bits+120))
    (cipher : Fin N → RSPAttemptCipherCoins S p.security p.depth)
    (T : Finset (Fin p.modes.length)) (f : ↥T → SourceDefectFamily) :
    NativeSourcePristineCanonicalRawAxisReference P p N m hK hSize reference anchor bg cipher T f := by
  unfold NativeSourcePristineCanonicalRawAxisReference
  intro r K pick windows hFull marks family order hMarked first next hSlot hSource clock hFit site e outside raw outsideTags
    unchecked tail initial baseAxis baseReply chart baseTags axes setup coins request path base address marked F word activeReply
    unused tickets answer replay I Raw Src copied tags right axisCipher keep input hInput originalHistory sourceOp hAxis
    Comp AxisBook Ω scored
  have hChart := nativeSourcePristineComputationCell_graphBase P p N m hK hSize reference anchor bg cipher
    hFull marks family hMarked outside raw outsideTags unchecked tail
  dsimp only at hChart
  have hPick : rspIndexedChoice p.calibration p.modes.length p.defect coins = pick := hChart.1
  have hRequested : base.request = rspIndexedRequest p.calibration p.defect p.modes coins := hChart.2.1
  have hPaths := hChart.2.2.2
  let refValue (v : NativeSourceLowFixedPath P S p.security p.depth windows family)
      (h : K ≤ (v.log K).retained.length) :=
    nativeSourceOriginalGraphAxisReference v hFull h marks tags copied p.calibration p.defect right
  change (Fintype.card Comp : ℝ) * ((Fintype.card AxisBook : ℝ)⁻¹ * ∑ axis : AxisBook,
    refValue (path axis baseReply) (keep axis)) = _
  apply congrArg ((Fintype.card Comp : ℝ) * ·)
  apply congrArg (((Fintype.card AxisBook : ℝ)⁻¹) * ·)
  refine Finset.sum_congr rfl fun axis _ => ?_
  let pad : Fin m → Qubits 4 := fun _ _ => false
  let c := tickets axis baseReply pad
  let a := answer axis baseReply pad
  let v := base.withFreshLabels (replay axis baseReply pad) (base.computationReplies a)
  have hPath : path axis baseReply = v := (hPaths axis baseReply pad).1
  have hKeep : K ≤ (v.log K).retained.length := hPath ▸ keep axis
  have hRef (v w : NativeSourceLowFixedPath P S p.security p.depth windows family)
      (hv : K ≤ (v.log K).retained.length) (hw : K ≤ (w.log K).retained.length) (he : v = w) :
      refValue v hv = refValue w hw := by subst w; rfl
  rw [hRef (path axis baseReply) v (keep axis) hKeep hPath]
  have hRet := @nativeSourceOriginalGraphAxisReference_reticketOnSchedule S p.security p.depth p.bits N r m _
    P p.calibration p.defect p.modes coins pick hPick
  unfold NativeSourceOriginalGraphAxisReferenceReticketOnSchedule at hRet
  have hSelected := @hRet family base hFull hSlot (keep baseAxis) hRequested marks tags copied right c a hKeep
  refine hSelected.trans ?_
  have hAxes := hAxis c (base.computationReplies a)
  let G (z : Raw) := sourceOp c (base.computationReplies a) z
  change axisCipher (fun j => (p.modes.getD j.val .computational).axis (bitsEquivFin 2 (axis j))) = G at hAxes
  change (if scored then ∑ z : Raw, refMass Ω (G z) else 0) = _
  rw [hAxes]

end QSampVerif.HNTest.NativeMeasurement

end


