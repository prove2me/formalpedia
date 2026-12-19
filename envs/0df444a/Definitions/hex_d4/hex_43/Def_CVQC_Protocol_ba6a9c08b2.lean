-- Prove2me | Definitions.hex_d4.hex_43.Def_CVQC_Protocol_ba6a9c08b2
-- name    : CVQC_Protocol_ba6a9c08b2
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-19T05:03:05.127784+00:00
-- url     : https://prove2.me/theorems/d44348e3-b60e-58e4-b598-2d22b961408d
-- title:
--   Graph Original Selected Record
-- statement:
--   - **Graph Original Selected Record.** The selected logical columns from an original gauged record with all unselected terminal coordinates fixed at their recorded values.
--   - **Graph Original Selected Bad Job.** For one original job, each exceptional selected leaf charges a distinct copy in that job's bank. Source marks are counted only on the copies in that bank, together with the detectable physical Pauli word.
--   - **Original Four Common Path.** A passing raw Four path in a public packet chart gives the actual strict verdicts on any matching disclosure prefix of the original verifier.
--   - **Original Graph Job Bank.** Each job's original bank keeps its contiguous set of real/test copy indices independently of the private selected subset.
--
--   The corresponding formal source files are [Lem_QSampVerif_ProtocolGraphOriginalSelectedRecord](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolGraphOriginalSelectedRecord.lean), [Lem_QSampVerif_ProtocolGraphOriginalSelectedBadJob](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolGraphOriginalSelectedBadJob.lean), [Lem_QSampVerif_ProtocolOriginalFourCommonPath](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolOriginalFourCommonPath.lean), [Lem_QSampVerif_ProtocolOriginalGraphJobBank](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolOriginalGraphJobBank.lean), [Lem_QSampVerif_ProtocolGraphOriginalFourFault](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolGraphOriginalFourFault.lean), [Lem_QSampVerif_ProtocolOriginalFourPassingPair](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolOriginalFourPassingPair.lean), [Lem_QSampVerif_ProtocolOriginalRankedJobSupport](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolOriginalRankedJobSupport.lean), [Lem_QSampVerif_ProtocolRetainedFourLeafWords](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolRetainedFourLeafWords.lean), [Lem_QSampVerif_ProtocolGraphOriginalFourPadInput](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolGraphOriginalFourPadInput.lean), [Lem_QSampVerif_ProtocolGraphOriginalFourReference](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolGraphOriginalFourReference.lean), [Lem_QSampVerif_ProtocolGraphOriginalFourierArm](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolGraphOriginalFourierArm.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolGraphOriginalSelectedRecord.lean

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

import Definitions.hex_5f.hex_62.Def_CVQC_Protocol_6b1b2e9dd7
import Definitions.hex_ba.hex_83.Def_CVQC_GraphState_c74891f816
import Definitions.hex_f6.hex_43.Def_CVQC_FourState_2b70cda43e
import Definitions.hex_12.hex_d5.Def_CVQC_Protocol_4ddab61719
import Definitions.hex_55.hex_6a.Def_CVQC_TargetCircuit_2fc56cd748
import Definitions.hex_11.hex_d2.Def_CVQC_TargetCircuit_dfeff27f3d
import Definitions.hex_9d.hex_e1.Def_CVQC_GraphState_077577a1c5
import Definitions.hex_ce.hex_ab.Def_CVQC_GraphState_078557653b


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolGraphOriginalSelectedRecord


set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 11700

namespace QSampVerif.HNTest.NativeMeasurement.FourRosterReplay

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript Distillation TrapCode PauliBinary
open scoped Classical Matrix

noncomputable section

private abbrev cvqcPrivate1_Word (n : ℕ) := Fin n → ZMod 2
private abbrev cvqcPrivate1_Leaves (d : ℕ) (jobs : List PreparationTreeKind) := PreparationRosterLeaf d jobs
private abbrev cvqcPrivate1_U (v : ℕ) {jobs : List PreparationTreeKind} {d : ℕ} (a : cvqcPrivate1_Leaves d jobs) :=
  Fin (jobs[a.1].resourceRows v)
private abbrev cvqcPrivate1_W (plans : List MBQCCopyPlan) (i : Fin plans.length) := Fin plans[i].shape.rows
private abbrev cvqcPrivate1_Rows (plans : List MBQCCopyPlan) := Σ i, cvqcPrivate1_W plans i
private abbrev cvqcPrivate1_Drop {A I : Type*} (e : A ↪ I) := {i : I // i ∉ Set.range e}

variable {v d bits base ambient sourceRounds gates reports : ℕ}
    {π : Equiv.Perm (Fin (3*7^v))} {jobs : List PreparationTreeKind} {tapes keys : List Str}
    (R : FourRosterReplay v d bits base ambient sourceRounds gates reports π jobs tapes keys)

private abbrev cvqcPrivate1_Plans (v d bits : ℕ) (π : Equiv.Perm (Fin (3*7^v))) (jobs : List PreparationTreeKind) (tapes : List Str) :=
  preparationRosterPlans v d bits π jobs tapes

/-- The selected logical columns from an original gauged record with
all unselected terminal coordinates fixed at their recorded values. -/
def originalRosterGraphRecordColumns
    (factor : ∀ i, (cvqcPrivate1_W (cvqcPrivate1_Plans v d bits π jobs tapes) i → Bool) → ℂ)
    (discarded : cvqcPrivate1_Drop R.originalRosterTerminalByLeaf → Bool) :
    ∀ j : Fin jobs.length, Fin (jobs[j].realCopies d) → cvqcPrivate1_Word (jobs[j].resourceRows v) → ℂ :=
  fun j l u => mbqcOriginalSelectedLeafColumn (cvqcPrivate1_U v) (cvqcPrivate1_W (cvqcPrivate1_Plans v d bits π jobs tapes))
    R.originalRosterLeafCopyEmbedding R.originalRosterTerminalByLeaf factor discarded ⟨j,l⟩ ((bitsEquiv _).toFun u)

/-- The same discarded clear coordinates supply the spectator scalar. -/
def originalRosterGraphRecordSpectator {S : Type*}
    (factor : ∀ i, (cvqcPrivate1_W (cvqcPrivate1_Plans v d bits π jobs tapes) i → Bool) → ℂ)
    (discarded : cvqcPrivate1_Drop R.originalRosterTerminalByLeaf → Bool) (η : S → ℂ) : S → ℂ :=
  let E := mbqcOriginalTerminalSelectionBasis R.originalRosterTerminalByLeaf Unit
  fun x => (∏ i : cvqcPrivate1_Drop R.originalRosterLeafCopyEmbedding,
    factor i.val (fun r => (E.symm (discarded,(fun _ => false),())).1 ⟨i.val,r⟩)) * η x

/-- This original selected leaf has the expected ideal code column
whenever its gauged factor is the unflipped original real record. -/
theorem originalRosterGraphRecordColumns_clean {k : ℕ} (hv : 1 ≤ v)
    (hk : mbqcPlanEdgeRounds (cvqcPrivate1_Plans v d bits π jobs tapes) ≤ k)
    (T : MBQCOriginalRosterRealRecords (cvqcPrivate1_Plans v d bits π jobs tapes))
    (factor : ∀ i, (cvqcPrivate1_W (cvqcPrivate1_Plans v d bits π jobs tapes) i → Bool) → ℂ)
    (discarded : cvqcPrivate1_Drop R.originalRosterTerminalByLeaf → Bool) (a : cvqcPrivate1_Leaves d jobs) :
    let plans := cvqcPrivate1_Plans v d bits π jobs tapes
    let i := R.originalRosterLeafCopyEmbedding a
    let row := mbqcOriginalRosterTerminalVertex plans hk i (T.positiveColumns i)
    T.angles i = (fun r c => plans[i].angles.getD (c*plans[i].shape.rows+r) 0) →
    T.flip i = (fun _ _ => false) → T.input i = MBQCRecordedCopy.plusRows plans[i].shape.rows →
    (∀ b, factor i b = T.factor k i (b ∘ row)) →
    ∃ c : ℂ, R.originalRosterGraphRecordColumns factor discarded a.1 a.2 =
      c • jobs[a.1].plainResourceColumn v (R.originalJobSecret a.1) π := by
  exact R.originalRosterSelectedColumn_clean hv hk T factor discarded a

/-- Original selected leaves that may carry arbitrary columns. The
source part uses only the truly marked retained source slots. -/
def originalRosterGraphRecordBad {K : ℕ} (marks : Finset (Fin K))
    (q : ∀ j, NativeMeasuredWord (mbqcOriginalRosterGraphWidth (cvqcPrivate1_Plans v d bits π jobs tapes) j) ×
      NativeMeasuredWord (mbqcOriginalRosterGraphWidth (cvqcPrivate1_Plans v d bits π jobs tapes) j)) :
    Finset (cvqcPrivate1_Leaves d jobs) :=
  let plans := cvqcPrivate1_Plans v d bits π jobs tapes
  (Finset.univ : Finset (cvqcPrivate1_Leaves d jobs)).filter fun a =>
    let i := R.originalRosterLeafCopyEmbedding a
    i ∈ mbqcTouchedCopies plans marks ∨ ∃ j, mbqcOriginalRosterSiteFlip plans q i j = true

theorem originalRosterGraphRecordBad_card_le {K : ℕ} (marks : Finset (Fin K))
    (q : ∀ j, NativeMeasuredWord (mbqcOriginalRosterGraphWidth (cvqcPrivate1_Plans v d bits π jobs tapes) j) ×
      NativeMeasuredWord (mbqcOriginalRosterGraphWidth (cvqcPrivate1_Plans v d bits π jobs tapes) j))
    (bank : Finset (Fin (cvqcPrivate1_Plans v d bits π jobs tapes).length))
    (hBank : ∀ a, R.originalRosterLeafCopyEmbedding a ∈ bank) :
    let plans := cvqcPrivate1_Plans v d bits π jobs tapes
    (R.originalRosterGraphRecordBad marks q).card ≤
      marks.card + (mbqcOriginalRosterDetectableSupport plans bank (mbqcTouchedCopies plans marks) q).card := by
  intro plans
  have h := mbqcOriginalSelectedFaultCount_le plans R.originalRosterLeafCopyEmbedding bank (mbqcTouchedCopies plans marks) q hBank
  refine h.trans (Nat.add_le_add_right ?_ _)
  exact (Finset.card_le_card Finset.inter_subset_right).trans (mbqcTouchedCopies_card_le plans marks)

end

end QSampVerif.HNTest.NativeMeasurement.FourRosterReplay

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolGraphOriginalSelectedBadJob


set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 10900

namespace QSampVerif.HNTest.NativeMeasurement.FourRosterReplay

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript
open scoped Classical

noncomputable section

variable {v d bits base ambient sourceRounds gates reports : ℕ}
    {π : Equiv.Perm (Fin (3*7^v))} {jobs : List PreparationTreeKind} {tapes keys : List Str}
    (R : FourRosterReplay v d bits base ambient sourceRounds gates reports π jobs tapes keys)

private abbrev cvqcPrivate2_Plans (v d bits : ℕ) (π : Equiv.Perm (Fin (3*7^v))) (jobs : List PreparationTreeKind) (tapes : List Str) :=
  preparationRosterPlans v d bits π jobs tapes

/-- For one original job, each exceptional selected leaf charges a
distinct copy in that job's bank. Source marks are counted only on the
copies in that bank, together with the detectable physical Pauli word. -/
theorem originalRosterGraphRecordBad_job_card_le {K : ℕ} (marks : Finset (Fin K))
    (q : ∀ j, NativeMeasuredWord (mbqcOriginalRosterGraphWidth (cvqcPrivate2_Plans v d bits π jobs tapes) j) ×
      NativeMeasuredWord (mbqcOriginalRosterGraphWidth (cvqcPrivate2_Plans v d bits π jobs tapes) j))
    (j : Fin jobs.length) (bank : Finset (Fin (cvqcPrivate2_Plans v d bits π jobs tapes).length))
    (hBank : ∀ l : Fin (jobs[j].realCopies d), R.originalRosterLeafCopyEmbedding ⟨j,l⟩ ∈ bank) :
    let plans := cvqcPrivate2_Plans v d bits π jobs tapes
    let changed := mbqcTouchedCopies plans marks
    let bad := R.originalRosterGraphRecordBad marks q
    ((Finset.univ : Finset (Fin (jobs[j].realCopies d))).filter (fun l => ⟨j,l⟩ ∈ bad)).card ≤
      (bank ∩ changed).card + (mbqcOriginalRosterDetectableSupport plans bank changed q).card := by
  intro plans changed bad
  let leaf : Fin (jobs[j].realCopies d) ↪ PreparationRosterLeaf d jobs :=
    ⟨fun l => ⟨j,l⟩,fun _ _ h => eq_of_heq (Sigma.mk.inj_iff.mp h).2⟩
  let selected := leaf.trans R.originalRosterLeafCopyEmbedding
  have hCount := mbqcOriginalSelectedFaultCount_le plans selected bank changed q hBank
  let faults := (Finset.univ : Finset (Fin (jobs[j].realCopies d))).filter fun l =>
    selected l ∈ changed ∨ ∃ w, mbqcOriginalRosterSiteFlip plans q (selected l) w = true
  have hSubset : ((Finset.univ : Finset (Fin (jobs[j].realCopies d))).filter (fun l => ⟨j,l⟩ ∈ bad)) ⊆ faults := by
    intro l hl
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ l,(Finset.mem_filter.mp (Finset.mem_filter.mp hl).2).2⟩
  exact (Finset.card_le_card hSubset).trans hCount

end

end QSampVerif.HNTest.NativeMeasurement.FourRosterReplay

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolOriginalFourCommonPath


set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 7000

namespace QSampVerif.HNTest.NativeMeasurement.FourRosterReplay

open QAlgorithms QAlgorithms.Complexity HonestSourceEval Distillation NativeFixedTranscript CCZInjection
open FourOriginalClearFrontier

private abbrev cvqcPrivate3_Cuts (jobs : List PreparationTreeKind) (d : ℕ) :=
  (fourPreparationJobIndices jobs).length*(fourTreeNodeOrder d).length

/-- A passing raw Four path in a public packet chart gives the actual
strict verdicts on any matching disclosure prefix of the original verifier. -/
theorem originalRosterLiteralVerdicts_of_sharedPath
    {v d bits base ambient sourceRounds gates reports : ℕ} {π : Equiv.Perm (Fin (3*7^v))}
    {jobs : List PreparationTreeKind} {tapes keys : List Str} {front V : ClassicalVerifier}
    (R : FourRosterReplay v d bits base ambient sourceRounds gates reports π jobs tapes keys)
    (P : Prover) (pub : Transcript → Str) (x : Str) (representative disclosed : Transcript)
    (a : Path P (front.rounds x+1) (cvqcPrivate3_Cuts jobs d))
    (css : ∀ j : Fin (fourPreparationJobIndices jobs).length, AddSubgroup (Fin (originalRosterWidth jobs v j) → ZMod 2))
    (hPublic : ∀ u w : Transcript, u.length = w.length → pub u = pub w)
    (hLength : representative.length = disclosed.length) (hDisclosed : disclosed.length = front.rounds x+1)
    (hCSS : ∀ (j : Fin (fourPreparationJobIndices jobs).length) (y : Fin 3 → Fin (originalRosterWidth jobs v j) → ZMod 2),
      let u := originalRosterJobIndex jobs j
      preparationDistillationDecodedChecks jobs[u] (R.originalJobSecret u) (PreparationTreeKind.reportPerm v π) y ↔
        supportedCSSReport (css j) y)
    (hPass : (originalRosterReadPath P pub (front.rounds x+1) (V.msgBound x) representative a css).passes 0
      (cvqcPrivate3_Cuts jobs d) (fourOriginalRosterMeasuredEquiv (originalRosterWidth jobs v) R.originalRosterKeyTape.2)) :
    let tr := adaptiveResourceHistory P pub (front.rounds x+1) (cvqcPrivate3_Cuts jobs d) a disclosed
    ∀ i : Fin (rounds jobs d), R.literalVerdicts (front := front) (V := V) x tr i.val = true := by
  intro tr i
  have hEq := originalRosterReadPath_eq_of_length P pub pub (front.rounds x+1) (V.msgBound x)
    representative disclosed a css hLength hPublic
  rw [hEq] at hPass
  exact (R.originalRosterReadPath_passes (front := front) (Vfy := V) P pub x disclosed a css hCSS hDisclosed).mp
    hPass (Fin.cast (originalRosterCount jobs d) i)

end QSampVerif.HNTest.NativeMeasurement.FourRosterReplay

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolOriginalGraphJobBank


set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace QSampVerif.HNTest.NativeMeasurement.FourRosterReplay

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript
open scoped Classical

noncomputable section

variable {v depth bits base ambient sourceRounds gates reports : ℕ}
    {π : Equiv.Perm (Fin (3*7^v))} {jobs : List PreparationTreeKind} {tapes keys : List Str}
    (R : FourRosterReplay v depth bits base ambient sourceRounds gates reports π jobs tapes keys)

private abbrev cvqcPrivate4_Plans (v depth bits : ℕ) (π : Equiv.Perm (Fin (3*7^v))) (jobs : List PreparationTreeKind) (tapes : List Str) :=
  preparationRosterPlans v depth bits π jobs tapes

include R in
private theorem cvqcPrivate4_graphBankFits (j : Fin jobs.length) :
    ((jobs.take j.val).map fun k => k.copies depth).sum + jobs[j].copies depth ≤ (cvqcPrivate4_Plans v depth bits π jobs tapes).length := by
  let widths := jobs.map (fun k => k.copies depth)
  have hLen : (cvqcPrivate4_Plans v depth bits π jobs tapes).length = widths.sum := by
    have hGeo := congrArg List.length (preparationRosterPlans_geometry v depth bits π jobs tapes R.rows)
    change ((cvqcPrivate4_Plans v depth bits π jobs tapes).map MBQCCopyPlan.dimensions).length =
      (preparationGeometry v depth jobs).length at hGeo
    simpa only [List.length_map,preparationGeometry,List.length_flatMap,List.length_replicate,widths] using hGeo
  have hi : j.val < widths.length := by simpa only [widths,List.length_map] using j.isLt
  have hBound : (widths.take (j.val+1)).sum ≤ widths.sum := by
    conv_rhs => rw [← List.take_append_drop (j.val+1) widths]
    simp only [List.sum_append,Nat.le_add_right]
  rw [List.take_succ_eq_append_getElem hi,List.sum_append,List.sum_singleton] at hBound
  rw [hLen,List.map_take]
  change (widths.take j.val).sum + jobs[j.val].copies depth ≤ widths.sum
  simpa only [widths,List.getElem_map] using hBound

/-- Each job's original bank keeps its contiguous set of real/test
copy indices independently of the private selected subset. -/
def originalRosterJobCopyBank (j : Fin jobs.length) : Finset (Fin (cvqcPrivate4_Plans v depth bits π jobs tapes).length) :=
  let start := ((jobs.take j.val).map fun k => k.copies depth).sum
  Finset.univ.map
    { toFun := fun a : Fin (jobs[j].copies depth) =>
        ⟨start+a.val,(Nat.add_lt_add_left a.isLt start).trans_le (R.cvqcPrivate4_graphBankFits j)⟩
      inj' := fun a b e => Fin.ext (Nat.add_left_cancel (congrArg Fin.val e)) }

theorem originalRosterJobCopyBank_card (j : Fin jobs.length) :
    (R.originalRosterJobCopyBank j).card = 2*jobs[j].realCopies depth := by
  rw [originalRosterJobCopyBank,Finset.card_map]
  change (Finset.univ : Finset (Fin (jobs[j].copies depth))).card = _
  rw [Finset.card_univ,Fintype.card_fin]
  rfl

theorem originalRosterLeafCopy_mem_jobBank (j : Fin jobs.length) (l : Fin (jobs[j].realCopies depth)) :
    R.originalRosterLeafCopyEmbedding ⟨j,l⟩ ∈ R.originalRosterJobCopyBank j := by
  let L := R.originalRosterJobLeaves j
  let i := R.originalRosterSelectedIndex j l
  let a : Fin (jobs[j].copies depth) := ⟨L.selected[i],
    preparationRosterRevealRows_selected v depth bits π jobs tapes R.rows j L.selected[i] (List.getElem_mem i.isLt)⟩
  unfold originalRosterJobCopyBank
  apply Finset.mem_map.mpr
  refine ⟨a,Finset.mem_univ _,Fin.ext ?_⟩
  change ((jobs.take j.val).map fun k => k.copies depth).sum + a.val = L.first+L.selected[i]
  have hFirst : L.first = ((jobs.take j.val).map fun k => k.copies depth).sum :=
    preparationRevealCopyOffset_eq v depth bits π jobs tapes R.rows j.val
  rw [hFirst]

/-- The number of original selected leaves of one job requiring
arbitrary clear factors is bounded by its marked source copies plus
its detectable graph fault support. -/
theorem originalRosterSelectedFaultCount_le
    (j : Fin jobs.length) (changed : Finset (Fin (cvqcPrivate4_Plans v depth bits π jobs tapes).length))
    (q : ∀ k, NativeMeasuredWord (mbqcOriginalRosterGraphWidth (cvqcPrivate4_Plans v depth bits π jobs tapes) k) ×
      NativeMeasuredWord (mbqcOriginalRosterGraphWidth (cvqcPrivate4_Plans v depth bits π jobs tapes) k)) :
    let plans := cvqcPrivate4_Plans v depth bits π jobs tapes
    let flip := mbqcOriginalRosterSiteFlip plans q
    let bank := R.originalRosterJobCopyBank j
    let selected (l : Fin (jobs[j].realCopies depth)) := R.originalRosterLeafCopyEmbedding ⟨j,l⟩
    ((Finset.univ : Finset (Fin (jobs[j].realCopies depth))).filter
      (fun l => selected l ∈ changed ∨ ∃ k, flip (selected l) k = true)).card ≤
      (bank ∩ changed).card + (mbqcOriginalRosterDetectableSupport plans bank changed q).card := by
  intro plans flip bank selected
  let e : Fin (jobs[j].realCopies depth) ↪ Fin plans.length :=
    { toFun := selected
      inj' := fun a b h => by
        have he := R.originalRosterLeafCopyEmbedding.injective h
        change (⟨j,a⟩ : PreparationRosterLeaf depth jobs) = ⟨j,b⟩ at he
        exact Fin.ext (congrArg (fun x : PreparationRosterLeaf depth jobs => x.2.val) he) }
  exact mbqcOriginalSelectedFaultCount_le plans e bank changed q (R.originalRosterLeafCopy_mem_jobBank j)

end

end QSampVerif.HNTest.NativeMeasurement.FourRosterReplay

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolGraphOriginalFourFault


set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 10900

namespace QSampVerif.HNTest.NativeMeasurement.FourRosterReplay

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript
open scoped Classical

noncomputable section

variable {v d bits base ambient sourceRounds gates reports : ℕ}
    {π : Equiv.Perm (Fin (3*7^v))} {jobs : List PreparationTreeKind} {tapes keys : List Str}
    (R : FourRosterReplay v d bits base ambient sourceRounds gates reports π jobs tapes keys)

private abbrev cvqcPrivate5_Plans (v d bits : ℕ) (π : Equiv.Perm (Fin (3*7^v))) (jobs : List PreparationTreeKind) (tapes : List Str) :=
  preparationRosterPlans v d bits π jobs tapes
private abbrev cvqcPrivate5_FourJobs (jobs : List PreparationTreeKind) := Fin (fourPreparationJobIndices jobs).length

/-- Restrict the witnessed exceptional graph leaves to the original
Four leaf numbering of each non-CCZ job. -/
def originalRosterGraphFourFault {K : ℕ} (marks : Finset (Fin K))
    (q : ∀ j, NativeMeasuredWord (mbqcOriginalRosterGraphWidth (cvqcPrivate5_Plans v d bits π jobs tapes) j) ×
      NativeMeasuredWord (mbqcOriginalRosterGraphWidth (cvqcPrivate5_Plans v d bits π jobs tapes) j))
    (i : cvqcPrivate5_FourJobs jobs) (l : Fin (4^d)) : Bool :=
  decide (⟨originalRosterJobIndex jobs i,fourLeafIndex d i l⟩ ∈ R.originalRosterGraphRecordBad marks q)

/-- The witnessed number of exceptional inputs in the exact original
Four frontier is bounded by the charge budget of that compiled job. -/
theorem originalRosterGraphFourFault_card_le {K : ℕ} (marks : Finset (Fin K))
    (q : ∀ j, NativeMeasuredWord (mbqcOriginalRosterGraphWidth (cvqcPrivate5_Plans v d bits π jobs tapes) j) ×
      NativeMeasuredWord (mbqcOriginalRosterGraphWidth (cvqcPrivate5_Plans v d bits π jobs tapes) j))
    (i : cvqcPrivate5_FourJobs jobs) :
    let plans := cvqcPrivate5_Plans v d bits π jobs tapes
    let changed := mbqcTouchedCopies plans marks
    let j := originalRosterJobIndex jobs i
    let bank := R.originalRosterJobCopyBank j
    ((Finset.univ : Finset (Fin (4^d))).filter (fun l => R.originalRosterGraphFourFault marks q i l = true)).card ≤
      (bank ∩ changed).card + (mbqcOriginalRosterDetectableSupport plans bank changed q).card := by
  intro plans changed j bank
  let E := (fourLeafIndex d i).toEmbedding
  let bad := R.originalRosterGraphRecordBad marks q
  let fault := (Finset.univ : Finset (Fin (4^d))).filter (fun l => R.originalRosterGraphFourFault marks q i l = true)
  let target := (Finset.univ : Finset (Fin (jobs[j].realCopies d))).filter (fun l => ⟨j,l⟩ ∈ bad)
  have hMap : fault.map E ⊆ target := by
    intro a ha
    obtain ⟨l,hl,rfl⟩ := Finset.mem_map.mp ha
    have ht : R.originalRosterGraphFourFault marks q i l = true := (Finset.mem_filter.mp hl).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,of_decide_eq_true ht⟩
  exact (Finset.card_map E).symm.trans_le ((Finset.card_le_card hMap).trans
    (R.originalRosterGraphRecordBad_job_card_le marks q j bank (R.originalRosterLeafCopy_mem_jobBank j)))

/-- The same numbered Four inputs are the true normalized original code
columns off that witnessed exceptional set. -/
theorem originalRosterGraphFourFault_clean {K : ℕ} (marks : Finset (Fin K))
    (q : ∀ j, NativeMeasuredWord (mbqcOriginalRosterGraphWidth (cvqcPrivate5_Plans v d bits π jobs tapes) j) ×
      NativeMeasuredWord (mbqcOriginalRosterGraphWidth (cvqcPrivate5_Plans v d bits π jobs tapes) j))
    (columns : ∀ j : Fin jobs.length, Fin (jobs[j].realCopies d) → (Fin (jobs[j].resourceRows v) → ZMod 2) → ℂ)
    (hClean : ∀ a : PreparationRosterLeaf d jobs, a ∉ R.originalRosterGraphRecordBad marks q →
      ∃ z : ℂ, columns a.1 a.2 = z • jobs[a.1].plainResourceColumn v (R.originalJobSecret a.1) π) :
    ∀ (i : cvqcPrivate5_FourJobs jobs) (l : Fin (4^d)), R.originalRosterGraphFourFault marks q i l = false →
      let j := originalRosterJobIndex jobs i
      ∃ z : ℂ, columns j (fourLeafIndex d i l) = z • jobs[j].plainResourceColumn v ((secrets tapes).getD j.val false) π := by
  intro i l hf j
  have hNot : (⟨j,fourLeafIndex d i l⟩ : PreparationRosterLeaf d jobs) ∉ R.originalRosterGraphRecordBad marks q := by
    intro h
    exact Bool.false_ne_true (hf.symm.trans (decide_eq_true h))
  have hSecret : (secrets tapes).getD j.val false = R.originalJobSecret j := by
    have hPos : j.val < (secrets tapes).length := by
      rw [secrets,List.length_map,← R.rows]
      exact j.isLt
    exact List.getD_eq_getElem _ _ hPos
  rw [hSecret]
  exact hClean ⟨j,fourLeafIndex d i l⟩ hNot

end

end QSampVerif.HNTest.NativeMeasurement.FourRosterReplay

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolOriginalFourPassingPair


set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8000

namespace QSampVerif.HNTest.NativeMeasurement.FourRosterReplay

open QAlgorithms QAlgorithms.Complexity HonestSourceEval Distillation NativeFixedTranscript CCZInjection
open FourOriginalClearFrontier
open scoped Classical

private abbrev cvqcPrivate6_FourJobs (jobs : List PreparationTreeKind) := Fin (fourPreparationJobIndices jobs).length
private abbrev cvqcPrivate6_Cuts (jobs : List PreparationTreeKind) (d : ℕ) :=
  (fourPreparationJobIndices jobs).length*(fourTreeNodeOrder d).length

/-- A pair of passing public Four paths supplies exactly the two
strict original transcript verdicts required by a later readout
comparison. Each path retains its own earlier disclosure history. -/
theorem originalRosterReadout_eq_of_sharedPasses {A : Type*}
    {v d bits base ambient source source' gates reports : ℕ}
    {π π' : Equiv.Perm (Fin (3*7^v))} {jobs : List PreparationTreeKind} {tapes tapes' keys keys' : List Str}
    {front V : ClassicalVerifier}
    (L : FourRosterReplay v d bits base ambient source gates reports π jobs tapes keys)
    (R : FourRosterReplay v d bits base ambient source' gates reports π' jobs tapes' keys')
    (P : Prover) (x : Str) (pub : Transcript → Str) (representative left right : Transcript)
    (path : Path P (front.rounds x+1) (cvqcPrivate6_Cuts jobs d))
    (css : ∀ j : cvqcPrivate6_FourJobs jobs, AddSubgroup (Fin (originalRosterWidth jobs v j) → ZMod 2))
    (readL readR : Transcript → A)
    (hPublic : ∀ u w : Transcript, u.length = w.length → pub u = pub w)
    (hRepresentative : representative.length = front.rounds x+1)
    (hLeft : left.length = front.rounds x+1) (hRight : right.length = front.rounds x+1)
    (hCSSL : ∀ (j : cvqcPrivate6_FourJobs jobs) (y : Fin 3 → Fin (originalRosterWidth jobs v j) → ZMod 2),
      let u := originalRosterJobIndex jobs j
      preparationDistillationDecodedChecks jobs[u] (L.originalJobSecret u) (PreparationTreeKind.reportPerm v π) y ↔
        supportedCSSReport (css j) y)
    (hCSSR : ∀ (j : cvqcPrivate6_FourJobs jobs) (y : Fin 3 → Fin (originalRosterWidth jobs v j) → ZMod 2),
      let u := originalRosterJobIndex jobs j
      preparationDistillationDecodedChecks jobs[u] (R.originalJobSecret u) (PreparationTreeKind.reportPerm v π') y ↔
        supportedCSSReport (css j) y) :
    let start := front.rounds x+1
    let N := cvqcPrivate6_Cuts jobs d
    let q := originalRosterReadPath P pub start (V.msgBound x) representative path css
    q.passes 0 N (fourOriginalRosterMeasuredEquiv (originalRosterWidth jobs v) L.originalRosterKeyTape.2) →
    q.passes 0 N (fourOriginalRosterMeasuredEquiv (originalRosterWidth jobs v) R.originalRosterKeyTape.2) →
    (∀ l r : Transcript, left <+: l → right <+: r → l.length = start+N → r.length = start+N →
      (∀ i : Fin (rounds jobs d), L.literalVerdicts (front := front) (V := V) x l i.val = true) →
      (∀ i : Fin (rounds jobs d), R.literalVerdicts (front := front) (V := V) x r i.val = true) →
      readL l = readR r) →
    readL (adaptiveResourceHistory P pub start N path left) = readR (adaptiveResourceHistory P pub start N path right) := by
  intro start N q hPassL hPassR hRead
  let l := adaptiveResourceHistory P pub start N path left
  let r := adaptiveResourceHistory P pub start N path right
  have hLengthL : l.length = start+N := by simp only [l,adaptiveResourceHistory_length,hLeft,start]
  have hLengthR : r.length = start+N := by simp only [r,adaptiveResourceHistory_length,hRight,start]
  have hValidL := L.originalRosterLiteralVerdicts_of_sharedPath (front := front) (V := V)
    P pub x representative left path css hPublic (hRepresentative.trans hLeft.symm) hLeft hCSSL hPassL
  have hValidR := R.originalRosterLiteralVerdicts_of_sharedPath (front := front) (V := V)
    P pub x representative right path css hPublic (hRepresentative.trans hRight.symm) hRight hCSSR hPassR
  exact hRead l r (List.prefix_append _ _) (List.prefix_append _ _) hLengthL hLengthR hValidL hValidR

end QSampVerif.HNTest.NativeMeasurement.FourRosterReplay

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolOriginalRankedJobSupport


set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option maxRecDepth 12000

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript
open scoped Classical

noncomputable section

/-- The number of copies in an actual roster prefix is the original
sum of its job widths, independently of the decoded private run words. -/
theorem preparationRosterPlans_copyCount (v depth bits : ℕ) (π : Equiv.Perm (Fin (3*7^v)))
    (jobs : List PreparationTreeKind) (tapes : List Str) (hLen : jobs.length = tapes.length) :
    (preparationRosterPlans v depth bits π jobs tapes).length = (jobs.map fun k => k.copies depth).sum := by
  have h := congrArg List.length (preparationRosterPlans_geometry v depth bits π jobs tapes hLen)
  simpa only [List.length_map,preparationGeometry,List.length_flatMap,List.length_replicate] using h

namespace FourRosterReplay

variable {v depth bits base ambient sourceRounds gates reports : ℕ}
    {π : Equiv.Perm (Fin (3*7^v))} {jobs : List PreparationTreeKind} {tapes keys : List Str}
    (R : FourRosterReplay v depth bits base ambient sourceRounds gates reports π jobs tapes keys)

private abbrev cvqcPrivate7_literalPlans (v depth bits : ℕ) (π : Equiv.Perm (Fin (3*7^v)))
    (jobs : List PreparationTreeKind) (tapes : List Str) := preparationRosterPlans v depth bits π jobs tapes

/-- The abstract ranked run's detectable support counts the same
copies as the original accepted roster's literal job bank. -/
theorem originalRankedPreparationDetectedSupport_literal {K : ℕ} (j : Fin jobs.length)
    (before after : List MBQCCopyPlan) (order : Bool)
    (rank : Equiv.Perm (Fin (jobs[j].copies depth))) (colors : Qubits (jobs[j].copies depth))
    (hBefore : before.length = ((jobs.take j.val).map fun k => k.copies depth).sum)
    (marks : Finset (Fin K)) :
    let p := cvqcPrivate7_literalPlans v depth bits π jobs tapes
    let q := originalRankedPreparationPlans jobs[j] v depth bits π before after order rank colors
    ∀ (h : p.map MBQCCopyPlan.dimensions = q.map MBQCCopyPlan.dimensions)
      (pauli : ∀ k, NativeMeasuredWord (mbqcOriginalRosterGraphWidth p k) × NativeMeasuredWord (mbqcOriginalRosterGraphWidth p k)),
    let addr := originalRankedPreparationCopy jobs[j] v depth bits π before after order rank colors
    (mbqcOriginalRosterDetectableSupport p (R.originalRosterJobCopyBank j) (mbqcTouchedCopies p marks) pauli).card =
      (originalRankedPreparationDetectedSupport q addr marks (mbqcOriginalRosterGeometryPauli h pauli)).card := by
  intro p q h pauli addr
  let E := mbqcOriginalRosterGeometryCopies h
  let e := E.toEmbedding
  let actual := R.originalRosterJobCopyBank j
  have hBank : actual.map e = Finset.univ.map addr := by
    have hI := show ∀ i : Fin (jobs[j].copies depth), (addr i).val =
        ((jobs.take j.val).map fun k => k.copies depth).sum+i.val from fun i => by
      change before.length + i.val = _
      rw [hBefore]
    ext z
    constructor
    · rintro hz
      obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hz
      obtain ⟨a,_,ha⟩ := Finset.mem_map.mp hi
      refine Finset.mem_map.mpr ⟨a,Finset.mem_univ _,Fin.ext ?_⟩
      change (addr a).val = i.val
      exact (hI a).trans (congrArg Fin.val ha)
    · rintro hz
      obtain ⟨a,_,rfl⟩ := Finset.mem_map.mp hz
      let i : Fin p.length := E.symm (addr a)
      refine Finset.mem_map.mpr ⟨i,Finset.mem_map.mpr ⟨a,Finset.mem_univ _,Fin.ext ?_⟩,E.apply_symm_apply _⟩
      have hi : i.val = (addr a).val := by
        have hValue := congrArg Fin.val (E.apply_symm_apply (addr a))
        exact hValue
      exact (hI a).symm.trans hi.symm
  have hTouch : (mbqcTouchedCopies p marks).map e = mbqcTouchedCopies q marks := by
    ext z
    obtain ⟨i,rfl⟩ := E.surjective z
    have hi : E i ∈ (mbqcTouchedCopies p marks).map e ↔ i ∈ mbqcTouchedCopies p marks := by
      constructor
      · intro hs
        obtain ⟨x,hx,hEq⟩ := Finset.mem_map.mp hs
        exact (E.injective hEq) ▸ hx
      · intro hs
        exact Finset.mem_map.mpr ⟨i,hs,rfl⟩
    exact hi.trans (mbqcTouchedCopies_geometry h marks i).symm
  have hSupport := congrArg Finset.card (mbqcOriginalRosterDetectableSupport_geometry h actual
    (mbqcTouchedCopies p marks) pauli)
  change ((mbqcOriginalRosterDetectableSupport p actual (mbqcTouchedCopies p marks) pauli).map e).card =
    (mbqcOriginalRosterDetectableSupport q (actual.map e) ((mbqcTouchedCopies p marks).map e)
      (mbqcOriginalRosterGeometryPauli h pauli)).card at hSupport
  rw [Finset.card_map,hBank,hTouch] at hSupport
  exact hSupport.trans (originalRankedPreparationDetectedSupport_card q addr marks
    (mbqcOriginalRosterGeometryPauli h pauli)).symm

end FourRosterReplay

end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolRetainedFourLeafWords


set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 9700

namespace QSampVerif.HNTest.NativeMeasurement.FourRosterReplay

open QAlgorithms.Complexity HonestSourceEval Distillation

variable {v depth bits base ambient sourceRounds gates reports lam : ℕ} {C : TargetCircuit}
variable {π : Equiv.Perm (Fin (3*7^v))} {tapes keys : List Str}
variable (F : FourRosterReplay v depth bits base ambient sourceRounds gates reports π
  (protocolPreparationJobs lam C) tapes keys)

/-- At height zero the original replay exposes exactly the selected
graph leaf's terminal pad, at the same job and copy ordinal. -/
theorem targetOriginalRetainedPreparationWord_leaf
    (j : Fin (protocolPreparationJobs lam C).length) (first : ℕ) :
    F.targetAcceptedLayout.originalRetainedPreparationWord j first 0 = F.originalLeafPads j first := by
  unfold TargetAcceptedLayout.originalRetainedPreparationWord
  rw [distillationReplayKey_leaf]
  rfl

/-- All selected CCZ leaf words and the Four survivor words identify the
retained bank of the original physical prepared roster. -/
theorem retainedFourBankEq_of_leafWords
    {bits' base' sourceRounds' : ℕ} {π' : Equiv.Perm (Fin (3*7^v))} {tapes' keys' : List Str}
    (G : FourRosterReplay v depth bits' base' ambient sourceRounds' gates reports π'
      (protocolPreparationJobs lam C) tapes' keys')
    (hPlace : F.originalWirePlacement = G.originalWirePlacement) (hPerm : π = π')
    (hLeaf : ∀ j : Fin (protocolPreparationJobs lam C).length, (protocolPreparationJobs lam C)[j] = .ccz →
      ∀ i : Fin ((protocolPreparationJobs lam C)[j].realCopies depth),
        F.originalLeafPads j i.val = G.originalLeafPads j i.val)
    (hFour : F.originalRosterKeyTape.1 = G.originalRosterKeyTape.1) :
    (F.targetAcceptedLayout (lam := lam) (C := C)).RetainedFourBankEq G.targetAcceptedLayout := by
  refine ⟨hPlace,hPerm,?_,?_⟩
  · intro j hj first hFirst
    rw [F.targetOriginalRetainedPreparationWord_leaf j first,G.targetOriginalRetainedPreparationWord_leaf j first]
    exact hLeaf j hj ⟨first,hFirst⟩
  · intro j hj
    obtain ⟨i,hi⟩ := (originalRosterJobEquiv (protocolPreparationJobs lam C)).surjective ⟨j,hj⟩
    have hIndex : originalRosterJobIndex (protocolPreparationJobs lam C) i = j := congrArg Subtype.val hi
    subst j
    have hLeft : F.targetAcceptedLayout.originalRetainedPreparationWord _ 0 depth = F.originalRosterKeyTape.1 i :=
      (F.originalRosterKeyTape_kept i).symm
    have hRight : G.targetAcceptedLayout.originalRetainedPreparationWord _ 0 depth = G.originalRosterKeyTape.1 i :=
      (G.originalRosterKeyTape_kept i).symm
    exact hLeft.trans ((congrFun hFour i).trans hRight.symm)

end QSampVerif.HNTest.NativeMeasurement.FourRosterReplay

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolGraphOriginalFourPadInput


set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000

namespace QSampVerif.HNTest.NativeMeasurement.FourRosterReplay

open QAlgorithms QAlgorithms.Complexity Distillation TrapCode
open FourOriginalClearFrontier
open scoped Classical Matrix

noncomputable section

attribute [local irreducible] originalRosterSelectedGraphSplit originalRosterSelectedGraphPadSplit originalRosterLeafPads

private abbrev cvqcPrivate9_FourJobs (jobs : List PreparationTreeKind) := Fin (fourPreparationJobIndices jobs).length
private abbrev cvqcPrivate9_Leaves (d : ℕ) (jobs : List PreparationTreeKind) := PreparationRosterLeaf d jobs
private abbrev cvqcPrivate9_Rows (v d : ℕ) (jobs : List PreparationTreeKind) :=
  Σ a : cvqcPrivate9_Leaves d jobs, Fin (jobs[a.1].resourceRows v)
private abbrev cvqcPrivate9_Word (n : ℕ) := Fin n → ZMod 2
private abbrev cvqcPrivate9_Key (n : ℕ) := cvqcPrivate9_Word n × cvqcPrivate9_Word n
private abbrev cvqcPrivate9_Letter := ZMod 2 × ZMod 2

variable {v d bits base ambient sourceRounds gates reports : ℕ}
    {π : Equiv.Perm (Fin (3*7^v))} {jobs : List PreparationTreeKind} {tapes keys : List Str}
    (R : FourRosterReplay v d bits base ambient sourceRounds gates reports π jobs tapes keys)

/-- The exact selected terminal Pauli product on the original graph
enters the mixed-width Four fold with every CCZ leaf retained, under
one rectangular ciphertext operator. -/
theorem originalRosterSelectedGraphPadInput
    (V : ∀ i : cvqcPrivate9_FourJobs jobs, AddSubgroup (cvqcPrivate9_Word (originalRosterWidth jobs v i))) (s : cvqcPrivate9_FourJobs jobs → ℂ)
    (p : cvqcPrivate9_Rows v d jobs → cvqcPrivate9_Letter)
    (columns : ∀ j : Fin jobs.length, Fin (jobs[j].realCopies d) → cvqcPrivate9_Word (jobs[j].resourceRows v) → ℂ)
    {S O : Type*} [Fintype S] [DecidableEq S] (η : S → ℂ) (aux : Matrix S S ℂ)
    (G : Matrix O ((cvqcPrivate9_Rows v d jobs → Bool) × S) ℂ) :
    let width := originalRosterWidth jobs v
    let pattern (i : cvqcPrivate9_FourJobs jobs) := jobs[originalRosterJobIndex jobs i].distillationOrientation v
    let E := originalRosterSelectedGraphSplit v d jobs S
    let padded := originalRosterGraphPaddedColumns p columns
    ∀ (F : FourOriginalRosterClear d width pattern V s 0),
    (∀ i l, (F i).columns l = columns (originalRosterJobIndex jobs i) (fourLeafIndex d i l.val)) →
    (originalRosterSelectedGraphPadSplit v d jobs p).1 = R.originalRosterLeafPads →
    G *ᵥ (mbqcOriginalTerminalBankPauli p aux *ᵥ originalRosterGraphColumnVector columns η) =
      G.submatrix id E.symm *ᵥ F.padded (fun i l => R.originalRosterLeafPads i l.val)
        (originalRosterCCZGraphComplement padded (aux *ᵥ η)) := by
  intro width pattern E padded F hColumns hKeys
  have hPadded : ∀ i l, wordPadMatrix (R.originalRosterLeafPads i l.val) *ᵥ (F i).columns l =
      padded (originalRosterJobIndex jobs i) (fourLeafIndex d i l.val) := by
    intro i l
    have hKey := congrFun (congrFun hKeys i) l.val
    exact congrArg₂ (fun (k : cvqcPrivate9_Key (width i)) (u : cvqcPrivate9_Word (width i) → ℂ) => wordPadMatrix k *ᵥ u)
      (hKey.symm.trans (originalRosterSelectedGraphPadSplit_leaf p i l.val)) (hColumns i l)
  have hRewrite := congrArg (fun u : ((cvqcPrivate9_Rows v d jobs → Bool) × S) → ℂ => G *ᵥ u)
    (originalRosterGraphColumnVector_pad (v := v) (d := d) (jobs := jobs) (S := S) p aux columns η)
  have hFour := R.originalRosterSelectedGraphSplit_cipher V s padded (aux *ᵥ η) G F hPadded
  exact hRewrite.trans hFour

end

end QSampVerif.HNTest.NativeMeasurement.FourRosterReplay

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolGraphOriginalFourReference


set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 11000

namespace QSampVerif.HNTest.NativeMeasurement.FourRosterReplay

open QAlgorithms QAlgorithms.Complexity Distillation NativeFixedTranscript CCZInjection
open FourOriginalClearFrontier
open scoped Classical Matrix Kronecker

noncomputable section

private abbrev cvqcPrivate10_Rows (v d : ℕ) (jobs : List PreparationTreeKind) :=
  Σ a : PreparationRosterLeaf d jobs, Fin (jobs[a.1].resourceRows v)
private abbrev cvqcPrivate10_CCZRows (v d : ℕ) (jobs : List PreparationTreeKind) :=
  {a : cvqcPrivate10_Rows v d jobs // ¬jobs[a.1.1] ≠ .ccz}

variable {v d : ℕ} {jobs : List PreparationTreeKind}

/-- The exact selected graph reference mass is the same after splitting
into the Four chart, unopened CCZ words and original spectator. -/
theorem originalRosterSelectedGraphSplit_refMass {S O : Type*} [Fintype S] [Fintype O]
    (Ω : Matrix S S ℂ) (G : Matrix O ((cvqcPrivate10_Rows v d jobs → Bool) × S) ℂ) :
    let Q := FourOriginalRosterWords d (originalRosterWidth jobs v) 0
    let B := cvqcPrivate10_CCZRows v d jobs → Bool
    let E := originalRosterSelectedGraphSplit v d jobs S
    refMass (liveReference Q (liveReference B Ω)) (G.submatrix id E.symm) =
      refMass (liveReference (cvqcPrivate10_Rows v d jobs → Bool) Ω) G := by
  intro Q B E
  let e : (cvqcPrivate10_Rows v d jobs → Bool) ≃ Q × B :=
    let split := Equiv.piEquivPiSubtypeProd (fun a : cvqcPrivate10_Rows v d jobs => jobs[a.1.1] ≠ .ccz) (fun _ => Bool)
    let words := (Equiv.arrowCongr (originalRosterFourGraphRows v d jobs).symm (Equiv.refl Bool)).trans (fourRosterLeafWords jobs v d)
    split.trans (words.prodCongr (Equiv.refl _))
  rw [refMass_reindex_columns,Equiv.symm_symm]
  exact congrArg (fun X => refMass X G) (mbqcLiveReference_regroup e Ω)

private theorem cvqcPrivate10_graphTerminalSpectator_reference_average {I Q S O : Type*}
    [Fintype I] [DecidableEq I] [Fintype Q] [DecidableEq Q] [Fintype S] [DecidableEq S] [Fintype O]
    (u : (I → Bool) → ℂ) (η : S → ℂ) (K : Matrix O (Q × ((I → Bool) × S)) ℂ) :
    let ψ (z : (I → Bool) × S) := u z.1 * η z.2
    let P (p : I → ZMod 2 × ZMod 2) := mbqcTerminalRowPad p ⊗ₖ (1 : Matrix S S ℂ)
    (Fintype.card (I → ZMod 2 × ZMod 2) : ℝ)⁻¹ * (∑ p : I → ZMod 2 × ZMod 2,
      refMass (liveReference Q (amplitudeDensity (P p *ᵥ ψ))) K) =
        bornWeight u * refMass (liveReference Q (liveReference (I → Bool) (amplitudeDensity η))) K := by
  intro ψ P
  let mixed := ((Fintype.card Q : ℂ)⁻¹) • (1 : Matrix Q Q ℂ)
  let Φ : Matrix ((I → Bool) × S) ((I → Bool) × S) ℂ →ₗ[ℂ]
      Matrix (Q × ((I → Bool) × S)) (Q × ((I → Bool) × S)) ℂ :=
    Matrix.kroneckerBilinear (R := ℂ) (α := ℂ) mixed
  let twirl (eq : DecidableEq I) : Prop :=
    letI : DecidableEq I := eq
    (Fintype.card (I → ZMod 2 × ZMod 2) : ℂ)⁻¹ •
      (∑ p : I → ZMod 2 × ZMod 2,
        P p * amplitudeDensity ψ * (P p)ᴴ) =
        (bornWeight u : ℂ) • nativeMeasuredUniformReference (amplitudeDensity η)
  have hClassical : twirl (Classical.decEq I) := mbqcTerminalRowPad_product_twirl u η
  have hChoice : Classical.decEq I = (inferInstance : DecidableEq I) := Subsingleton.elim _ _
  have hTwirl : (Fintype.card (I → ZMod 2 × ZMod 2) : ℂ)⁻¹ •
      (∑ p : I → ZMod 2 × ZMod 2, P p * amplitudeDensity ψ * (P p)ᴴ) =
        (bornWeight u : ℂ) • nativeMeasuredUniformReference (amplitudeDensity η) :=
    (congrArg twirl hChoice).mp hClassical
  have h := congrArg Φ hTwirl
  simp only [map_smul,map_sum] at h
  have hRef : nativeMeasuredUniformReference (A := I → Bool) (amplitudeDensity η) =
      liveReference (I → Bool) (amplitudeDensity η) := by
    ext ⟨x,s⟩ ⟨y,t⟩
    by_cases he : x = y <;> simp only [nativeMeasuredUniformReference,liveReference,
      Matrix.kronecker_apply,Matrix.smul_apply,Matrix.one_apply,he,if_true,if_false]
  have hK := congrArg (fun X => refMass X K) h
  have hCast : (Fintype.card (I → ZMod 2 × ZMod 2) : ℂ)⁻¹ =
      (((Fintype.card (I → ZMod 2 × ZMod 2) : ℝ)⁻¹ : ℝ) : ℂ) := by
    simp only [Complex.ofReal_inv,Complex.ofReal_natCast]
  rw [hCast,refMass_realScale,refMass_sum,refMass_realScale,hRef] at hK
  have hDyad (p : I → ZMod 2 × ZMod 2) : P p * amplitudeDensity ψ * (P p)ᴴ = amplitudeDensity (P p *ᵥ ψ) :=
    physicalConjugation_dyad (P p) ψ ψ
  simp only [hDyad] at hK
  exact hK

/-- Averaging the original CCZ pads preserves an independent mixed
register and the same spectator reference. -/
alias originalCCZPad_spectatorReference_average := cvqcPrivate10_graphTerminalSpectator_reference_average

/-- Averaging the retained original CCZ pads produces exactly the
selected graph reference mass, while the Four live register stays
maximally mixed and the same arbitrary spectator remains in place. -/
theorem originalRosterSelectedGraphSplit_refMass_cczAverage {S O : Type*} [Fintype S] [DecidableEq S] [Fintype O]
    (u : (cvqcPrivate10_CCZRows v d jobs → Bool) → ℂ) (η : S → ℂ) (G : Matrix O ((cvqcPrivate10_Rows v d jobs → Bool) × S) ℂ) :
    let Q := FourOriginalRosterWords d (originalRosterWidth jobs v) 0
    let B := cvqcPrivate10_CCZRows v d jobs → Bool
    let Pads := cvqcPrivate10_CCZRows v d jobs → ZMod 2 × ZMod 2
    let E := originalRosterSelectedGraphSplit v d jobs S
    let ψ (z : B × S) := u z.1 * η z.2
    let keep (p : Pads) := (mbqcTerminalRowPad p ⊗ₖ (1 : Matrix S S ℂ)) *ᵥ ψ
    (Fintype.card Pads : ℝ)⁻¹ * (∑ p : Pads,
      refMass (liveReference Q (amplitudeDensity (keep p))) (G.submatrix id E.symm)) =
        bornWeight u * refMass (liveReference (cvqcPrivate10_Rows v d jobs → Bool) (amplitudeDensity η)) G := by
  intro Q B Pads E ψ keep
  have hMass := cvqcPrivate10_graphTerminalSpectator_reference_average (I := cvqcPrivate10_CCZRows v d jobs) (Q := Q) (S := S) (O := O)
    u η (G.submatrix id E.symm)
  have hReindex := originalRosterSelectedGraphSplit_refMass (v := v) (d := d) (jobs := jobs) (S := S) (O := O)
    (amplitudeDensity η) G
  exact hMass.trans (congrArg (fun m => bornWeight u * m) hReindex)

end

end QSampVerif.HNTest.NativeMeasurement.FourRosterReplay

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolGraphOriginalFourierArm


set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 13100

namespace QSampVerif.HNTest.NativeMeasurement.FourRosterReplay

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript Distillation CCZInjection TrapCode PauliBinary
open scoped Classical Matrix

noncomputable section

private abbrev cvqcPrivate11_W := NativeMeasuredWord
private abbrev cvqcPrivate11_I (plans : List MBQCCopyPlan) := Fin plans.length
private abbrev cvqcPrivate11_Rows (plans : List MBQCCopyPlan) := Σ i : cvqcPrivate11_I plans, Fin plans[i].shape.rows
private abbrev cvqcPrivate11_Leaves (d : ℕ) (jobs : List PreparationTreeKind) := PreparationRosterLeaf d jobs
private abbrev cvqcPrivate11_Drop {A I : Type*} (e : A ↪ I) := {i : I // i ∉ Set.range e}

variable {v d bits base ambient sourceRounds gates reports : ℕ}
    {π : Equiv.Perm (Fin (3*7^v))} {jobs : List PreparationTreeKind} {tapes keys : List Str}
    (R : FourRosterReplay v d bits base ambient sourceRounds gates reports π jobs tapes keys)

private abbrev cvqcPrivate11_Plans (v d bits : ℕ) (π : Equiv.Perm (Fin (3*7^v))) (jobs : List PreparationTreeKind) (tapes : List Str) :=
  preparationRosterPlans v d bits π jobs tapes

/-- One surviving Fourier arm yields the exact original selected
resource columns. Its exception set uses the actual marked source
slots and the measured physical Pauli word on this graph. -/
theorem originalRosterGraphFourierTerminalArm {n K e z : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (hv : 1 ≤ v) (fit : mbqcPlanVertices (cvqcPrivate11_Plans v d bits π jobs tapes) ≤ K) (marks : Finset (Fin K)) :
    let plans := cvqcPrivate11_Plans v d bits π jobs tapes
    ∀ (eq : Fin e ↪ (Σ i : cvqcPrivate11_I plans, MBQCOriginalRosterVertex plans 0 i))
      (co : Fin z ↪ (Σ i : cvqcPrivate11_I plans, MBQCOriginalRosterVertex plans 0 i)),
    (∀ j, let a := eq j; mbqcCopySourceSlot plans fit a.1 a.2.val.1 a.2.val.2 ∈ marks) →
    (∀ j, let a := co j; mbqcCopySourceSlot plans fit a.1 a.2.val.1 a.2.val.2 ∈ marks) →
    ∀ (X : ((Fin e → ZMod 8) × (Fin z → ZMod 2)) → Matrix (Qubits n) (MBQCOriginalRosterBasis plans S 0) ℂ)
      (frequency : (Fin e → ZMod 8) × (Fin z → ZMod 2))
      (η : S → ℂ) (hCols : ∀ i : cvqcPrivate11_I plans, 0 < plans[i].shape.columns)
      (cap : ℕ) (step : ℕ → RoundStep n) (raw : ∀ j, Qubits (step j).outW.length)
      (q : ∀ j, cvqcPrivate11_W (mbqcOriginalRosterGraphWidth plans j) × cvqcPrivate11_W (mbqcOriginalRosterGraphWidth plans j)),
    let mode (i : cvqcPrivate11_I plans) := plans[i].choice.mode
    let D := mbqcOriginalRosterCuts plans S cap mode step
    let m j := (D j).width
    let accept j := (D j).accept
    let count := mbqcPlanEdgeRounds plans
    let label := mbqcOriginalRosterPublicPauliLift (S := S) plans cap mode step q
    let tape := MBQCOriginalCopyChoices.padTape label 0 count
    let input := mbqcOriginalRosterClearProduct (mbqcOriginalGraphModeInput plans) η
    let start := mbqcOriginalRosterSourceFourierSide eq co X input frequency
    let finish := physicalReadPathEnd 0 count
    let hEnd : mbqcPlanEdgeRounds plans ≤ finish := by simp only [finish,physicalReadPathEnd_eq_add,Nat.zero_add,count,le_refl]
    let E := mbqcOriginalRosterTerminalFlatEquiv plans S hEnd hCols
    let F := mbqcOriginalRosterTerminalFlatCharacters plans hEnd hCols
    ∀ (angle : ∀ j, (D j).Angle) (chain : MBQCOriginalCopyChoices (fun _ => Bool) 0 count)
      (record : NativeFramedOutcomes m accept 0 count),
    let out := nativeOriginalCoherentSidePath m accept
      (mbqcOriginalRosterCoherentAdvance plans cap mode step raw angle) 0 count tape record chain start
    let bad := R.originalRosterGraphRecordBad marks q
    out.clear = 0 ∨
      ∃ factor : ∀ i : cvqcPrivate11_I plans, (Fin plans[i].shape.rows → Bool) → ℂ,
        mbqcOriginalTerminalCharacterGauge (F out.charge) *ᵥ (out.clear ∘ E.symm) =
          (fun p : (cvqcPrivate11_Rows plans → Bool) × S => (∏ i, factor i (fun a => p.1 ⟨i,a⟩)) * η p.2) ∧
        ∀ (discarded : cvqcPrivate11_Drop R.originalRosterTerminalByLeaf → Bool) (a : cvqcPrivate11_Leaves d jobs), a ∉ bad →
          ∃ c : ℂ, R.originalRosterGraphRecordColumns factor discarded a.1 a.2 =
            c • jobs[a.1].plainResourceColumn v (R.originalJobSecret a.1) π := by
  intro plans eq co hEq hCo X frequency η hCols cap step raw q mode D m accept count label tape input start finish
    hEnd E F angle chain record out bad
  have h := mbqcOriginalRosterFourierTerminalProduct plans fit marks eq co hEq hCo X frequency η hCols
    cap step raw q angle chain record
  rcases h with hZero | ⟨decoded,factor,hProduct,hGood⟩
  · exact Or.inl hZero
  let α (i : cvqcPrivate11_I plans) (r c : ℕ) := plans[i].angles.getD (c*plans[i].shape.rows+r) 0
  let T := mbqcOriginalRosterRealRecords_ofTrace plans cap mode step hCols α
    (fun i => MBQCRecordedCopy.plusRows plans[i].shape.rows) label decoded
  refine Or.inr ⟨factor,hProduct,fun discarded a ha => ?_⟩
  let i := R.originalRosterLeafCopyEmbedding a
  have hReal : plans[i].shape.trapColor = none :=
    congrArg (fun p : MBQCCopyPlan => p.shape.trapColor) (R.originalRosterLeafCopy_plan a)
  have hSource : i ∉ mbqcTouchedCopies plans marks := by
    intro hi
    exact ha (Finset.mem_filter.mpr ⟨Finset.mem_univ a,Or.inl hi⟩)
  have hPauli (j : Fin plans[i].shape.rows × Fin (plans[i].shape.columns-1)) :
      mbqcOriginalRosterSiteFlip plans q i j = false := by
    apply Bool.eq_false_of_not_eq_true
    intro hj
    exact ha (Finset.mem_filter.mpr ⟨Finset.mem_univ a,Or.inr ⟨j,hj⟩⟩)
  obtain ⟨hFlip,hColumn⟩ := hGood i ⟨hReal,hSource,hPauli⟩
  exact R.originalRosterGraphRecordColumns_clean hv hEnd T factor discarded a rfl hFlip rfl hColumn

end

end QSampVerif.HNTest.NativeMeasurement.FourRosterReplay

end


