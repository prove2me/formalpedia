-- Prove2me | Definitions.hex_ba.hex_0f.Def_CVQC_Protocol_e311dedc00
-- name    : CVQC_Protocol_e311dedc00
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T20:21:37.683348+00:00
-- url     : https://prove2.me/theorems/ba0f8632-5c36-5274-b397-7aa07c9d3c46
-- title:
--   Original Preparation Terminal Chart
-- statement:
--   - **Original Preparation Terminal Chart.** The original last-column word of each copy, in its actual native row order, beside all previous ciphertext and the external reference.
--   - **Prepared Roster Selection.** Every original CCZ leaf and exactly the surviving root of each four-ary job is usable after the native Four and decoration stages.
--   - **Prepared Binary Resource.** Split a flattened binary mask into its original authenticated logical block rows.
--   - **Source Suffix.** Commands and accepted output after the original source clock factor through the grouped attempt log and later private tape.
--
--   The corresponding formal source files are [Lem_QSampVerif_ProtocolOriginalPreparationTerminalChart](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolOriginalPreparationTerminalChart.lean), [Lem_QSampVerif_ProtocolPreparedRosterSelection](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolPreparedRosterSelection.lean), [Lem_QSampVerif_ProtocolPreparedBinaryResource](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolPreparedBinaryResource.lean), [Lem_QSampVerif_ProtocolNativeSourceSuffix](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativeSourceSuffix.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolOriginalPreparationTerminalChart.lean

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

import Definitions.hex_f6.hex_2e.Def_CVQC_GraphState_83fd7a69f3
import Definitions.hex_98.hex_7f.Def_CVQC_FourState_71e8c8eced
import Definitions.hex_6f.hex_84.Def_CVQC_QuantumCircuits_17325b4176
import Definitions.hex_88.hex_a9.Def_CVQC_Protocol_cea349c3b0
import Definitions.hex_b5.hex_45.Def_CVQC_Cryptography_ac11a7d919
import Definitions.hex_1b.hex_e3.Def_CVQC_Protocol_442e379f74
import Definitions.hex_9c.hex_64.Def_CVQC_Protocol_7e414d61f9
import Definitions.hex_a4.hex_28.Def_CVQC_TargetCircuit_84803dd432
import Definitions.hex_e7.hex_23.Def_CVQC_QuantumCircuits_02429dc8ba


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolOriginalPreparationTerminalChart


set_option autoImplicit false
set_option maxHeartbeats 3900000
set_option maxRecDepth 9300

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript
open scoped Classical

/-- The original last-column word of each copy, in its actual native row
order, beside all previous ciphertext and the external reference. -/
abbrev MBQCOriginalTerminalBasis (plans : List MBQCCopyPlan) (S : Type*) :=
  (∀ j : Fin plans.length, Fin plans[j].shape.rows → Bool) × S

/-- The exact retained native vertices of a completed graph copy, in
its original physical row order. -/
noncomputable def mbqcOriginalRosterTerminalVertex (plans : List MBQCCopyPlan) {k : ℕ}
    (hk : mbqcPlanEdgeRounds plans ≤ k) (j : Fin plans.length) (hCols : 0 < plans[j].shape.columns) :
    MBQCOriginalLiveVertex plans[j].shape.rows plans[j].shape.columns
      ((brickworkEdges plans[j].shape.rows plans[j].shape.columns).take (mbqcOriginalCopyProgress plans k j)) ≃
        Fin plans[j].shape.rows :=
  let q := plans[j]
  let edges := brickworkEdges q.shape.rows q.shape.columns
  let eq := (congrArg edges.take (mbqcOriginalCopyProgress_terminal plans hk j)).trans (List.take_length (l := edges))
  (Equiv.cast (congrArg (MBQCOriginalLiveVertex q.shape.rows q.shape.columns) eq)).trans
    (mbqcOriginalLive_terminal q.shape.rows q.shape.columns hCols)

/-- The native live roster becomes exactly the terminal row banks once
all original edges are processed. Later pad conversion does not move
or consume any of these coordinates. -/
noncomputable def mbqcOriginalRosterTerminalEquiv (plans : List MBQCCopyPlan) (S : Type*) {k : ℕ}
    (hk : mbqcPlanEdgeRounds plans ≤ k) (hCols : ∀ j : Fin plans.length, 0 < plans[j].shape.columns) :
    MBQCOriginalRosterBasis plans S k ≃ MBQCOriginalTerminalBasis plans S :=
  (Equiv.piCongrRight (fun j : Fin plans.length =>
    Equiv.arrowCongr (mbqcOriginalRosterTerminalVertex plans hk j (hCols j)) (Equiv.refl Bool))).prodCongr (Equiv.refl S)

namespace PreparationLeafPlacement

variable {kind : PreparationTreeKind} {v base ambient sourceRounds : ℕ} {plans : List MBQCCopyPlan}
    (L : PreparationLeafPlacement kind v base ambient sourceRounds plans)

/-- A selected output keeps its original graph-copy address in the
analytic terminal bank. -/
noncomputable def terminalCopyIndex (i : Fin L.selected.length) : Fin plans.length :=
  Fin.cast (mbqcVerifierCopies_length 0 0 sourceRounds plans) (L.copyIndex i)

private theorem cvqcPrivate1_terminalCopyDimensions (i : Fin L.selected.length) :
    plans[L.terminalCopyIndex i].dimensions = kind.dimensions v := by
  have h := (L.fits L.selected[i] (List.getElem_mem i.isLt)).choose_spec.1
  change (((mbqcVerifierCopies 0 0 sourceRounds plans)[L.copyIndex i]).layout.rows,
    ((mbqcVerifierCopies 0 0 sourceRounds plans)[L.copyIndex i]).layout.columns) = kind.dimensions v at h
  rw [mbqcVerifierCopies_at_zero sourceRounds plans (L.copyIndex i)] at h
  exact h

/-- The exact native analytic terminal row corresponding to a selected
leaf row later addressed by the original distillation controller. -/
noncomputable def terminalRowIndex (i : Fin L.selected.length) (a : Fin (kind.resourceRows v)) :
    Fin plans[L.terminalCopyIndex i].shape.rows :=
  ⟨a.val,a.isLt.trans_le ((kind.resourceRows_le v).trans_eq
    (congrArg Prod.fst (L.cvqcPrivate1_terminalCopyDimensions i)).symm)⟩

/-- Selection is an embedding into the original roster's terminal chart.
Its complement represents every remaining copy row and ciphertext. -/
noncomputable def terminalEmbedding :
    Fin L.selected.length × Fin (kind.resourceRows v) ↪ Σ j : Fin plans.length, Fin plans[j].shape.rows where
  toFun a := ⟨L.terminalCopyIndex a.1,L.terminalRowIndex a.1 a.2⟩
  inj' := by
    intro a b he
    have hCopy : L.terminalCopyIndex a.1 = L.terminalCopyIndex b.1 := congrArg Sigma.fst he
    have hv := congrArg (fun j : Fin plans.length => j.val) hCopy
    have hI : a.1 = b.1 := L.copyIndex_injective (Fin.ext hv)
    have hRow : a.2.val = b.2.val :=
      congrArg (fun x : Σ j : Fin plans.length, Fin plans[j].shape.rows => x.2.val) he
    exact Prod.ext hI (Fin.ext hRow)

/-- The native terminal chart and the actual controller's selected leaf
placement use the very same original physical ciphertext address. -/
theorem terminalEmbedding_wireValue (i : Fin L.selected.length) (a : Fin (kind.resourceRows v)) :
    let j := L.terminalCopyIndex i
    let row := L.terminalRowIndex i a
    (L.placement (i,a)).val = base+mbqcPlanVertices (plans.take j.val)+
      (plans[j].shape.columns-1)*plans[j].shape.rows+row.val := by
  intro j row
  have hRows : plans[j].shape.rows = (kind.dimensions v).1 := congrArg Prod.fst (L.cvqcPrivate1_terminalCopyDimensions i)
  have hColumns : plans[j].shape.columns = (kind.dimensions v).2 := congrArg Prod.snd (L.cvqcPrivate1_terminalCopyDimensions i)
  change (L.wire i a).val = _
  rw [L.wire_publicValue]
  change base+mbqcPlanVertices (plans.take j.val)+((kind.dimensions v).2-1)*(kind.dimensions v).1+a.val =
    base+mbqcPlanVertices (plans.take j.val)+(plans[j].shape.columns-1)*plans[j].shape.rows+a.val
  rw [hRows,hColumns]

/-- The verifier looks up the selected leaf's binary pad at exactly
the key index of the same original native terminal coordinate. -/
theorem terminalEmbedding_keyIndex (i : Fin L.selected.length) (a : Fin (kind.resourceRows v))
    (hCols : ∀ j : Fin plans.length, 0 < plans[j].shape.columns) :
    let j := L.terminalEmbedding (i,a)
    mbqcTerminalKeyIndex (mbqcVerifierCopies 0 0 sourceRounds plans) (L.copyIndex i).val a.val =
      ((mbqcOriginalTerminalSizes plans).take j.1.val).sum+j.2.val := by
  intro j
  unfold mbqcTerminalKeyIndex
  rw [mbqcOriginalTerminalSizes_actual plans sourceRounds hCols]
  rfl

end PreparationLeafPlacement
end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolPreparedRosterSelection


set_option autoImplicit false
set_option maxRecDepth 8600
set_option maxHeartbeats 4750000

namespace QSampVerif.HNTest.NativeMeasurement.FourRosterReplay

open QAlgorithms QAlgorithms.Complexity HonestSourceEval
open Distillation TrapCode PauliBinary NativeFixedTranscript QSampVerif.NativeEvalProgram
open scoped Classical Matrix

noncomputable section

private abbrev cvqcPrivate2_Word (n : ℕ) := Fin n → ZMod 2
private abbrev cvqcPrivate2_Columns (v depth : ℕ) (jobs : List PreparationTreeKind) :=
  ∀ j : Fin jobs.length, Fin (jobs[j].realCopies depth) → cvqcPrivate2_Word (jobs[j].resourceRows v) → ℂ

variable {v depth bits base ambient sourceRounds gates reports : ℕ}
    {π : Equiv.Perm (Fin (3*7^v))} {jobs : List PreparationTreeKind} {tapes keys : List Str}
    (R : FourRosterReplay v depth bits base ambient sourceRounds gates reports π jobs tapes keys)

/-- Every original CCZ leaf and exactly the surviving root of each
four-ary job is usable after the native Four and decoration stages. -/
def isPreparedLeaf (a : Σ j : Fin jobs.length, Fin (jobs[j].realCopies depth)) : Prop :=
  jobs[a.1] = .ccz ∨ a.2.val = 0

def preparedLeaf (j : Fin jobs.length) (l : Fin (jobs[j].realCopies depth)) : cvqcPrivate2_Word (jobs[j].resourceRows v) → ℂ :=
  let kind := jobs[j]
  let first := if kind = .ccz then l.val else 0
  let height := if kind = .ccz then 0 else depth
  let pad := distillationReplayKey (kind.distillationOrientation v) (R.originalLeafPads j) first height
  let resource := wordPadMatrix pad *ᵥ kind.plainResourceColumn v (R.originalJobSecret j) π
  if h : kind = .cnotPair then resource ∘ terminalPullback v (congrArg (fun z => z.resourceRows v) h.symm) else resource

private theorem cvqcPrivate2_terminalJob_exists (j : Fin jobs.length) (hj : jobs[j] = .cnotPair) :
    ∃ i : Fin (gadgetTerminalJobIndices jobs).length, terminalJob i = j := by
  have hi : j.val ∈ gadgetTerminalJobIndices jobs := by
    apply List.mem_filter.mpr
    refine ⟨List.mem_range.mpr j.isLt,?_⟩
    rw [List.getD_eq_getElem _ _ j.isLt]
    exact decide_eq_true hj
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hi
  exact ⟨⟨i,hi⟩,Fin.ext he⟩

theorem preparedLeaf_ccz (j : Fin jobs.length) (l : Fin (jobs[j].realCopies depth)) (hj : jobs[j] = .ccz) :
    R.preparedLeaf j l = R.originalColumns j l := by
  unfold preparedLeaf
  change (if h : jobs[j] = .cnotPair then _ else _) = _
  have hn : jobs[j] ≠ .cnotPair := by rw [hj]; decide
  rw [dif_neg hn,if_pos hj,if_pos hj,distillationReplayKey_leaf]
  rfl

theorem decoratedColumns_selected (hist : ∀ j : Fin jobs.length, FourTreeNode depth → Fin 3 → cvqcPrivate2_Word (jobs[j].resourceRows v))
    (a : Σ j : Fin jobs.length, Fin (jobs[j].realCopies depth)) (ha : isPreparedLeaf a) :
    ∃ c : ℂ, decorateRoster (R.columnsThrough hist (rounds jobs depth)) a.1 a.2 = c • R.preparedLeaf a.1 a.2 := by
  obtain ⟨j,l⟩ := a
  by_cases hCCZ : jobs[j] = .ccz
  · have hn : jobs[j] ≠ .cnotPair := by rw [hCCZ]; decide
    refine ⟨1,?_⟩
    rw [decorateRoster_other _ j hn,R.columnsThrough_ccz hist j hCCZ _ le_rfl,R.preparedLeaf_ccz j l hCCZ,one_smul]
  · have hl : l.val = 0 := ha.resolve_left hCCZ
    obtain ⟨s,hs⟩ := R.original_root_column_of_job hist j hCCZ
    have hRoot : R.columnsThrough hist (rounds jobs depth) j l = s •
        (wordPadMatrix (distillationReplayKey (jobs[j].distillationOrientation v) (R.originalLeafPads j) 0 depth) *ᵥ
          jobs[j].plainResourceColumn v (R.originalJobSecret j) π) := by
      have he : l = ⟨0,by rw [jobs[j].realCopies_of_four depth hCCZ]; positivity⟩ := Fin.ext hl
      exact (congrArg (R.columnsThrough hist (rounds jobs depth) j) he).trans hs
    refine ⟨s,?_⟩
    by_cases hCNOT : jobs[j] = .cnotPair
    · obtain ⟨i,hi⟩ := cvqcPrivate2_terminalJob_exists j hCNOT
      subst j
      have hLeaf : l = terminalJobRoot (depth := depth) i := Fin.ext hl
      rw [hLeaf] at hRoot ⊢
      rw [decorateRoster_root,hRoot]
      unfold preparedLeaf
      change _ = _ • (if h : jobs[terminalJob i] = .cnotPair then _ else _)
      rw [dif_pos hCNOT,if_neg hCCZ,if_neg hCCZ]
      rfl
    · rw [decorateRoster_other _ j hCNOT,hRoot]
      unfold preparedLeaf
      change _ = _ • (if h : jobs[j] = .cnotPair then _ else _)
      rw [dif_neg hCNOT,if_neg hCCZ,if_neg hCCZ]

/-- On every strict original Four and decoration path, the entire
physical core factors into normalized original authorized resources
and one arbitrary reference independent of all of those live wires. -/
theorem strict_decorated_selected (raw : R.StrictReportArray) (hg : 2*(3*7^v) ≤ gates)
    (ref : ({i : Fin ambient // i ∉ Set.range R.originalWirePlacement} → Bool) → ℂ) :
    let ψ := fourForestState R.originalWirePlacement R.originalColumns ref
    let afterFour := (List.ofFn fun i => R.physical i (raw.val i) (raw.property i)).foldl FourPhysicalRecord.project ψ
    let decorated := (List.ofFn fun i => R.gadgetSharedRecord i hg).foldl sharedEvalCoreStep afterFour
    ∃ residual : QState ambient, SupportedAwayFrom (forestSelectedWires R.originalWirePlacement isPreparedLeaf) residual ∧
      ∀ x, decorated x = forestSelectedProduct R.originalWirePlacement isPreparedLeaf R.preparedLeaf x * residual x := by
  intro ψ afterFour decorated
  obtain ⟨hist,hHist⟩ := R.strict_decorated_output raw hg ref
  classical
  let cols := decorateRoster (R.columnsThrough hist (rounds jobs depth))
  have hScale (a : Σ j : Fin jobs.length, Fin (jobs[j].realCopies depth)) :
      ∃ scale : ℂ, isPreparedLeaf a → cols a.1 a.2 = scale • R.preparedLeaf a.1 a.2 := by
    by_cases ha : isPreparedLeaf a
    · obtain ⟨scale,h⟩ := R.decoratedColumns_selected hist a ha
      exact ⟨scale,fun _ => h⟩
    · exact ⟨0,fun hh => (ha hh).elim⟩
  choose scale hScale using hScale
  obtain ⟨residual,hSupport,hOut⟩ := fourForestState_select R.originalWirePlacement isPreparedLeaf cols R.preparedLeaf ref scale hScale
  exact ⟨residual,hSupport,fun x => (congrFun hHist x).trans (hOut x)⟩

end

end QSampVerif.HNTest.NativeMeasurement.FourRosterReplay

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolPreparedBinaryResource


set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 7800

namespace QSampVerif.PreparationTreeKind

open QAlgorithms QAlgorithms.Complexity TrapCode Distillation PauliBinary MBQCPadWord
open scoped Classical Matrix

noncomputable section

private abbrev cvqcPrivate3_Word (n : ℕ) := Fin n → ZMod 2

/-- Split a flattened binary mask into its original authenticated
logical block rows. -/
def binaryResourcePads (kind : PreparationTreeKind) (v : ℕ)
    (pads : cvqcPrivate3_Word (kind.resourceRows v) × cvqcPrivate3_Word (kind.resourceRows v)) : RegisterKeys v kind.logicalWires :=
  fun j => ⟨fun p => pads.1 (kind.flattenedResource v (j,p)),fun p => pads.2 (kind.flattenedResource v (j,p))⟩

theorem binaryResourcePads_replayed (kind : PreparationTreeKind) (v : ℕ) (bank : List (Str × List Str))
    (first height : ℕ) :
    kind.binaryResourcePads v (distillationReplayKey (kind.distillationOrientation v) (terminalDistillationLeaves bank) first height) =
      distillationReplayPacketKey (kind.distillationOrientation v) bank first height := rfl

/-- The binary Pauli representation used by the native tree replay is
exactly the packetwise authenticated column on the prepared resource.
This applies to an original CCZ leaf and any post-Four surviving mask. -/
theorem wordPad_plainResourceColumn (kind : PreparationTreeKind) (v : ℕ) (order : Bool)
    (π : Equiv.Perm (Fin (3*7^v))) (p : cvqcPrivate3_Word (kind.resourceRows v) × cvqcPrivate3_Word (kind.resourceRows v))
    (x : cvqcPrivate3_Word (kind.resourceRows v)) :
    (wordPadMatrix p *ᵥ kind.plainResourceColumn v order π) x =
      encodeRegister v kind.logicalWires (reportPerm v π) (kind.binaryResourcePads v p)
        (fun b (_ : Unit) => runLayer (kind.logicalWord order) (zeroState kind.logicalWires) b)
        (kind.resourceReportEquiv v (bitsEquiv _ x)) () := by
  let a := kind.resourceReportEquiv v (bitsEquiv _ x)
  let b := kind.resourceReportEquiv v (bitsEquiv _ (x+p.1))
  let pads := kind.binaryResourcePads v p
  have hShift (j : Fin kind.logicalWires) : a j + (pads j).x = b j := by
    funext q
    simp only [a,b,pads,binaryResourcePads,Pi.add_apply,resourceReportEquiv_bits]
  have hPhase : p.2 ⬝ᵥ (x+p.1) = ∑ j, (pads j).z ⬝ᵥ b j := by
    unfold dotProduct
    rw [← Equiv.sum_comp (kind.flattenedResource v) (fun i => p.2 i * (x+p.1) i),Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro q _
    rw [show b j q = (x+p.1) (kind.flattenedResource v (j,q)) from kind.resourceReportEquiv_bits v (x+p.1) j q]
    rfl
  rw [wordPadMatrix_apply,hPhase]
  unfold plainResourceColumn encodeRegister
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun z _ => ?_)
  change sign (∑ j, (pads j).z ⬝ᵥ b j) * ((∏ j, cipherBasis v (reportPerm v π) ⟨0,0⟩ (z j) (b j)) * _) =
    (∏ j, cipherBasis v (reportPerm v π) (pads j) (z j) (a j)) * _
  have hProd : (∏ j, cipherBasis v (reportPerm v π) (pads j) (z j) (a j)) =
      ∏ j, sign ((pads j).z ⬝ᵥ b j) * cipherBasis v (reportPerm v π) ⟨0,0⟩ (z j) (b j) := by
    apply Finset.prod_congr rfl
    intro j _
    have he : cipherBasis v (reportPerm v π) (pads j) (z j) (a j) =
      sign ((pads j).z ⬝ᵥ (a j+(pads j).x)) * cipherBasis v (reportPerm v π) ⟨0,0⟩ (z j) (a j+(pads j).x) := by
      simp [cipherBasis,encrypt,rawZIndex]
    exact he.trans (by rw [hShift])
  rw [hProd,Finset.prod_mul_distrib,PauliBinary.sign_sum,mul_assoc]

/-- An original CCZ preparation with its accepted binary pad log is
already the physical keyed magic column for the native tree. -/
theorem wordPad_plainResourceColumn_ccz (v : ℕ) (order : Bool) (π : Equiv.Perm (Fin (3*7^v)))
    (p : cvqcPrivate3_Word (PreparationTreeKind.ccz.resourceRows v) × cvqcPrivate3_Word (PreparationTreeKind.ccz.resourceRows v))
    (x : cvqcPrivate3_Word (PreparationTreeKind.ccz.resourceRows v)) :
    (wordPadMatrix p *ᵥ PreparationTreeKind.ccz.plainResourceColumn v order π) x =
      TriorthogonalCCZ.authenticatedMagicColumn (reportPerm v π) (PreparationTreeKind.ccz.binaryResourcePads v p)
        (PreparationTreeKind.ccz.resourceReportEquiv v (bitsEquiv _ x)) := by
  rw [wordPad_plainResourceColumn]
  unfold TriorthogonalCCZ.authenticatedMagicColumn
  exact congrArg (fun φ : Qubits 3 → Unit → ℂ => encodeRegister v 3 (reportPerm v π)
    (PreparationTreeKind.ccz.binaryResourcePads v p) φ
      (PreparationTreeKind.ccz.resourceReportEquiv v (bitsEquiv _ x)) ())
    (funext fun b => funext fun _ => logicalSeed_ccz order b)

/-- The post-Four Hadamard pair is the exact two-packet resource with
its original replayed root pads. -/
theorem wordPad_plainResourceColumn_hadamard (v : ℕ) (order : Bool) (π : Equiv.Perm (Fin (3*7^v)))
    (p : cvqcPrivate3_Word (PreparationTreeKind.hadamard.resourceRows v) × cvqcPrivate3_Word (PreparationTreeKind.hadamard.resourceRows v))
    (x : cvqcPrivate3_Word (PreparationTreeKind.hadamard.resourceRows v)) :
    let pads : RegisterKeys v 2 := PreparationTreeKind.hadamard.binaryResourcePads v p
    let a : RegisterBasis v 2 := PreparationTreeKind.hadamard.resourceReportEquiv v (bitsEquiv _ x)
    (wordPadMatrix p *ᵥ PreparationTreeKind.hadamard.plainResourceColumn v order π) x =
      encryptedHadamardResource v (reportPerm v π) (pads 0) (pads 1) (a 0) (a 1) := by
  intro pads a
  rw [wordPad_plainResourceColumn]
  exact (congrArg (fun f : QState 2 => indexedCipherColumn (reportPerm v π) pads f a)
    (funext (logicalSeed_hadamard order))).trans (indexedCipherColumn_pair (reportPerm v π) pads a Distillation.hadamardPair)

private theorem cvqcPrivate3_encodeRegister_single_seed (v : ℕ) (π : Equiv.Perm (Positions v)) (pads : RegisterKeys v 1)
    (a : RegisterBasis v 1) (f : Bool → ℂ) :
    encodeRegister v 1 π pads (fun b (_ : Unit) => f (b 0)) a () =
      encrypt π (pads 0) (encodeWithTraps v (fun b (_ : Unit) => f b)) (a 0) () := by
  unfold encodeRegister
  rw [← Equiv.sum_comp (Equiv.funUnique (Fin 1) Bool).symm]
  simpa only [Equiv.funUnique,Equiv.piUnique_symm_apply,Fin.prod_univ_one,uniqueElim_const] using
    (cipherBasis_sum v π (pads 0) (a 0) f)

theorem wordPad_plainResourceColumn_zero (v : ℕ) (order : Bool) (π : Equiv.Perm (Fin (3*7^v)))
    (p : cvqcPrivate3_Word (PreparationTreeKind.zero.resourceRows v) × cvqcPrivate3_Word (PreparationTreeKind.zero.resourceRows v))
    (x : cvqcPrivate3_Word (PreparationTreeKind.zero.resourceRows v)) :
    let pads : RegisterKeys v 1 := PreparationTreeKind.zero.binaryResourcePads v p
    let a : RegisterBasis v 1 := PreparationTreeKind.zero.resourceReportEquiv v (bitsEquiv _ x)
    (wordPadMatrix p *ᵥ PreparationTreeKind.zero.plainResourceColumn v order π) x =
      cipherBasis v (reportPerm v π) (pads 0) false (a 0) := by
  intro pads a
  rw [wordPad_plainResourceColumn]
  let f : Bool → ℂ := Pi.single false 1
  change encodeRegister v 1 (reportPerm v π) pads
    (fun b (_ : Unit) => runLayer (PreparationTreeKind.zero.logicalWord order) (zeroState 1) b) a () = _
  have h : (fun (b : Qubits 1) (_ : Unit) => runLayer (PreparationTreeKind.zero.logicalWord order) (zeroState 1) b) =
      fun b _ => f (b 0) := funext fun b => funext fun _ => logicalSeed_zero order b
  rw [h,cvqcPrivate3_encodeRegister_single_seed]
  unfold cipherBasis
  congr 1

theorem wordPad_plainResourceColumn_plus (v : ℕ) (order : Bool) (π : Equiv.Perm (Fin (3*7^v)))
    (p : cvqcPrivate3_Word (PreparationTreeKind.plus.resourceRows v) × cvqcPrivate3_Word (PreparationTreeKind.plus.resourceRows v))
    (x : cvqcPrivate3_Word (PreparationTreeKind.plus.resourceRows v)) :
    let pads : RegisterKeys v 1 := PreparationTreeKind.plus.binaryResourcePads v p
    let a : RegisterBasis v 1 := PreparationTreeKind.plus.resourceReportEquiv v (bitsEquiv _ x)
    (wordPadMatrix p *ᵥ PreparationTreeKind.plus.plainResourceColumn v order π) x =
      encrypt (reportPerm v π) (pads 0) (encodeWithTraps v (fun b (_ : Unit) => QAlgorithms.hadamard b false)) (a 0) () := by
  intro pads a
  rw [wordPad_plainResourceColumn]
  change encodeRegister v 1 (reportPerm v π) pads
    (fun b (_ : Unit) => runLayer (PreparationTreeKind.plus.logicalWord order) (zeroState 1) b) a () = _
  have h : (fun (b : Qubits 1) (_ : Unit) => runLayer (PreparationTreeKind.plus.logicalWord order) (zeroState 1) b) =
      fun b _ => QAlgorithms.hadamard (b 0) false := by
    funext b u
    rw [logicalSeed_plus]
    cases b 0 <;> simp [equatorialState,QAlgorithms.hadamard]
  rw [h]
  exact cvqcPrivate3_encodeRegister_single_seed v (reportPerm v π) pads a (fun b => QAlgorithms.hadamard b false)

end

end QSampVerif.PreparationTreeKind

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativeSourceSuffix


set_option autoImplicit false
set_option maxHeartbeats 3900000
set_option maxRecDepth 12500

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout TriorthogonalCCZ TrapCode NativeFixedTranscript
attribute [local irreducible] protocolScale

/-- Commands and accepted output after the original source clock factor
through the grouped attempt log and later private tape. -/
def ProtocolNativeSourceSuffixCallbacks (S : QFHEScheme) (b : ℕ) (V : ClassicalVerifier)
    (suffix offset : Str → Str) (family : ℕ → TargetCircuit → PublicSource) : Prop :=
  ∀ (lam : ℕ) (C : TargetCircuit) (leftTape rightTape : Str) (left right : Transcript),
    let x := commonInput lam C
    let boundary := (offset x).length
    let plans := protocolRosterPlansFromTape lam C boundary leftTape
    let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
    let N := rspAttemptCount p.calibration p.modes.length p.defect
    let sourceBits := N*rspAttemptCoinWidth S p.security p.depth p.bits
    let log (tape : Str) (tr : Transcript) :=
      rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes (sourceFirstDecoder p.evalCode) tape
        (tr.map fun row => row.2.take (V.msgBound x))
    let after := V.rounds x-2*N
    left.length = 2*N → right.length = 2*N →
    leftTape.drop sourceBits = rightTape.drop sourceBits → log leftTape left = log rightTape right →
    (∀ tail : Transcript, tail.length = after →
      V.output (V.view x leftTape (left++tail)) = V.output (V.view x rightTape (right++tail))) ∧
    (∀ tail : Transcript, tail.length < after →
      (∃ extra : Transcript, (tail++extra).length = after ∧ (V.output (V.view x leftTape (left++tail++extra))).isSome = true) →
      V.next (V.view x leftTape (left++tail)) = V.next (V.view x rightTape (right++tail)))

/-- The exact private data used by the physical continuation beyond the source. -/
structure ProtocolDecodedPreparationCoinsEq (lam : ℕ) (C : TargetCircuit) (boundary sourceBits : ℕ)
    (left right : Str) : Prop where
  graph : ProtocolGraphCoinsEq lam C boundary sourceBits left right
  permutation : protocolPrivatePermutation lam C boundary left = protocolPrivatePermutation lam C boundary right
  revealRows : protocolPreparationRevealRows lam C boundary left = protocolPreparationRevealRows lam C boundary right
  reveal : protocolPreparationReveal lam C boundary left = protocolPreparationReveal lam C boundary right
  orders : protocolDistillationOrderTable lam C boundary left = protocolDistillationOrderTable lam C boundary right

theorem ProtocolDecodedPreparationCoinsEq.of_drop (lam : ℕ) (C : TargetCircuit) (boundary sourceBits : ℕ)
    (left right : Str) (hBoundary : sourceBits ≤ boundary) (hTape : left.drop sourceBits = right.drop sourceBits) :
    ProtocolDecodedPreparationCoinsEq lam C boundary sourceBits left right := by
  obtain ⟨hPerm,hRows,hReveal,hOrder⟩ := protocolPreparationPrivateData_eq_of_drop lam C sourceBits boundary left right hBoundary hTape
  exact ⟨ProtocolGraphCoinsEq.of_drop lam C boundary sourceBits left right hBoundary hTape,hPerm,hRows,hReveal,hOrder⟩

/-- Source prefixes may vary the checked tag labels while retaining
the same computation labels. Within a common Bell verdict the original
later verifier has the same commands and accepted output. -/
def ProtocolNativeSourceProjectedCallbacksWith (S : QFHEScheme) (b : ℕ) (V : ClassicalVerifier)
    (suffix offset : Str → Str) (family : ℕ → TargetCircuit → PublicSource)
    (same : ℕ → TargetCircuit → ℕ → Str → Str → Prop) : Prop :=
  ∀ (lam : ℕ) (C : TargetCircuit) (leftTape rightTape : Str) (left right : Transcript),
    let x := commonInput lam C
    let boundary := (offset x).length
    let plans := protocolRosterPlansFromTape lam C boundary leftTape
    let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
    let N := rspAttemptCount p.calibration p.modes.length p.defect
    let sourceBits := N*rspAttemptCoinWidth S p.security p.depth p.bits
    let log (tape : Str) (tr : Transcript) :=
      rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes (sourceFirstDecoder p.evalCode) tape
        (tr.map fun row => row.2.take (V.msgBound x))
    let after := V.rounds x-2*N
    let raw (tr : Transcript) := tr.map fun row => row.2.take (V.msgBound x)
    ∀ allowed : Transcript → Prop,
    (∀ tail extra, allowed tail → allowed (tail++extra)) →
    (∀ tail cut, allowed tail → 0 < cut → allowed (tail.take cut)) →
    left.length = 2*N → right.length = 2*N →
    same lam C sourceBits leftTape rightTape →
    (allowed [] → log leftTape left = log rightTape right) →
    (log leftTape left).computationLabels = (log rightTape right).computationLabels →
    (∀ (tail : Transcript) (side : NeZero p.side), allowed tail → tail ≠ [] →
      @rspVerifierAccepted S p.security p.depth p.bits p.calibration p.defect p.side side p.modes
        (sourceFirstDecoder p.evalCode) leftTape (raw ((left++tail).take (2*N+1))) =
      @rspVerifierAccepted S p.security p.depth p.bits p.calibration p.defect p.side side p.modes
        (sourceFirstDecoder p.evalCode) rightTape (raw ((right++tail).take (2*N+1)))) →
    (∀ tail : Transcript, allowed tail → tail.length = after →
      V.output (V.view x leftTape (left++tail)) = V.output (V.view x rightTape (right++tail))) ∧
    (∀ tail : Transcript, allowed tail → tail.length < after →
      (∃ extra : Transcript, (tail++extra).length = after ∧ (V.output (V.view x leftTape (left++tail++extra))).isSome = true) →
      V.next (V.view x leftTape (left++tail)) = V.next (V.view x rightTape (right++tail)))

/-- The original source comparison keeps every later private tape bit. -/
abbrev ProtocolNativeSourceProjectedCallbacks (S : QFHEScheme) (b : ℕ) (V : ClassicalVerifier)
    (suffix offset : Str → Str) (family : ℕ → TargetCircuit → PublicSource) : Prop :=
  ProtocolNativeSourceProjectedCallbacksWith S b V suffix offset family (fun _ _ start l r => l.drop start = r.drop start)

/-- The physical continuation can also be compared by its decoded plan,
graph pads, mask, reveal and order data. -/
abbrev ProtocolNativeSourceDecodedCallbacks (S : QFHEScheme) (b : ℕ) (V : ClassicalVerifier)
    (suffix offset : Str → Str) (family : ℕ → TargetCircuit → PublicSource) : Prop :=
  ProtocolNativeSourceProjectedCallbacksWith S b V suffix offset family
    (fun lam C start l r => ProtocolDecodedPreparationCoinsEq lam C (offset (commonInput lam C)).length start l r)

/-- The original adaptive continuation preserves the computation-label
projection on tails whose Bell verdict agrees. -/
theorem protocolNativeSource_decoded_callbacks
    {S : QFHEScheme} {b : ℕ} {front beforeCCZ prior V : ClassicalVerifier}
    {Pprep : ℕ → TargetCircuit → Prover}
    {suffix setup offset config encodeSource geometry physicalBase bank retained : Str → Str}
    {family : ℕ → TargetCircuit → PublicSource} {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config encodeSource family)
    (hAuth : ProtocolAuthenticatedHandoffSpec S config geometry offset physicalBase bank)
    (hLayout : ProtocolNativePreparationLayoutSpec Pprep offset geometry physicalBase)
    (hRun : ProtocolCCZContinuationSpec front beforeCCZ prior Pprep bank retained split tracks)
    (hFour : ProtocolFourGadgetSuffixQuotient front beforeCCZ offset bank)
    (hCCZ : ProtocolCCZSuffixQuotient front beforeCCZ prior offset bank retained)
    (hTarget : ProtocolTargetSuffixQuotient beforeCCZ prior V offset bank retained)
    (hMsg : V.msgBound = prior.msgBound) (hFrontMsg : V.msgBound = front.msgBound)
    (hClocks : ∀ lam C, let x := commonInput lam C
      prior.rounds x = front.rounds x+1+protocolThroughCCZRounds lam C ∧
      V.rounds x = front.rounds x+1+protocolThroughTargetRounds lam C)
    (hNextPrior : ∀ lam C tape tr, let x := commonInput lam C
      tr.length < prior.rounds x → V.next (V.view x tape tr) = prior.next (prior.view x tape tr))
    (hNextFront : ∀ lam C tape tr, let x := commonInput lam C
      tr.length < front.rounds x → V.next (V.view x tape tr) = front.next (front.view x tape tr))
    (hAcceptPrior : ∀ lam C tape tr, let x := commonInput lam C
      (V.output (V.view x tape tr)).isSome = true →
      (prior.output (prior.view x tape (tr.take (prior.rounds x)))).isSome = true)
    : ProtocolNativeSourceDecodedCallbacks S b V suffix offset family := by
  intro lam C leftTape rightTape left right x boundary plans p N sourceBits log after raw allowed hAppend hTake hLeft hRight hPrivate hEmpty hLabels hAccept
  let pre := front.rounds x
  let middle := beforeCCZ.rounds x
  let target := prior.rounds x
  let finish := V.rounds x
  have hLeftBefore : 2*N+1 ≤ pre := by
    have hc : pre = 2*N+1+mbqcPlanEdgeRounds plans+
        ((protocolPreparationGeometry lam C).map MBQCDimensions.terminalRounds).sum :=
      (hFront lam C leftTape).2.2.2.2.2.2.1
    omega
  have hBefore : middle = pre+1+protocolFourAndGadgetRounds lam C := hRun.2.2.2.1 lam C
  have hTargetClock : target = pre+1+protocolThroughCCZRounds lam C := (hClocks lam C).1
  have hFinishClock : finish = pre+1+protocolThroughTargetRounds lam C := (hClocks lam C).2
  have hMiddle : pre ≤ middle := by omega
  have hCCZClock : middle ≤ target := by rw [hBefore,hTargetClock,protocolThroughCCZRounds]; omega
  have hEnd : target ≤ finish := by rw [hTargetClock,hFinishClock,protocolThroughTargetRounds]; omega
  obtain ⟨hCoins,hPerm,hRows,hReveal,hOrder⟩ := hPrivate
  have hMidMsg := hMsg.trans hRun.2.2.2.2.2
  have hPrepLeft (tail : Transcript) : (left++tail).length = 2*N+tail.length := by simp only [List.length_append,hLeft]
  have hPrepRight (tail : Transcript) : (right++tail).length = (left++tail).length := by simp only [List.length_append,hLeft,hRight]
  have hRaw (W : ClassicalVerifier) (tail : Transcript) (j : ℕ) (hj : 2*N ≤ j) :
      ((left++tail).getD j ([],[])).2.take (W.msgBound x) = ((right++tail).getD j ([],[])).2.take (W.msgBound x) := by
    have hL : left.length ≤ j := hLeft.symm ▸ hj
    have hR : right.length ≤ j := hRight.symm ▸ hj
    simp only [List.getD_eq_getElem?_getD,List.getElem?_append_right hL,List.getElem?_append_right hR,hLeft,hRight]
  let readLog (cap : ℕ) (tape : Str) (tr : Transcript) :=
    rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes (sourceFirstDecoder p.evalCode) tape
      (tr.map fun row => row.2.take cap)
  have hLabelsAt (W : ClassicalVerifier) (hCap : W.msgBound = front.msgBound) :
      (readLog (W.msgBound x) leftTape left).computationLabels =
        (readLog (W.msgBound x) rightTape right).computationLabels := by
    rw [hCap,← hFrontMsg]
    exact hLabels
  have hFrontReplay (tail : Transcript) (hAllowed : allowed tail) :=
    hFront.paired_computation_replay_checks_of_graphCoins lam C leftTape rightTape left right tail hLeft hRight hCoins
      (fun he => by rw [← hFrontMsg]; exact hEmpty (he ▸ hAllowed)) (hLabelsAt front rfl)
      (fun side hTail => by simp only [← hFrontMsg]; exact hAccept tail side hAllowed hTail)
  let frontPass (tape : Str) (tr : Transcript) := (front.output (front.view x tape (tr.take pre))).isSome
  have hEditedLog (W : ClassicalVerifier) (hCap : W.msgBound = front.msgBound) (tail : Transcript) :
      (readLog (W.msgBound x) leftTape ((left++tail).take (2*N+1))).computationLabels =
        (readLog (W.msgBound x) rightTape ((right++tail).take (2*N+1))).computationLabels := by
    have hLogL : readLog (W.msgBound x) leftTape ((left++tail).take (2*N+1)) = readLog (W.msgBound x) leftTape left :=
      rspVerifierPrefixLog_appended_tail S p.security p.depth p.bits p.calibration p.defect (W.msgBound x) N
        p.modes (sourceFirstDecoder p.evalCode) leftTape left tail hLeft
    have hLogR : readLog (W.msgBound x) rightTape ((right++tail).take (2*N+1)) = readLog (W.msgBound x) rightTape right :=
      rspVerifierPrefixLog_appended_tail S p.security p.depth p.bits p.calibration p.defect (W.msgBound x) N
        p.modes (sourceFirstDecoder p.evalCode) rightTape right tail hRight
    rw [hLogL,hLogR]
    exact hLabelsAt W hCap
  have hBasePre : 2*N ≤ pre := (Nat.le_succ _).trans hLeftBefore
  have hBaseMiddle : 2*N ≤ middle := hBasePre.trans hMiddle
  have hBank (W : ClassicalVerifier) (hCap : W.msgBound = front.msgBound) (tail : Transcript) (hAllowed : allowed tail)
      (hLen : pre ≤ (left++tail).length) (hPass : frontPass leftTape (left++tail) = true) :
      ∃ perm roster, roster.length = (protocolPreparationJobs lam C).length ∧
        bank (W.view x leftTape (left++tail)) = tup [perm,tup roster] ∧
        bank (W.view x rightTape (right++tail)) = tup [perm,tup roster] := by
    have hReplay := (hFrontReplay tail hAllowed).2 hLen
    have hPassR : frontPass rightTape (right++tail) = true := (congrArg Option.isSome hReplay.1).symm.trans hPass
    have hLenR : pre ≤ (right++tail).length := hLen.trans_eq (hPrepRight tail).symm
    obtain ⟨hGeo,hBase,hFit⟩ := hLayout lam C
    let base := (physicalBase x).length
    let ambient := (Pprep lam C).n
    obtain ⟨_,hLeftBank⟩ := protocolCCZBank_fromAcceptedFront hFront hAuth hCap lam C leftTape (left++tail) base ambient
      hGeo hBase (hFit leftTape) hLen hPass
    have hBankEq := protocolCCZBank_eq_of_graphCoins hFront hAuth hCap lam C leftTape rightTape (left++tail) (right++tail) base ambient
      hGeo hBase (hFit leftTape) hLen hLenR hPass hPassR hCoins hPerm hRows (hEditedLog W hCap tail)
      (fun j hj => by
        change 2*N+1 ≤ j at hj
        exact congrArg (fun s : Str => s.getD 0 false) (hRaw W tail j ((Nat.le_succ _).trans hj)))
    refine ⟨_,_,?_,hLeftBank,hBankEq.symm.trans hLeftBank⟩
    simp only [preparationSelectedRosterBank,List.length_map,List.length_range]
  have hFourAt (tail : Transcript) (hAllowed : allowed tail) (hLen : pre ≤ (left++tail).length) :
      beforeCCZ.next (beforeCCZ.view x leftTape (left++tail)) = beforeCCZ.next (beforeCCZ.view x rightTape (right++tail)) ∧
      beforeCCZ.output (beforeCCZ.view x leftTape (left++tail)) = beforeCCZ.output (beforeCCZ.view x rightTape (right++tail)) := by
    have hCap : beforeCCZ.msgBound = front.msgBound := hMidMsg.symm.trans hFrontMsg
    exact hFour lam C leftTape rightTape (left++tail) (right++tail) hLen (hPrepRight tail).symm ⟨hReveal,hOrder⟩
      (congrArg Option.isSome ((hFrontReplay tail hAllowed).2 hLen).1) (hBank beforeCCZ hCap tail hAllowed hLen)
      (fun j hj => by
        change pre+1 ≤ j at hj
        exact hRaw beforeCCZ tail j (hBasePre.trans ((Nat.le_succ _).trans hj)))
  have hClip (tail : Transcript) (cut : ℕ) (hc : 2*N ≤ cut) :
      (left++tail).take cut = left++tail.take (cut-2*N) ∧
      (right++tail).take cut = right++tail.take (cut-2*N) := by
    constructor
    · rw [List.take_append,List.take_of_length_le (hLeft.symm ▸ hc),hLeft]
    · rw [List.take_append,List.take_of_length_le (hRight.symm ▸ hc),hRight]
  have hCCZAt (tail : Transcript) (hAllowed : allowed tail) (hLen : middle ≤ (left++tail).length) :
      (List.length (left++tail) < target → prior.next (prior.view x leftTape (left++tail)) = prior.next (prior.view x rightTape (right++tail))) ∧
      prior.output (prior.view x leftTape (left++tail)) = prior.output (prior.view x rightTape (right++tail)) ∧
      (frontPass leftTape (left++tail) = true → retained (prior.view x leftTape (left++tail)) = retained (prior.view x rightTape (right++tail))) := by
    have hClipAt := hClip tail middle (by omega)
    have hPast : pre ≤ (left++tail.take (middle-2*N)).length := by
      rw [← hClipAt.1,List.length_take,Nat.min_eq_left hLen]
      exact hMiddle
    have hFourPass := (hFourAt (tail.take (middle-2*N)) (hTake tail _ hAllowed (by omega)) hPast).2
    rw [← hClipAt.1,← hClipAt.2] at hFourPass
    have hCap : prior.msgBound = front.msgBound := hMsg.symm.trans hFrontMsg
    exact hCCZ lam C leftTape rightTape (left++tail) (right++tail) hLen (hPrepRight tail).symm hOrder
      (congrArg Option.isSome ((hFrontReplay tail hAllowed).2 (hMiddle.trans hLen)).1) hFourPass
      (fun hp => by
        obtain ⟨perm,rows,_,hl,hr⟩ := hBank prior hCap tail hAllowed (hMiddle.trans hLen) hp
        exact hl.trans hr.symm)
      (fun j hj => by
        change middle ≤ j at hj
        exact hRaw prior tail j (hBaseMiddle.trans hj))
  let priorPassL (tail : Transcript) := (prior.output (prior.view x leftTape ((left++tail).take target))).isSome
  let priorPassR (tail : Transcript) := (prior.output (prior.view x rightTape ((right++tail).take target))).isSome
  have hTargetAt (tail : Transcript) (hAllowed : allowed tail) (hLen : target ≤ (left++tail).length) :
      (finish ≤ (left++tail).length → V.output (V.view x leftTape (left++tail)) = V.output (V.view x rightTape (right++tail))) ∧
      (priorPassL tail = true → (left++tail).length < finish → V.next (V.view x leftTape (left++tail)) = V.next (V.view x rightTape (right++tail))) := by
    have hClipAt := hClip tail target (by omega)
    have hPast : middle ≤ (left++tail.take (target-2*N)).length := by
      rw [← hClipAt.1,List.length_take,Nat.min_eq_left hLen]
      exact hCCZClock
    have hPriorOut := (hCCZAt (tail.take (target-2*N)) (hTake tail _ hAllowed (by omega)) hPast).2.1
    rw [← hClipAt.1,← hClipAt.2] at hPriorOut
    apply hTarget lam C leftTape rightTape (left++tail) (right++tail) hLen (hPrepRight tail).symm
      (congrArg Option.isSome hPriorOut) hOrder
    · intro hPass
      have hFrontAt : frontPass leftTape (left++tail) = true := by
        cases hg : front.output (front.view x leftTape ((left++tail).take pre)) with
        | some r => unfold frontPass; rw [hg]; rfl
        | none =>
          have hReject := hRun.1 lam C leftTape ((left++tail).take target)
          change front.output (front.view x leftTape (((left++tail).take target).take pre)) = none →
            prior.output (prior.view x leftTape ((left++tail).take target)) = none at hReject
          rw [List.take_take,Nat.min_eq_left (hMiddle.trans hCCZClock)] at hReject
          have he := hReject hg
          change (prior.output (prior.view x leftTape ((left++tail).take target))).isSome = true at hPass
          rw [he] at hPass
          cases hPass
      obtain ⟨perm,rows,_,hl,hr⟩ := hBank V hFrontMsg tail hAllowed ((hMiddle.trans hCCZClock).trans hLen) hFrontAt
      have hSaved := (hCCZAt tail hAllowed (hCCZClock.trans hLen)).2.2 hFrontAt
      have hView (tape : Str) (tr : Transcript) : V.view x tape tr = prior.view x tape tr := by
        unfold ClassicalVerifier.view
        rw [hMsg]
      exact ⟨hl.trans hr.symm,by rw [hView,hView]; exact hSaved⟩
    · intro j hj
      change middle ≤ j at hj
      exact hRaw V tail j (hBaseMiddle.trans hj)
  constructor
  · intro tail hAllowed hTail
    have hFull : (left++tail).length = finish := by
      rw [hPrepLeft,hTail]
      change 2*N+(finish-2*N) = finish
      omega
    exact (hTargetAt tail hAllowed (hEnd.trans_eq hFull.symm)).1 hFull.ge
  · intro tail hAllowed hTail hCan
    obtain ⟨extra,hTotal,hPass⟩ := hCan
    let fullTail := tail++extra
    have hFull : (left++fullTail).length = finish := by
      rw [hPrepLeft,show fullTail.length = after from hTotal]
      change 2*N+(finish-2*N) = finish
      omega
    have hLen : (left++tail).length < finish := by
      rw [hPrepLeft]
      change tail.length < finish-2*N at hTail
      omega
    have hPassFull : priorPassL fullTail = true :=
      hAcceptPrior lam C leftTape (left++fullTail) (by simpa only [fullTail,List.append_assoc] using hPass)
    have hPrepFull : frontPass leftTape (left++fullTail) = true := by
      cases h : front.output (front.view x leftTape ((left++fullTail).take pre)) with
      | some r => unfold frontPass; rw [h]; rfl
      | none =>
        have hReject := hRun.1 lam C leftTape ((left++fullTail).take target)
        change front.output (front.view x leftTape (((left++fullTail).take target).take pre)) = none →
          prior.output (prior.view x leftTape ((left++fullTail).take target)) = none at hReject
        rw [List.take_take,Nat.min_eq_left (hMiddle.trans hCCZClock)] at hReject
        have he := hReject h
        change (prior.output (prior.view x leftTape ((left++fullTail).take target))).isSome = true at hPassFull
        rw [he] at hPassFull
        cases hPassFull
    by_cases hp : (left++tail).length < pre
    · have hKeep := ((hFrontReplay fullTail (hAppend tail extra hAllowed)).2 ((hMiddle.trans (hCCZClock.trans hEnd)).trans_eq hFull.symm)).2 hPrepFull
      have hKeep' : p.modes.length ≤ (readLog (front.msgBound x) leftTape left).retained.length := by
        simp only [rspAttemptChecks,Bool.and_eq_true,decide_eq_true_eq] at hKeep
        exact hKeep.1
      rw [hNextFront lam C leftTape (left++tail) hp,hNextFront lam C rightTape (right++tail) ((hPrepRight tail).trans_lt hp)]
      exact (hFrontReplay tail hAllowed).1 hKeep' hp
    · by_cases hm : (left++tail).length < middle
      · rw [hNextPrior lam C leftTape (left++tail) (hm.trans_le hCCZClock),
          hNextPrior lam C rightTape (right++tail) ((hPrepRight tail).trans_lt (hm.trans_le hCCZClock)),
          hRun.2.2.2.2.1 x leftTape (left++tail) hm,
          hRun.2.2.2.2.1 x rightTape (right++tail) ((hPrepRight tail).trans_lt hm)]
        exact (hFourAt tail hAllowed (Nat.le_of_not_gt hp)).1
      · by_cases ht : (left++tail).length < target
        · rw [hNextPrior lam C leftTape (left++tail) ht,
            hNextPrior lam C rightTape (right++tail) ((hPrepRight tail).trans_lt ht)]
          exact (hCCZAt tail hAllowed (Nat.le_of_not_gt hm)).1 ht
        · have ht' : target ≤ (left++tail).length := Nat.le_of_not_gt ht
          have hSame : (left++fullTail).take target = (left++tail).take target := by
            change (left++(tail++extra)).take target = (left++tail).take target
            rw [← List.append_assoc,List.take_append,Nat.sub_eq_zero_of_le ht',List.take_zero,List.append_nil]
          have hAccepted : priorPassL tail = true := by
            unfold priorPassL at hPassFull ⊢
            rwa [hSame] at hPassFull
          exact (hTargetAt tail hAllowed ht').2 hAccepted hLen

/-- The original adaptive continuation preserves the computation-label
projection on tails whose Bell verdict agrees. -/
theorem protocolNativeSource_projected_callbacks
    {S : QFHEScheme} {b : ℕ} {front beforeCCZ prior V : ClassicalVerifier}
    {Pprep : ℕ → TargetCircuit → Prover}
    {suffix setup offset config encodeSource geometry physicalBase bank retained : Str → Str}
    {family : ℕ → TargetCircuit → PublicSource} {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config encodeSource family)
    (hAuth : ProtocolAuthenticatedHandoffSpec S config geometry offset physicalBase bank)
    (hLayout : ProtocolNativePreparationLayoutSpec Pprep offset geometry physicalBase)
    (hRun : ProtocolCCZContinuationSpec front beforeCCZ prior Pprep bank retained split tracks)
    (hFour : ProtocolFourGadgetSuffixQuotient front beforeCCZ offset bank)
    (hCCZ : ProtocolCCZSuffixQuotient front beforeCCZ prior offset bank retained)
    (hTarget : ProtocolTargetSuffixQuotient beforeCCZ prior V offset bank retained)
    (hMsg : V.msgBound = prior.msgBound) (hFrontMsg : V.msgBound = front.msgBound)
    (hClocks : ∀ lam C, let x := commonInput lam C
      prior.rounds x = front.rounds x+1+protocolThroughCCZRounds lam C ∧
      V.rounds x = front.rounds x+1+protocolThroughTargetRounds lam C)
    (hNextPrior : ∀ lam C tape tr, let x := commonInput lam C
      tr.length < prior.rounds x → V.next (V.view x tape tr) = prior.next (prior.view x tape tr))
    (hNextFront : ∀ lam C tape tr, let x := commonInput lam C
      tr.length < front.rounds x → V.next (V.view x tape tr) = front.next (front.view x tape tr))
    (hAcceptPrior : ∀ lam C tape tr, let x := commonInput lam C
      (V.output (V.view x tape tr)).isSome = true →
      (prior.output (prior.view x tape (tr.take (prior.rounds x)))).isSome = true)
    : ProtocolNativeSourceProjectedCallbacks S b V suffix offset family := by
  intro lam C leftTape rightTape left right x boundary plans p N sourceBits log after raw allowed hAppend hTake hLeft hRight hTape
  have hBoundary : sourceBits ≤ boundary := hFront.sourceCoins_le_preparationOffset lam C leftTape
  exact protocolNativeSource_decoded_callbacks hFront hAuth hLayout hRun hFour hCCZ hTarget hMsg hFrontMsg hClocks
    hNextPrior hNextFront hAcceptPrior lam C leftTape rightTape left right allowed hAppend hTake hLeft hRight
    (ProtocolDecodedPreparationCoinsEq.of_drop lam C boundary sourceBits leftTape rightTape hBoundary hTape)

/-- Exact original continuation after the source clock. Its accepted
observables depend on the source attempt log and the later private tape.
The early transcripts may contain different original ciphertexts. -/
theorem protocolNativeSource_suffix_callbacks_paired
    {S : QFHEScheme} {b : ℕ} {front beforeCCZ prior V : ClassicalVerifier}
    {Pprep : ℕ → TargetCircuit → Prover}
    {suffix setup offset config encodeSource geometry physicalBase bank retained : Str → Str}
    {family : ℕ → TargetCircuit → PublicSource} {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config encodeSource family)
    (hAuth : ProtocolAuthenticatedHandoffSpec S config geometry offset physicalBase bank)
    (hLayout : ProtocolNativePreparationLayoutSpec Pprep offset geometry physicalBase)
    (hRun : ProtocolCCZContinuationSpec front beforeCCZ prior Pprep bank retained split tracks)
    (hFour : ProtocolFourGadgetSuffixQuotient front beforeCCZ offset bank)
    (hCCZ : ProtocolCCZSuffixQuotient front beforeCCZ prior offset bank retained)
    (hTarget : ProtocolTargetSuffixQuotient beforeCCZ prior V offset bank retained)
    (hMsg : V.msgBound = prior.msgBound) (hFrontMsg : V.msgBound = front.msgBound)
    (hClocks : ∀ lam C, let x := commonInput lam C
      prior.rounds x = front.rounds x+1+protocolThroughCCZRounds lam C ∧
      V.rounds x = front.rounds x+1+protocolThroughTargetRounds lam C)
    (hNextPrior : ∀ lam C tape tr, let x := commonInput lam C
      tr.length < prior.rounds x → V.next (V.view x tape tr) = prior.next (prior.view x tape tr))
    (hNextFront : ∀ lam C tape tr, let x := commonInput lam C
      tr.length < front.rounds x → V.next (V.view x tape tr) = front.next (front.view x tape tr))
    (hAcceptPrior : ∀ lam C tape tr, let x := commonInput lam C
      (V.output (V.view x tape tr)).isSome = true →
      (prior.output (prior.view x tape (tr.take (prior.rounds x)))).isSome = true)
    : ProtocolNativeSourceSuffixCallbacks S b V suffix offset family := by
  intro lam C leftTape rightTape left right x boundary plans p N sourceBits log after hLeft hRight hTape hLog
  have h := protocolNativeSource_projected_callbacks hFront hAuth hLayout hRun hFour hCCZ hTarget
    hMsg hFrontMsg hClocks hNextPrior hNextFront hAcceptPrior lam C leftTape rightTape left right
    (fun _ => True) (fun _ _ _ => True.intro) (fun _ _ _ _ => True.intro)
    hLeft hRight hTape (fun _ => hLog) (congrArg RSPAttemptLog.computationLabels hLog)
  have he := h (fun tail side _ hTail =>
    @rspVerifierAccepted_eq_of_pairedPrefix S p.security p.depth p.bits p.calibration p.defect p.side (V.msgBound x)
      side p.modes (sourceFirstDecoder p.evalCode) leftTape rightTape left right tail hLeft hRight hTail hLog)
  exact ⟨fun tail => he.1 tail True.intro, fun tail => he.2 tail True.intro⟩

/-- For any literal prover and signed terminal test, two completed
source histories with the same verifier log induce the same exact
accepted continuation effect. -/
theorem ProtocolNativeSourceSuffixCallbacks.weightedEffect_eq {S : QFHEScheme} {b : ℕ} {V : ClassicalVerifier}
    {suffix offset : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (h : ProtocolNativeSourceSuffixCallbacks S b V suffix offset family)
    {O : Type*} [Fintype O] [DecidableEq O] (P : Prover) (decode : Str → Option O) (weight : O → ℝ)
    (lam : ℕ) (C : TargetCircuit) (leftTape rightTape : Str) (left right : Transcript) :
    let x := commonInput lam C
    let plans := protocolRosterPlansFromTape lam C (offset x).length leftTape
    let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
    let N := rspAttemptCount p.calibration p.modes.length p.defect
    let sourceBits := N*rspAttemptCoinWidth S p.security p.depth p.bits
    let log (tape : Str) (tr : Transcript) :=
      rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes (sourceFirstDecoder p.evalCode) tape
        (tr.map fun row => row.2.take (V.msgBound x))
    let next (tape : Str) (tr : Transcript) := (V.next (V.view x tape tr)).take (V.msgBound x)
    let out (tape : Str) (tr : Transcript) := (V.output (V.view x tape tr)).bind decode
    left.length = 2*N → right.length = 2*N →
    leftTape.drop sourceBits = rightTape.drop sourceBits → log leftTape left = log rightTape right →
    nativeAcceptedWeightedEffect P (next leftTape) (out leftTape) (2*N) (V.rounds x-2*N) left weight =
      nativeAcceptedWeightedEffect P (next rightTape) (out rightTape) (2*N) (V.rounds x-2*N) right weight := by
  intro x plans p N sourceBits log next out hLeft hRight hTape hLog
  obtain ⟨hOutput,hNext⟩ := h lam C leftTape rightTape left right hLeft hRight hTape hLog
  apply nativeAcceptedWeightedEffect_congr_accepting_suffix
  · intro tail hLen hCan
    obtain ⟨extra,hExtra,hPass⟩ := hCan
    have hRawPass : (V.output (V.view x leftTape (left++tail++extra))).isSome = true := by
      unfold out at hPass
      cases he : V.output (V.view x leftTape (left++tail++extra)) with
      | none =>
        rw [he,Option.bind_none,Option.isSome_none] at hPass
        exact hPass
      | some _ => rfl
    exact congrArg (List.take (V.msgBound x)) (hNext tail hLen ⟨extra,hExtra,hRawPass⟩)
  · intro tail hLen
    exact congrArg (fun word : Option Str => word.bind decode) (hOutput tail hLen)

end QSampVerif.HNTest.NativeMeasurement

end


