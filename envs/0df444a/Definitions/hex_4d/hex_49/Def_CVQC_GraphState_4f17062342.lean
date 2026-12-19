-- Prove2me | Definitions.hex_4d.hex_49.Def_CVQC_GraphState_4f17062342
-- name    : CVQC_GraphState_4f17062342
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-19T11:21:24.184929+00:00
-- url     : https://prove2.me/theorems/4d497064-23bc-53bf-ba08-d091d15d9b1e
-- title:
--   Original Ranked Graph CCZ Common Budget
-- statement:
--   - **Original Ranked Graph CCZ Common Budget.** The original retained CCZ label on a ranked tape, expressed on the master chart's reference tape.
--
--   The corresponding formal source files are [Lem_QSampVerif_ProtocolOriginalRankedGraphCCZCommonBudget](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolOriginalRankedGraphCCZCommonBudget.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolOriginalRankedGraphCCZCommonBudget.lean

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

import Definitions.hex_f0.hex_90.Def_CVQC_Protocol_23bd4ba4ba
import Definitions.hex_62.hex_0e.Def_CVQC_GraphState_776d939768



set_option autoImplicit false
-- Keep the tape-specialized proofs out of Lean’s premise-selection export.
set_option linter.defProp false
set_option quotPrecheck false
set_option maxHeartbeats 210000
set_option maxRecDepth 14500
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript Distillation CCZInjection RealCompilerLayout
open FourRosterReplay
open scoped Classical Matrix

noncomputable section

attribute [local irreducible] protocolScale protocolPreparationJobs protocolPreparationFrontSetup preparationRosterPlans mbqcOriginalRosterCuts

private abbrev Rows (p : List MBQCCopyPlan) := Σ i : Fin p.length, Fin p[i].shape.rows
private abbrev Drop {A I : Type*} (e : A ↪ I) := {i : I // i ∉ Set.range e}

variable {Pprep : ℕ → TargetCircuit → Prover} {offset geometry physicalBase : Str → Str}
variable (hLayout : ProtocolNativePreparationLayoutSpec Pprep offset geometry physicalBase)
variable (family : ℕ → TargetCircuit → PublicSource) (b : ℕ) (suffix : Str → Str)
variable (lam : ℕ) (C : TargetCircuit) (refTape actTape : Str)
variable {P : Prover} {S : Type*} [Fintype S] [DecidableEq S] {cap start : ℕ} {p : List MBQCCopyPlan}

private abbrev boundary := (offset (commonInput lam C)).length
private abbrev level := TargetOriginalCodeLevel lam C
private abbrev depth := TargetOriginalTreeDepth lam C
private abbrev bits := protocolCoinPrecision (protocolScale lam C.encode.length)
private abbrev perm (tape : Str) := protocolPrivatePermutation lam C (boundary (offset := offset) lam C) tape
private abbrev tapesAt (tape : Str) := protocolPreparationRunTapes lam C (boundary (offset := offset) lam C) tape
private abbrev plans (tape : Str) := protocolRosterPlansFromTape lam C (boundary (offset := offset) lam C) tape
private abbrev replay (tape : Str) := protocolNativeOriginalGraph_geometryRoster hLayout family b suffix lam C tape
private abbrev selected (tape : Str) := protocolNativeOriginalGraph_selectedRows hLayout family b suffix lam C tape

variable (master : MBQCOriginalRankedGraphRecord P p S cap start)
variable (hRef : p.map MBQCCopyPlan.dimensions = (plans (offset := offset) lam C refTape).map MBQCCopyPlan.dimensions)
variable (hAct : p.map MBQCCopyPlan.dimensions = (plans (offset := offset) lam C actTape).map MBQCCopyPlan.dimensions)
variable (selectedMaster : OriginalRecordedSelectedRows lam C ↪ Rows p)
variable (hsRef : ∀ a, mbqcOriginalRosterGeometryRows hRef (selectedMaster a) = selected hLayout family b suffix lam C refTape a)
variable (hsAct : ∀ a, mbqcOriginalRosterGeometryRows hAct (selectedMaster a) = selected hLayout family b suffix lam C actTape a)

local notation "refRecord" => master.transport hRef
local notation "actRecord" => master.transport hAct
local notation "refCopies" => mbqcOriginalRosterGeometryCopies hRef
local notation "actCopies" => mbqcOriginalRosterGeometryCopies hAct
local notation "Kept" => {i : Fin p.length // refCopies i ∈ (replay hLayout family b suffix lam C refTape).originalRosterGraphCCZCopies}
local notation "RefLabel" =>
  (i : Kept) →
    (refRecord).GraphCopyClearLabel (selected hLayout family b suffix lam C refTape) (refCopies i.val)

/-- The original retained CCZ label on a ranked tape, expressed on the
master chart's reference tape. -/
abbrev originalRankedGraphCCZCommonLabel
    (d : MBQCOriginalDecodedWords (actRecord).width 0 (actRecord).count)
    (a : Drop (selected hLayout family b suffix lam C actTape) → Bool) :
    RefLabel :=
  originalRosterGraphCCZCommonLabel
    (v := level lam C) (d := depth lam C) (bits := bits lam C)
    (π := perm (offset := offset) lam C refTape) (π' := perm (offset := offset) lam C actTape)
    (jobs := protocolPreparationJobs lam C) (tapes := tapesAt (offset := offset) lam C refTape)
    (tapes' := tapesAt (offset := offset) lam C actTape)
    master (replay hLayout family b suffix lam C refTape) (replay hLayout family b suffix lam C actTape)
    hRef hAct selectedMaster hsRef hsAct (Equiv.refl _) d a

/-- An attained local label has reference decoded and discarded rows in
the same ranked graph chart. -/
def originalRankedGraphCCZLabel_reference
    (d : MBQCOriginalDecodedWords (actRecord).width 0 (actRecord).count)
    (a : Drop (selected hLayout family b suffix lam C actTape) → Bool) :=
  originalRosterGraphCCZLabelReference_onCommonChart
    (v := level lam C) (d := depth lam C) (bits := bits lam C)
    (π := perm (offset := offset) lam C refTape) (π' := perm (offset := offset) lam C actTape)
    (jobs := protocolPreparationJobs lam C) (tapes := tapesAt (offset := offset) lam C refTape)
    (tapes' := tapesAt (offset := offset) lam C actTape)
    master (replay hLayout family b suffix lam C refTape)
    (replay hLayout family b suffix lam C actTape) hRef hAct selectedMaster hsRef hsAct (Equiv.refl _) d a

variable (hCode : protocolPrivatePermutation lam C (boundary (offset := offset) lam C) refTape =
                 protocolPrivatePermutation lam C (boundary (offset := offset) lam C) actTape)
variable (hSelect : ∀ j,
  ((replay hLayout family b suffix lam C refTape).originalRosterJobLeaves j).selected =
    ((replay hLayout family b suffix lam C actTape).originalRosterJobLeaves j).selected)
variable (cp : ∀ i : Fin (plans (offset := offset) lam C refTape).length, 0 < (plans (offset := offset) lam C refTape)[i].shape.columns)
variable (cq : ∀ i : Fin (plans (offset := offset) lam C actTape).length, 0 < (plans (offset := offset) lam C actTape)[i].shape.columns)
variable (left right : MBQCOriginalRosterCoherentSide P.n (plans (offset := offset) lam C refTape) S 0)
variable (left' right' : MBQCOriginalRosterCoherentSide P.n (plans (offset := offset) lam C actTape) S 0)
variable (masterLeft masterRight : MBQCOriginalRosterCoherentSide P.n p S 0)
variable (hRefLeft : mbqcOriginalRosterGeometryCharacters hRef 0 masterLeft.charge = left.charge)
variable (hActLeft : mbqcOriginalRosterGeometryCharacters hAct 0 masterLeft.charge = left'.charge)
variable (hRefRight : mbqcOriginalRosterGeometryCharacters hRef 0 masterRight.charge = right.charge)
variable (hActRight : mbqcOriginalRosterGeometryCharacters hAct 0 masterRight.charge = right'.charge)
variable (l u : ℕ → Bool) (support : Finset (Fin p.length)) (phase : support → Fin 4)

local notation "refVector" =>
  copywisePolarizedVector support (fun i => (refRecord).copyVector cp l left (refCopies i))
    (fun i => (refRecord).copyVector cp u right (refCopies i)) phase
local notation "actVector" =>
  copywisePolarizedVector support (fun i => (actRecord).copyVector cq l left' (actCopies i))
    (fun i => (actRecord).copyVector cq u right' (actCopies i)) phase

include hCode hSelect hRefLeft hActLeft hRefRight hActRight in
/-- The retained CCZ graph mass bound on the actual ranked tape pair. -/
def originalRankedGraphCCZBudget_onCommonChart
    (keep : NativeFramedOutcomes (actRecord).width (actRecord).accepts 0 (actRecord).count → Prop)
    (z : RefLabel) :=
  let hl := originalRosterGraphCCZCharges_onCommonChart hRef hAct masterLeft left left' hRefLeft hActLeft
  let hr := originalRosterGraphCCZCharges_onCommonChart hRef hAct masterRight right right' hRefRight hActRight
  originalRosterGraphCCZBudget_onCommonChart
    (v := level lam C) (d := depth lam C) (bits := bits lam C)
    (π := perm (offset := offset) lam C refTape) (π' := perm (offset := offset) lam C actTape)
    (jobs := protocolPreparationJobs lam C) (tapes := tapesAt (offset := offset) lam C refTape)
    (tapes' := tapesAt (offset := offset) lam C actTape)
    master (replay hLayout family b suffix lam C refTape)
    (replay hLayout family b suffix lam C actTape) hRef hAct selectedMaster hsRef hsAct (Equiv.refl _)
    hCode hSelect cp cq left right left' right' hl hr l u support phase keep z

include hCode hSelect hRefLeft hActLeft hRefRight hActRight in
/-- The selected gated graph columns agree on both ranked tapes when
the retained local CCZ label agrees. -/
def originalRankedGraphCCZGatedColumn_onCommonChart
    (dl : MBQCOriginalDecodedWords (refRecord).width 0 (refRecord).count)
    (dr : MBQCOriginalDecodedWords (actRecord).width 0 (actRecord).count)
    (al : Drop (selected hLayout family b suffix lam C refTape) → Bool)
    (ar : Drop (selected hLayout family b suffix lam C actTape) → Bool)
    (hLabels : (fun i : Kept => (refRecord).graphCopyClearLabelOf
      (selected hLayout family b suffix lam C refTape) dl al (refCopies i.val)) =
        originalRankedGraphCCZCommonLabel hLayout family b suffix lam C refTape actTape master hRef hAct selectedMaster hsRef hsAct dr ar)
    (leaf : PreparationRosterLeaf (TargetOriginalTreeDepth lam C) (protocolPreparationJobs lam C))
    (hKind : (protocolPreparationJobs lam C)[leaf.1] = .ccz) :=
  let hl := originalRosterGraphCCZCharges_onCommonChart hRef hAct masterLeft left left' hRefLeft hActLeft
  let hr := originalRosterGraphCCZCharges_onCommonChart hRef hAct masterRight right right' hRefRight hActRight
  originalRosterGraphCCZGatedColumn_onCommonChart
    (v := level lam C) (d := depth lam C) (bits := bits lam C)
    (π := perm (offset := offset) lam C refTape) (π' := perm (offset := offset) lam C actTape)
    (jobs := protocolPreparationJobs lam C) (tapes := tapesAt (offset := offset) lam C refTape)
    (tapes' := tapesAt (offset := offset) lam C actTape)
    master (replay hLayout family b suffix lam C refTape)
    (replay hLayout family b suffix lam C actTape) hRef hAct selectedMaster hsRef hsAct (Equiv.refl _)
    hCode hSelect cp cq left right left' right' hl hr l u support phase dl dr al ar hLabels leaf hKind

end

end QSampVerif.HNTest.NativeMeasurement


