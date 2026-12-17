-- Prove2me | Definitions.hex_1b.hex_e3.Def_CVQC_Protocol_442e379f74
-- name    : CVQC_Protocol_442e379f74
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-17T02:56:26.949075+00:00
-- url     : https://prove2.me/theorems/1be3eec5-5049-5b96-a205-bbc2f538324d
-- title:
--   Roster From Tape
-- statement:
--   - **Roster From Tape.** Tape interval after the shared permutation for each public roster entry.
--   - **Preparation Reveal.** Request one leaf count from the public run header, using the actual resource kind to distinguish four-ary and fourteen-ary trees.
--   - **Selected Roster Facts.** The typed public reveal rows of the actual private plan, with the selected leaves listed in their original copy order.
--   - **Selected Resource Handoff.** Convert the accepted front's chronological terminal bank into the ordered authenticated leaves of every distillation tree in the target.
--
--   The corresponding formal source files are [Lem_QSampVerif_ProtocolRosterFromTape](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolRosterFromTape.lean), [Lem_QSampVerif_ProtocolPreparationReveal](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolPreparationReveal.lean), [Lem_QSampVerif_ProtocolSelectedRosterFacts](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolSelectedRosterFacts.lean), [Lem_QSampVerif_ProtocolSelectedResourceHandoff](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolSelectedResourceHandoff.lean), [Lem_QSampVerif_ProtocolSelectedLeafPlacement](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolSelectedLeafPlacement.lean), [Lem_QSampVerif_ProtocolSelectedJobSeparation](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolSelectedJobSeparation.lean), [Lem_QSampVerif_ProtocolGadgetTerminalCNOT](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolGadgetTerminalCNOT.lean), [Lem_QSampVerif_ProtocolDistillationTreePrograms](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolDistillationTreePrograms.lean), [Lem_QSampVerif_ProtocolPrivatePermutationTable](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolPrivatePermutationTable.lean), [Lem_QSampVerif_ProtocolAuthenticatedHandoff](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolAuthenticatedHandoff.lean), [Lem_QSampVerif_ProtocolDistillationOrderTable](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolDistillationOrderTable.lean), [Lem_QSampVerif_ProtocolFrontPrivateConfig](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolFrontPrivateConfig.lean), [Lem_QSampVerif_ProtocolFrontVerifier](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolFrontVerifier.lean), [Lem_QSampVerif_ProtocolGadgetTerminalProgram](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolGadgetTerminalProgram.lean), [Lem_QSampVerif_ProtocolPreparationRevealCap](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolPreparationRevealCap.lean), [Lem_QSampVerif_ProtocolLivePreparedRoster](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolLivePreparedRoster.lean), [Lem_QSampVerif_ProtocolPreparationCoinLaw](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolPreparationCoinLaw.lean), [Lem_QSampVerif_ProtocolExactPreparationRoster](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolExactPreparationRoster.lean), [Lem_QSampVerif_ProtocolOriginalRankedTrapCoins](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolOriginalRankedTrapCoins.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolRosterFromTape.lean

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

import Definitions.hex_b2.hex_62.Def_CVQC_Protocol_951c089fea
import Definitions.hex_90.hex_4d.Def_CVQC_Compiler_51be4d0eb5
import Definitions.hex_ba.hex_ea.Def_CVQC_Protocol_c597aab93d
import Definitions.hex_5c.hex_5f.Def_CVQC_StatePreparation_f7ccdb0102
import Definitions.hex_51.hex_cd.Def_CVQC_QuantumCircuits_6600a8c027
import Definitions.hex_35.hex_04.Def_CVQC_QuantumCircuits_624fbfab21
import Definitions.hex_fd.hex_eb.Def_CVQC_QuantumCircuits_949a55f791
import Definitions.hex_60.hex_31.Def_CVQC_QuantumCircuits_0d10a08110
import Definitions.hex_3b.hex_56.Def_CVQC_QuantumCircuits_2b9cc2fa15


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolRosterFromTape


set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic HNTest

def protocolPermutationTape (lam : ℕ) (C : TargetCircuit) (first : ℕ) (raw : Str) :
    Qubits ((3*7^Nat.clog 3 ((protocolScale lam C.encode.length)^3))*
      (2*(3*7^Nat.clog 3 ((protocolScale lam C.encode.length)^3))+
        HNTest.NativeMeasurement.protocolCoinPrecision (protocolScale lam C.encode.length))) :=
  fun i => raw.getD (first+i.val) false

/-- Tape interval after the shared permutation for each public roster entry. -/
def protocolPreparationRunTapes (lam : ℕ) (C : TargetCircuit) (first : ℕ) (raw : Str) : List Str :=
  (indexedTapeSegments first (protocolPreparationCoinWidths lam C) raw).tail

/-- The roster reconstructed from the original common input and the
verifier's full tape, after its source, pad, and measurement-mask prefix. -/
noncomputable def protocolRosterPlansFromTape (lam : ℕ) (C : TargetCircuit) (first : ℕ) (raw : Str) :
    List MBQCCopyPlan :=
  let μ := protocolScale lam C.encode.length
  let v := Nat.clog 3 (μ^3)
  let ell := Nat.clog 2 (μ^3+2*(8*μ)+1)
  let bits := HNTest.NativeMeasurement.protocolCoinPrecision μ
  let n := 3*7^v
  let π := priorityOrder (priorityTapeEquiv n (2*n+bits) (protocolPermutationTape lam C first raw))
  preparationRosterPlans v ell bits π (protocolPreparationJobs lam C) (protocolPreparationRunTapes lam C first raw)

private theorem cvqcPrivate1_protocolPreparationTapeSegments (lam : ℕ) (C : TargetCircuit) (first : ℕ) (raw : Str) :
    let ss := indexedTapeSegments first (protocolPreparationCoinWidths lam C) raw
    ss = List.ofFn (protocolPermutationTape lam C first raw) :: ss.tail := by
  intro ss
  dsimp only [ss,indexedTapeSegments]
  rw [show protocolPreparationCoinWidths lam C =
    (3*7^Nat.clog 3 ((protocolScale lam C.encode.length)^3))*
      (2*(3*7^Nat.clog 3 ((protocolScale lam C.encode.length)^3))+
        HNTest.NativeMeasurement.protocolCoinPrecision (protocolScale lam C.encode.length)) ::
      (protocolPreparationJobs lam C).map (fun k => preparationRunCoinWidth k
        (Nat.clog 2 ((protocolScale lam C.encode.length)^3+2*(8*protocolScale lam C.encode.length)+1))
        (HNTest.NativeMeasurement.protocolCoinPrecision (protocolScale lam C.encode.length))) from rfl]
  simp only [List.ofFn_succ,List.tail_cons]
  rfl

theorem protocolPreparationRunTapes_length (lam : ℕ) (C : TargetCircuit) (first : ℕ) (raw : Str) :
    (protocolPreparationRunTapes lam C first raw).length =
      (protocolPreparationJobs lam C).length := by
  simp [protocolPreparationRunTapes,indexedTapeSegments,protocolPreparationCoinWidths]

theorem protocolRosterPlansFromTape_valid (lam : ℕ) (C : TargetCircuit) (first : ℕ) (raw : Str) :
    ∀ p ∈ protocolRosterPlansFromTape lam C first raw,p.Valid := by
  intro p hp
  exact preparationRosterPlans_valid _ _ _ _ _ _ p hp

theorem protocolRosterPlansFromTape_geometry (lam : ℕ) (C : TargetCircuit) (first : ℕ) (raw : Str) :
    (protocolRosterPlansFromTape lam C first raw).map MBQCCopyPlan.dimensions = protocolPreparationGeometry lam C := by
  exact preparationRosterPlans_geometry _ _ _ _ _ _ (protocolPreparationRunTapes_length lam C first raw).symm

private theorem cvqcPrivate1_mbqcPlans_columns_of_dimensions (plans : List MBQCCopyPlan) (ds : List MBQCDimensions)
    (hGeo : plans.map MBQCCopyPlan.dimensions = ds) (hPos : ∀ d ∈ ds, 0 < d.2) :
    ∀ i : Fin plans.length, 0 < plans[i].shape.columns := by
  intro i
  have hi : plans[i].dimensions ∈ ds := hGeo ▸ List.mem_map_of_mem (f := MBQCCopyPlan.dimensions) (List.getElem_mem i.isLt)
  exact hPos _ hi

/-- Every original graph copy has a last column, uniformly in the
decoded private rank and color tape. -/
theorem protocolRosterPlansFromTape_columns_pos (lam : ℕ) (C : TargetCircuit) (first : ℕ) (raw : Str) :
    let plans := protocolRosterPlansFromTape lam C first raw
    ∀ i : Fin plans.length, 0 < plans[i].shape.columns := by
  intro plans
  refine cvqcPrivate1_mbqcPlans_columns_of_dimensions plans (protocolPreparationGeometry lam C) (protocolRosterPlansFromTape_geometry lam C first raw) ?_
  intro dims h
  unfold protocolPreparationGeometry preparationGeometry at h
  obtain ⟨k,_,hk⟩ := List.mem_flatMap.mp h
  rw [List.eq_of_mem_replicate hk]
  simp [PreparationTreeKind.dimensions]

theorem protocolAuthLevel_positive (lam : ℕ) (C : TargetCircuit) :
    1 ≤ Nat.clog 3 ((protocolScale lam C.encode.length)^3) := by
  have hLog : 0 < Nat.clog 2 (C.encode.length+2) := Nat.clog_pos (by decide) (by omega)
  have hμ : 2 ≤ protocolScale lam C.encode.length := by unfold protocolScale; omega
  exact (authentication_code_parameter_bounds _ hμ).1

/-- Serialize the public job roster together with its disjoint private
run intervals and the single shared permutation tape. -/
theorem protocolRosterInputFromTape_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ lam C first (raw : Str),
      let μ := protocolScale lam C.encode.length
      let v := Nat.clog 3 (μ^3)
      let ell := Nat.clog 2 (μ^3+2*(8*μ)+1)
      let bits := HNTest.NativeMeasurement.protocolCoinPrecision μ
      let js := protocolPreparationJobs lam C
      let header := tup [runPlanHeader v ell bits,List.ofFn (protocolPermutationTape lam C first raw)]
      f (tup [commonInput lam C,unary first,raw]) =
        tup [header,preparationJobsCode js,tup (protocolPreparationRunTapes lam C first raw),unary js.length] := by
  obtain ⟨header,hHeader,hh⟩ := protocolPreparationTapeHeader_polytime
  obtain ⟨widths,hWidths,hw⟩ := protocolPreparationCoinWidths_polytime
  obtain ⟨jobs,hJobs,hj⟩ := protocolPreparationJobs_polytime
  obtain ⟨count,hCount,hc⟩ := framedListLength_polytime
  obtain ⟨split,hSplit,hs⟩ := indexedTapeSegments_polytime
  obtain ⟨firstField,hFirst,hf⟩ := TupleFieldEmitter.extractField_polytime 0
  obtain ⟨tail,hTail,ht⟩ := framedListTail_polytime
  choose field hField hF using (fun j : Fin 3 => tupField_polytime j)
  let widthWord := widths ∘ field 0
  let jobWord := jobs ∘ field 0
  let jobCount := count ∘ jobWord
  have hWidthWord : PolyTimeComputable widthWord := hWidths.comp (hField 0)
  have hJobWord : PolyTimeComputable jobWord := hJobs.comp (hField 0)
  have hJobCount : PolyTimeComputable jobCount := hCount.comp hJobWord
  let segments (w : Str) := split (tup [field 1 w,widthWord w,field 2 w,count (widthWord w)])
  have hSegments : PolyTimeComputable segments := by
    apply hSplit.comp
    apply tuple_polytime [field 1,widthWord,field 2,count ∘ widthWord]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact hField 1
    · exact hWidthWord
    · exact hField 2
    · exact hCount.comp hWidthWord
  let πTape := firstField ∘ segments
  have hπTape : PolyTimeComputable πTape := hFirst.comp hSegments
  let runs (w : Str) := tail (tup [segments w,jobCount w])
  have hRuns : PolyTimeComputable runs := hTail.comp (hSegments.tup2 hJobCount)
  let planHeader (w : Str) := tup [header (field 0 w),πTape w]
  have hPlanHeader : PolyTimeComputable planHeader := (hHeader.comp (hField 0)).tup2 hπTape
  refine ⟨fun w => tup [planHeader w,jobWord w,runs w,jobCount w],?_,?_⟩
  · apply tuple_polytime [planHeader,jobWord,runs,jobCount]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact hPlanHeader
    · exact hJobWord
    · exact hRuns
    · exact hJobCount
  · intro lam C first raw μ v ell bits js h
    let tape := protocolPermutationTape lam C first raw
    let ss := indexedTapeSegments first (protocolPreparationCoinWidths lam C) raw
    let w := tup [commonInput lam C,unary first,raw]
    have h0 : field 0 w = commonInput lam C := hF 0 ![commonInput lam C,unary first,raw]
    have h1 : field 1 w = unary first := hF 1 ![commonInput lam C,unary first,raw]
    have h2 : field 2 w = raw := hF 2 ![commonInput lam C,unary first,raw]
    have hWidth : widthWord w = tup ((protocolPreparationCoinWidths lam C).map unary) := by
      change widths (field 0 w) = _
      rw [h0,hw]
    have hJob : jobWord w = preparationJobsCode js := by
      change jobs (field 0 w) = _
      rw [h0,hj]
    have hJobN : jobCount w = unary js.length := by
      change count (jobWord w) = _
      rw [hJob,preparationJobsCode,hc,List.length_map]
    have hSn : count (widthWord w) = unary (protocolPreparationCoinWidths lam C).length := by
      rw [hWidth,hc,List.length_map]
    have hSegmentsEq : segments w = tup (List.ofFn tape :: ss.tail) := by
      change split (tup [field 1 w,widthWord w,field 2 w,count (widthWord w)]) = _
      rw [h1,h2,hSn,hWidth,hs]
      exact congrArg tup (cvqcPrivate1_protocolPreparationTapeSegments lam C first raw)
    have hπEq : πTape w = List.ofFn tape := by
      change firstField (segments w) = _
      rw [hSegmentsEq,show tup (List.ofFn tape::ss.tail) = tup [] ++ selfDelim (List.ofFn tape) ++ tup ss.tail by
        simp only [tup,List.flatMap_cons,List.flatMap_nil,List.nil_append]]
      exact hf [] rfl (List.ofFn tape) (tup ss.tail)
    have hTapes : ss.tail.length = js.length := protocolPreparationRunTapes_length lam C first raw
    have hRunsEq : runs w = tup ss.tail := by
      change tail (tup [segments w,jobCount w]) = _
      rw [hSegmentsEq,hJobN,← hTapes,ht]
    have hHead : planHeader w = tup [runPlanHeader v ell bits,List.ofFn tape] := by
      change tup [header (field 0 w),πTape w] = _
      rw [h0,hh,hπEq]
      rfl
    change tup [planHeader w,jobWord w,runs w,jobCount w] = _
    rw [hHead,hJob,hRunsEq,hJobN]
    rfl

/-- Generate the complete verifier-only plan table from the original
common input, the tape boundary, and the original tape. -/
theorem protocolRosterPlansFromTape_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ lam C first (raw : Str),
      f (tup [commonInput lam C,unary first,raw]) =
        tup ((protocolRosterPlansFromTape lam C first raw).map MBQCCopyPlan.encode) := by
  obtain ⟨input,hInput,hi⟩ := protocolRosterInputFromTape_polytime
  obtain ⟨plans,hPlans,hp⟩ := preparationRosterPlans_polytime
  refine ⟨plans ∘ input,hPlans.comp hInput,?_⟩
  intro lam C first raw
  change plans (input (tup [commonInput lam C,unary first,raw])) = _
  rw [hi]
  exact hp _ (protocolAuthLevel_positive lam C) _ _ (protocolPermutationTape lam C first raw) _ _
    (protocolPreparationRunTapes_length lam C first raw).symm

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolPreparationReveal


set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic HNTest

/-- Request one leaf count from the public run header, using the actual
resource kind to distinguish four-ary and fourteen-ary trees. -/
private theorem cvqcPrivate2_preparationRevealCount_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ v ell bits k, f (tup [runPlanHeader v ell bits,PreparationTreeKind.code k]) = unary (k.realCopies ell) := by
  obtain ⟨kind,hKind,hk⟩ := preparationKindData_polytime
  obtain ⟨pick,hPick,hp⟩ := unaryTupleLookup_polytime
  choose outer hOuter hO using (fun i : Fin 2 => tupField_polytime i)
  choose field hField hF using (fun i : Fin 4 => tupField_polytime i)
  obtain ⟨flag,hFlag,hs⟩ := tupField_polytime (2 : Fin 3)
  let index := flag ∘ kind ∘ outer 1
  have hIndex : PolyTimeComputable index := hFlag.comp (hKind.comp (hOuter 1))
  let choices (w : Str) := tup [field 2 (outer 0 w),field 3 (outer 0 w)]
  have hChoices : PolyTimeComputable choices := ((hField 2).comp (hOuter 0)).tup2 ((hField 3).comp (hOuter 0))
  refine ⟨fun w => pick (tup [index w,choices w]),hPick.comp (hIndex.tup2 hChoices),?_⟩
  intro v ell bits k
  let h := runPlanHeader v ell bits
  let w := tup [h,k.code]
  have h0 : outer 0 w = h := hO 0 ![h,k.code]
  have h1 : outer 1 w = k.code := hO 1 ![h,k.code]
  let data : Fin 4 → Str := ![unary (7^v),unary bits,unary (4^ell),unary (14^ell)]
  have hChoice : choices w = tup [unary (4^ell),unary (14^ell)] := by
    change tup [field 2 (outer 0 w),field 3 (outer 0 w)] = _
    rw [h0,show field 2 h = unary (4^ell) from hF 2 data,show field 3 h = unary (14^ell) from hF 3 data]
  have hIndexEq : index w = unary (if k = .ccz then 1 else 0) := by
    change flag (kind (outer 1 w)) = _
    rw [h1,hk]
    exact hs (fun i => unary (preparationKindData k i))
  change pick (tup [index w,choices w]) = _
  rw [hIndexEq,hChoice,hp _ _ (by split <;> simp)]
  cases k <;> rfl

/-- The reveal packet for one run uses the plan compiler and the selected
positions of that very plan. -/
private theorem cvqcPrivate2_preparationRunRevealFromWord_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ k v, 1 ≤ v → ∀ ell bits (raw : Str) (πTape : Qubits ((3*7^v)*(2*(3*7^v)+bits))),
      let π := priorityOrder (priorityTapeEquiv (3*7^v) (2*(3*7^v)+bits) πTape)
      let tape := preparationRunTapeFromWord k ell bits raw
      f (tup [tup [runPlanHeader v ell bits,List.ofFn πTape],tup [k.code,raw]]) =
        mbqcRunReveal (k.realCopies ell) (preparationRunPlans v π tape) := by
  obtain ⟨count,hCount,hc⟩ := cvqcPrivate2_preparationRevealCount_polytime
  obtain ⟨run,hRun,hr⟩ := preparationRunPlanDispatch_polytime
  obtain ⟨reveal,hReveal,hs⟩ := mbqcRunReveal_polytime
  choose field hField hF using (fun i : Fin 2 => tupField_polytime i)
  let needs (w : Str) := count (tup [field 0 (field 0 w),field 0 (field 1 w)])
  have hNeeds : PolyTimeComputable needs := hCount.comp
    (((hField 0).comp (hField 0)).tup2 ((hField 0).comp (hField 1)))
  refine ⟨fun w => reveal (tup [needs w,run w]),hReveal.comp (hNeeds.tup2 hRun),?_⟩
  intro k v hv ell bits raw πTape π tape
  let h := runPlanHeader v ell bits
  let a := tup [h,List.ofFn πTape]
  let z := tup [k.code,raw]
  let w := tup [a,z]
  have h0 : field 0 w = a := hF 0 ![a,z]
  have h1 : field 1 w = z := hF 1 ![a,z]
  have hNeed : needs w = unary (k.realCopies ell) := by
    change count (tup [field 0 (field 0 w),field 0 (field 1 w)]) = _
    rw [h0,h1,show field 0 a = h from hF 0 ![h,List.ofFn πTape],show field 0 z = k.code from hF 0 ![k.code,raw],hc]
  change reveal (tup [needs w,run w]) = _
  rw [hNeed,show run w = tup ((preparationRunPlans v π tape).map MBQCCopyPlan.encode) from hr k v hv ell bits raw πTape]
  exact hs _ _ (preparationRunPlans_realPositions v π tape).ge

/-- Each row opens the real copies of the matching job in the order in
which those copies supply the authenticated distillation leaves. -/
noncomputable def preparationRosterReveals (v ell bits : ℕ) (π : Equiv.Perm (Fin (3*7^v)))
    (jobs : List PreparationTreeKind) (tapes : List Str) : List Str :=
  (jobs.zip tapes).map fun p => mbqcRunReveal (p.1.realCopies ell)
    (preparationRunPlans v π (preparationRunTapeFromWord p.1 ell bits p.2))

private theorem cvqcPrivate2_preparationRosterRevealWord_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ v, 1 ≤ v → ∀ ell bits
      (πTape : Qubits ((3*7^v)*(2*(3*7^v)+bits))) (jobs : List PreparationTreeKind) (tapes : List Str),
      jobs.length = tapes.length →
      let π := priorityOrder (priorityTapeEquiv (3*7^v) (2*(3*7^v)+bits) πTape)
      f (tup [tup [runPlanHeader v ell bits,List.ofFn πTape],preparationJobsCode jobs,tup tapes,unary jobs.length]) =
        tup (preparationRosterReveals v ell bits π jobs tapes) := by
  obtain ⟨reveal,hReveal,hr⟩ := cvqcPrivate2_preparationRunRevealFromWord_polytime
  obtain ⟨f,hf,h⟩ := preparationRosterRows_polytime (StringTransducers.selfDelim_polytime.comp hReveal)
  refine ⟨f,hf,?_⟩
  intro v hv ell bits πTape jobs tapes hLen π
  rw [h _ _ _ hLen]
  simp only [Function.comp_apply]
  rw [List.flatMap_congr (fun p _ => congrArg selfDelim (hr p.1 v hv ell bits p.2 πTape))]
  simp only [tup,preparationRosterReveals,List.flatMap_map]
  rfl

noncomputable def protocolPreparationReveal (lam : ℕ) (C : TargetCircuit) (first : ℕ) (raw : Str) : Str :=
  let μ := protocolScale lam C.encode.length
  let v := Nat.clog 3 (μ^3)
  let ell := Nat.clog 2 (μ^3+2*(8*μ)+1)
  let bits := NativeMeasurement.protocolCoinPrecision μ
  let π := priorityOrder (priorityTapeEquiv (3*7^v) (2*(3*7^v)+bits) (protocolPermutationTape lam C first raw))
  tup (preparationRosterReveals v ell bits π (protocolPreparationJobs lam C) (protocolPreparationRunTapes lam C first raw))

/-- Emit the entire real-copy and leaf assignment message from the same
private tape and boundary used by the verifier's preparation plans. -/
theorem protocolPreparationReveal_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ lam C first raw, f (tup [commonInput lam C,unary first,raw]) = protocolPreparationReveal lam C first raw := by
  obtain ⟨input,hInput,hi⟩ := protocolRosterInputFromTape_polytime
  obtain ⟨reveal,hReveal,hr⟩ := cvqcPrivate2_preparationRosterRevealWord_polytime
  refine ⟨reveal ∘ input,hReveal.comp hInput,?_⟩
  intro lam C first raw
  change reveal (input (tup [commonInput lam C,unary first,raw])) = _
  rw [hi]
  exact hr _ (protocolAuthLevel_positive lam C) _ _ (protocolPermutationTape lam C first raw) _ _
    (protocolPreparationRunTapes_length lam C first raw).symm

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolSelectedRosterFacts


set_option autoImplicit false
set_option maxHeartbeats 1700000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval HNTest

/-- The typed public reveal rows of the actual private plan, with the
selected leaves listed in their original copy order. -/
noncomputable def preparationRosterRevealRows (v ell bits : ℕ) (π : Equiv.Perm (Fin (3*7^v)))
    (jobs : List PreparationTreeKind) (tapes : List Str) : List PreparationRevealRow :=
  (jobs.zip tapes).map fun p =>
    let plans := preparationRunPlans v π (preparationRunTapeFromWord p.1 ell bits p.2)
    (mbqcRealMask plans,mbqcRealPositions plans)

theorem preparationRosterReveals_eq (v ell bits : ℕ) (π : Equiv.Perm (Fin (3*7^v)))
    (jobs : List PreparationTreeKind) (tapes : List Str) :
    preparationRosterReveals v ell bits π jobs tapes =
      (preparationRosterRevealRows v ell bits π jobs tapes).map preparationRevealRowCode := by
  simp only [preparationRosterReveals,preparationRosterRevealRows,List.map_map]
  apply List.map_congr_left
  intro p _
  exact preparationRunPlans_revealsEveryReal v π (preparationRunTapeFromWord p.1 ell bits p.2)

theorem preparationRosterRevealRows_length (v ell bits : ℕ) (π : Equiv.Perm (Fin (3*7^v)))
    (jobs : List PreparationTreeKind) (tapes : List Str) (hLen : jobs.length = tapes.length) :
    (preparationRosterRevealRows v ell bits π jobs tapes).length = jobs.length := by
  simp [preparationRosterRevealRows,hLen]

private theorem cvqcPrivate3_preparationRosterRevealRows_masks (v ell bits : ℕ) (π : Equiv.Perm (Fin (3*7^v)))
    (jobs : List PreparationTreeKind) (tapes : List Str) (hLen : jobs.length = tapes.length) :
    (preparationRosterRevealRows v ell bits π jobs tapes).map (fun p => p.1.length) = jobs.map (fun k => k.copies ell) := by
  induction jobs generalizing tapes with
  | nil => rfl
  | cons k ks ih =>
    cases tapes with
    | nil => simp at hLen
    | cons raw rest =>
      have hTail : ks.length = rest.length := by simpa only [List.length_cons,Nat.add_right_cancel_iff] using hLen
      let plans := preparationRunPlans v π (preparationRunTapeFromWord k ell bits raw)
      have hHead : (mbqcRealMask plans).length = k.copies ell := (List.length_map ..).trans List.length_ofFn
      change (mbqcRealMask plans).length :: (preparationRosterRevealRows v ell bits π ks rest).map (fun p => p.1.length) = _
      rw [hHead,ih rest hTail]
      rfl

theorem preparationRevealCopyOffset_eq (v ell bits : ℕ) (π : Equiv.Perm (Fin (3*7^v)))
    (jobs : List PreparationTreeKind) (tapes : List Str) (hLen : jobs.length = tapes.length) (i : ℕ) :
    preparationRevealCopyOffset (preparationRosterRevealRows v ell bits π jobs tapes) i =
      ((jobs.take i).map fun k => k.copies ell).sum := by
  unfold preparationRevealCopyOffset
  rw [List.map_take,cvqcPrivate3_preparationRosterRevealRows_masks v ell bits π jobs tapes hLen,← List.map_take]

/-- A selected copy stays within its own original preparation job. -/
theorem preparationRosterRevealRows_selected (v ell bits : ℕ) (π : Equiv.Perm (Fin (3*7^v)))
    (jobs : List PreparationTreeKind) (tapes : List Str) (hLen : jobs.length = tapes.length)
    (i : Fin jobs.length) (j : ℕ)
    (hj : j ∈ ((preparationRosterRevealRows v ell bits π jobs tapes).getD i.val ([],[])).2) :
    j < jobs[i].copies ell := by
  have hi : i.val < tapes.length := hLen ▸ i.isLt
  let qp := preparationRunPlans v π (preparationRunTapeFromWord jobs[i] ell bits tapes[i.val])
  have hZip : (jobs.zip tapes)[i.val]? = some (jobs[i],tapes[i.val]) :=
    List.getElem?_zip_eq_some.mpr ⟨List.getElem?_eq_getElem i.isLt,List.getElem?_eq_getElem hi⟩
  have hRow : (preparationRosterRevealRows v ell bits π jobs tapes).getD i.val ([],[]) = (mbqcRealMask qp,mbqcRealPositions qp) := by
    rw [List.getD_eq_getElem?_getD]
    simp only [preparationRosterRevealRows,List.getElem?_map,hZip]
    rfl
  rw [hRow] at hj
  have hRange := List.mem_range.mp (List.mem_filter.mp hj).1
  exact hRange.trans_le (show qp.length ≤ jobs[i].copies ell from List.length_ofFn.le)

private theorem cvqcPrivate3_preparationGeometry_length (v ell : ℕ) (jobs : List PreparationTreeKind) :
    (preparationGeometry v ell jobs).length = (jobs.map fun k => k.copies ell).sum := by
  simp only [preparationGeometry,List.length_flatMap,List.length_replicate]

/-- A local leaf index maps to the correct public copy geometry even when
other resource kinds occupy the preceding runs. -/
theorem preparationGeometry_at_run (v ell : ℕ) (jobs : List PreparationTreeKind) (i : Fin jobs.length)
    (j : ℕ) (hj : j < jobs[i].copies ell) :
    (preparationGeometry v ell jobs)[((jobs.take i.val).map fun k => k.copies ell).sum+j]? = some (jobs[i].dimensions v) := by
  let start := ((jobs.take i.val).map fun k => k.copies ell).sum
  let earlier := preparationGeometry v ell (jobs.take i.val)
  let this := List.replicate (jobs[i].copies ell) (jobs[i].dimensions v)
  let later := preparationGeometry v ell (jobs.drop (i.val+1))
  have hJobs : jobs.take i.val ++ jobs[i] :: jobs.drop (i.val+1) = jobs := by
    calc
      _ = jobs.take (i.val+1) ++ jobs.drop (i.val+1) := by
        rw [List.take_succ_eq_append_getElem i.isLt,List.append_assoc,List.singleton_append]
        rfl
      _ = jobs := List.take_append_drop ..
  have hParts : preparationGeometry v ell jobs = earlier ++ this ++ later := by
    conv_lhs => rw [← hJobs]
    simp only [earlier,this,later,preparationGeometry,List.flatMap_append,List.flatMap_cons,List.append_assoc]
  have hBefore : earlier.length = start := cvqcPrivate3_preparationGeometry_length v ell (jobs.take i.val)
  have hThis : this.length = jobs[i].copies ell := List.length_replicate
  change (preparationGeometry v ell jobs)[start+j]? = _
  rw [hParts,List.append_assoc,List.getElem?_append_right (by omega),hBefore,Nat.add_sub_cancel_left,
    List.getElem?_append_left (hThis.symm ▸ hj)]
  simp only [this,List.getElem?_replicate,if_pos hj]

private theorem cvqcPrivate3_mbqcVerifierCopies_dimensions (start : ℕ) (plans : List MBQCCopyPlan) :
    (mbqcVerifierCopies 0 0 start plans).map (fun p => (p.layout.rows,p.layout.columns)) = plans.map MBQCCopyPlan.dimensions := by
  apply List.ext_getElem
  · simp
  · intro i hi _
    have h : i < plans.length := by simpa only [List.length_map,mbqcVerifierCopies_length] using hi
    simp only [List.getElem_map]
    rw [mbqcVerifierCopies_at _ _ _ _ _ h]
    rfl

private theorem cvqcPrivate3_terminalSlice_fits {copies : List MBQCVerifierCopy} (i : ℕ) (hi : i < copies.length)
    (hCol : 0 < copies[i].layout.columns) :
    mbqcTerminalKeyIndex copies i 0+copies[i].layout.rows ≤ (copies.map MBQCVerifierCopy.terminalRounds).sum := by
  let ns := copies.map MBQCVerifierCopy.terminalRounds
  have hN : i < ns.length := by simpa only [ns,List.length_map] using hi
  have hAt : ns[i] = copies[i].layout.rows := by
    simp only [ns,List.getElem_map,MBQCVerifierCopy.terminalRounds,if_pos hCol]
  have hSum : (ns.take (i+1)).sum ≤ ns.sum := by
    conv_rhs => rw [← List.take_append_drop (i+1) ns]
    rw [List.sum_append]
    exact Nat.le_add_right _ _
  rw [List.take_succ_eq_append_getElem hN,List.sum_append,List.sum_singleton,hAt] at hSum
  simpa only [mbqcTerminalKeyIndex,Nat.add_zero] using hSum

/-- Every announced leaf has the right shape, physical address space,
and slice in the chronological terminal Pauli bank. -/
theorem preparationRosterSelected_fits (v ell bits base n start : ℕ) (π : Equiv.Perm (Fin (3*7^v)))
    (jobs : List PreparationTreeKind) (tapes : List Str) (keys : List Str)
    (hLen : jobs.length = tapes.length)
    (hData : base + mbqcPlanVertices (preparationRosterPlans v ell bits π jobs tapes) ≤ n)
    (hKeys : ((mbqcVerifierCopies 0 0 start (preparationRosterPlans v ell bits π jobs tapes)).map
        MBQCVerifierCopy.terminalRounds).sum ≤ keys.length) :
    let plans := preparationRosterPlans v ell bits π jobs tapes
    let copies := mbqcVerifierCopies 0 0 start plans
    let rows := preparationRosterRevealRows v ell bits π jobs tapes
    ∀ (i : Fin jobs.length) j, j ∈ (rows.getD i.val ([],[])).2 →
      let pos := preparationRevealCopyOffset rows i.val+j
      ∃ h : pos < copies.length,
        let p := copies[pos]'h
        (p.layout.rows,p.layout.columns) = jobs[i].dimensions v ∧
        base+p.layout.firstVertex+p.layout.columns*p.layout.rows ≤ n ∧
        mbqcTerminalKeyIndex copies pos 0+p.layout.rows ≤ keys.length := by
  intro plans copies rows i j hj pos
  have hLocal := preparationRosterRevealRows_selected v ell bits π jobs tapes hLen i j hj
  have hOffset := preparationRevealCopyOffset_eq v ell bits π jobs tapes hLen i.val
  have hGeometry := preparationGeometry_at_run v ell jobs i j hLocal
  rw [← hOffset] at hGeometry
  have hDims : copies.map (fun p => (p.layout.rows,p.layout.columns)) = preparationGeometry v ell jobs :=
    (cvqcPrivate3_mbqcVerifierCopies_dimensions start plans).trans (preparationRosterPlans_geometry v ell bits π jobs tapes hLen)
  have hAt : (copies.map (fun p => (p.layout.rows,p.layout.columns)))[pos]? = some (jobs[i].dimensions v) := by
    rw [hDims]
    exact hGeometry
  obtain ⟨h' ,hShape⟩ := List.getElem?_eq_some_iff.mp hAt
  have h : pos < copies.length := by simpa only [List.length_map] using h'
  have hp : copies[pos] ∈ copies := List.getElem_mem h
  have hb : copies[pos].layout.firstVertex+copies[pos].layout.columns*copies[pos].layout.rows ≤ mbqcPlanVertices plans :=
    (mbqcVerifierCopies_bounded start plans _ hp).1
  have hShape' : (copies[pos].layout.rows,copies[pos].layout.columns) = jobs[i].dimensions v := by
    simpa only [List.getElem_map] using hShape
  have hCols : 0 < copies[pos].layout.columns := by
    rw [show copies[pos].layout.columns = (jobs[i].dimensions v).2 from congrArg Prod.snd hShape']
    simp [PreparationTreeKind.dimensions]
  have hSpace : base+mbqcPlanVertices plans ≤ n := hData
  have hFit := (Nat.add_le_add_left hb base).trans hSpace
  exact ⟨h,hShape',by simpa only [Nat.add_assoc] using hFit,(cvqcPrivate3_terminalSlice_fits pos h hCols).trans hKeys⟩

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolSelectedResourceHandoff


set_option autoImplicit false
set_option maxHeartbeats 1700000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic HNTest

noncomputable def protocolPreparationRevealRows (lam : ℕ) (C : TargetCircuit) (first : ℕ) (raw : Str) : List PreparationRevealRow :=
  let μ := protocolScale lam C.encode.length
  let v := Nat.clog 3 (μ^3)
  let ell := Nat.clog 2 (μ^3+2*(8*μ)+1)
  let bits := NativeMeasurement.protocolCoinPrecision μ
  let π := priorityOrder (priorityTapeEquiv (3*7^v) (2*(3*7^v)+bits) (protocolPermutationTape lam C first raw))
  preparationRosterRevealRows v ell bits π (protocolPreparationJobs lam C) (protocolPreparationRunTapes lam C first raw)

theorem protocolPreparationReveal_eq (lam : ℕ) (C : TargetCircuit) (first : ℕ) (raw : Str) :
    protocolPreparationReveal lam C first raw = tup ((protocolPreparationRevealRows lam C first raw).map preparationRevealRowCode) :=
  congrArg tup (preparationRosterReveals_eq _ _ _ _ _ _)

theorem protocolPreparationRevealRows_length (lam : ℕ) (C : TargetCircuit) (first : ℕ) (raw : Str) :
    (protocolPreparationRevealRows lam C first raw).length = (protocolPreparationJobs lam C).length :=
  preparationRosterRevealRows_length _ _ _ _ _ _ (protocolPreparationRunTapes_length lam C first raw).symm

private theorem cvqcPrivate4_resourceHandoffArguments_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ lam C first (raw : Str) (base : ℕ) (bank : Str),
      let v := Nat.clog 3 ((protocolScale lam C.encode.length)^3)
      let js := protocolPreparationJobs lam C
      let rows := protocolPreparationRevealRows lam C first raw
      f (tup [commonInput lam C,unary first,raw,unary base,bank]) =
        tup [unary (7^v),unary base,bank,preparationJobsCode js,tup (rows.map preparationRevealRowCode),unary js.length] := by
  obtain ⟨reveal,hReveal,he⟩ := protocolPreparationReveal_polytime
  obtain ⟨jobs,hJobs,hj⟩ := protocolPreparationJobs_polytime
  obtain ⟨header,hHeader,hh⟩ := protocolPreparationTapeHeader_polytime
  obtain ⟨width,hWidth,hw⟩ := TupleFieldEmitter.extractField_polytime 0
  obtain ⟨count,hCount,hc⟩ := framedListLength_polytime
  choose field hField hF using (fun i : Fin 5 => tupField_polytime i)
  let block := width ∘ header ∘ field 0
  have hBlock : PolyTimeComputable block := hWidth.comp (hHeader.comp (hField 0))
  let roster := jobs ∘ field 0
  have hRoster : PolyTimeComputable roster := hJobs.comp (hField 0)
  let size := count ∘ roster
  have hSize : PolyTimeComputable size := hCount.comp hRoster
  let opening (w : Str) := reveal (tup [field 0 w,field 1 w,field 2 w])
  have hOpening : PolyTimeComputable opening := by
    apply hReveal.comp
    apply tuple_polytime [field 0,field 1,field 2]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl <;> exact hField _
  let args (w : Str) := tup [block w,field 3 w,field 4 w,roster w,opening w,size w]
  have hArgs : PolyTimeComputable args := by
    apply tuple_polytime [block,field 3,field 4,roster,opening,size]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hBlock
    · exact hField 3
    · exact hField 4
    · exact hRoster
    · exact hOpening
    · exact hSize
  refine ⟨args,hArgs,?_⟩
  intro lam C first raw base bank v js rows
  let μ := protocolScale lam C.encode.length
  let ell := Nat.clog 2 (μ^3+2*(8*μ)+1)
  let bits := NativeMeasurement.protocolCoinPrecision μ
  let x := commonInput lam C
  let a : Fin 5 → Str := ![x,unary first,raw,unary base,bank]
  let w := tup (List.ofFn a)
  have hA (i : Fin 5) : field i w = a i := hF i a
  have hBlockEq : block w = unary (7^v) := by
    change width (header (field 0 w)) = _
    rw [show field 0 w = x from hA 0,hh]
    have hWord : preparationTapeHeader μ = tup [] ++ selfDelim (unary (7^v)) ++ tup [unary bits,unary (4^ell),unary (14^ell)] := by
      simp only [preparationTapeHeader,tup,List.flatMap_cons,List.flatMap_nil,List.nil_append]
      rfl
    rw [hWord]
    exact hw [] rfl (unary (7^v)) (tup [unary bits,unary (4^ell),unary (14^ell)])
  have hRosterEq : roster w = preparationJobsCode js := by
    change jobs (field 0 w) = _
    rw [show field 0 w = x from hA 0,hj]
  have hSizeEq : size w = unary js.length := by
    change count (roster w) = _
    rw [hRosterEq,preparationJobsCode,hc,List.length_map]
  have hOpeningEq : opening w = tup (rows.map preparationRevealRowCode) := by
    change reveal (tup [field 0 w,field 1 w,field 2 w]) = _
    rw [show field 0 w = x from hA 0,show field 1 w = unary first from hA 1,show field 2 w = raw from hA 2,he]
    exact protocolPreparationReveal_eq lam C first raw
  change tup [block w,field 3 w,field 4 w,roster w,opening w,size w] = _
  rw [hBlockEq,show field 3 w = unary base from hA 3,show field 4 w = bank from hA 4,hRosterEq,hOpeningEq,hSizeEq]

attribute [local irreducible] protocolScale protocolPreparationJobs protocolPreparationRunTapes

set_option maxHeartbeats 2400000 in
/-- Convert the accepted front's chronological terminal bank into the
ordered authenticated leaves of every distillation tree in the target. -/
theorem protocolSelectedResourceHandoff_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ lam C first (raw : Str) (base n start : ℕ) (keys : List Str),
      let v := Nat.clog 3 ((protocolScale lam C.encode.length)^3)
      let jobs := protocolPreparationJobs lam C
      let rows := protocolPreparationRevealRows lam C first raw
      let plans := protocolRosterPlansFromTape lam C first raw
      let copies := mbqcVerifierCopies 0 0 start plans
      base+mbqcPlanVertices plans ≤ n → (copies.map MBQCVerifierCopy.terminalRounds).sum ≤ keys.length →
      f (tup [commonInput lam C,unary first,raw,unary base,tup [tup (copies.map MBQCVerifierCopy.code),tup keys]]) =
        tup (preparationSelectedRosterBank v base jobs rows copies keys) := by
  obtain ⟨render,hRender,hr⟩ := preparationSelectedRosterBank_polytime
  obtain ⟨args,hArgs,ha⟩ := cvqcPrivate4_resourceHandoffArguments_polytime
  refine ⟨render ∘ args,hRender.comp hArgs,?_⟩
  intro lam C first raw base n start keys v js rows plans copies hData hKeys
  let μ := protocolScale lam C.encode.length
  let ell := Nat.clog 2 (μ^3+2*(8*μ)+1)
  let bits := NativeMeasurement.protocolCoinPrecision μ
  let bank := tup [tup (copies.map MBQCVerifierCopy.code),tup keys]
  let encoded := tup [unary (7^v),unary base,bank,preparationJobsCode js,
    tup (rows.map preparationRevealRowCode),unary js.length]
  have hLen : js.length = rows.length := (protocolPreparationRevealRows_length lam C first raw).symm
  let tapes := protocolPreparationRunTapes lam C first raw
  let π := priorityOrder (priorityTapeEquiv (3*7^v) (2*(3*7^v)+bits) (protocolPermutationTape lam C first raw))
  have hPlans : preparationRosterPlans v ell bits π js tapes = plans := rfl
  have hRows : preparationRosterRevealRows v ell bits π js tapes = rows := rfl
  have hCopyPlan : mbqcVerifierCopies 0 0 start (preparationRosterPlans v ell bits π js tapes) = copies :=
    congrArg (mbqcVerifierCopies 0 0 start) hPlans
  have hFit := preparationRosterSelected_fits v ell bits base n start π js tapes keys
    (protocolPreparationRunTapes_length lam C first raw).symm
    (hPlans.symm ▸ hData) (hCopyPlan.symm ▸ hKeys)
  dsimp only at hFit
  rw [hCopyPlan,hRows] at hFit
  have hArg : args (tup [commonInput lam C,unary first,raw,unary base,bank]) = encoded := ha lam C first raw base bank
  have hRenderEq : render encoded = tup (preparationSelectedRosterBank v base js rows copies keys) :=
    hr v base n js rows copies keys hLen hFit
  exact (congrArg render hArg).trans hRenderEq

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolSelectedLeafPlacement


set_option autoImplicit false
set_option maxHeartbeats 1900000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity

private theorem cvqcPrivate5_take_sum_mono (xs : List ℕ) {i j : ℕ} (h : i ≤ j) : (xs.take i).sum ≤ (xs.take j).sum := by
  have hTake : (xs.take j).take i = xs.take i := by rw [List.take_take,Nat.min_eq_left h]
  conv_rhs => rw [← List.take_append_drop i (xs.take j)]
  rw [hTake,List.sum_append]
  exact Nat.le_add_right _ _

/-- Distinct chronological preparation copies have disjoint vertex intervals. -/
theorem mbqcVerifierCopies_separated (start : ℕ) (plans : List MBQCCopyPlan)
    (i j : Fin (mbqcVerifierCopies 0 0 start plans).length) (h : i.val < j.val) :
    let p := (mbqcVerifierCopies 0 0 start plans)[i]
    let q := (mbqcVerifierCopies 0 0 start plans)[j]
    p.layout.firstVertex+p.layout.columns*p.layout.rows ≤ q.layout.firstVertex := by
  dsimp only
  rw [mbqcVerifierCopies_at_zero start plans i,mbqcVerifierCopies_at_zero start plans j]
  let xs := (plans.map MBQCCopyPlan.dimensions).map MBQCDimensions.vertices
  have hi : i.val < xs.length := by simpa [xs] using (show i.val < plans.length by simpa using i.isLt)
  change mbqcPlanVertices (plans.take i.val) + _ ≤ mbqcPlanVertices (plans.take j.val)
  have hL : mbqcPlanVertices (plans.take i.val) = (xs.take i.val).sum := by
    simp only [xs,mbqcPlanVertices,List.map_take]
  have hR : mbqcPlanVertices (plans.take j.val) = (xs.take j.val).sum := by
    simp only [xs,mbqcPlanVertices,List.map_take]
  have hSize := cvqcPrivate5_take_sum_mono xs (show i.val+1 ≤ j.val from h)
  rw [List.take_succ_eq_append_getElem hi,List.sum_append,List.sum_singleton] at hSize
  rw [hL,hR]
  simpa only [xs,List.getElem_map,Fin.getElem_fin,MBQCCopyPlan.dimensions,MBQCDimensions.vertices] using hSize

/-- Each selected resource wire lies inside its original preparation copy's vertex interval. -/
theorem preparationResourceWire_interval {ambient : ℕ} (k : PreparationTreeKind) (v base : ℕ)
    (p : MBQCVerifierCopy) (hShape : (p.layout.rows,p.layout.columns) = k.dimensions v)
    (hFit : base+p.layout.firstVertex+p.layout.columns*p.layout.rows ≤ ambient)
    (r : Fin (k.resourceRows v)) :
    base+p.layout.firstVertex ≤ (preparationResourceWire k v base p hShape hFit r).val ∧
      (preparationResourceWire k v base p hShape hFit r).val <
        base+p.layout.firstVertex+p.layout.columns*p.layout.rows := by
  have hRows := (k.resourceRows_le v).trans_eq (congrArg Prod.fst hShape).symm
  have hc : 0 < p.layout.columns := by
    rw [show p.layout.columns = (k.dimensions v).2 from congrArg Prod.snd hShape]
    simp [PreparationTreeKind.dimensions]
  have hSize : (p.layout.columns-1)*p.layout.rows+p.layout.rows = p.layout.columns*p.layout.rows := by
    rw [← Nat.succ_mul,show (p.layout.columns-1).succ = p.layout.columns from Nat.sub_add_cancel hc]
  change base+p.layout.firstVertex ≤ base+p.layout.firstVertex+(p.layout.columns-1)*p.layout.rows+r.val ∧
    base+p.layout.firstVertex+(p.layout.columns-1)*p.layout.rows+r.val <
      base+p.layout.firstVertex+p.layout.columns*p.layout.rows
  have hr := r.isLt.trans_le hRows
  omega

/-- All the information needed to place the selected leaf bank on the
preparation prover's existing core. Each index was selected by the
disclosure of that run and has the bank's common resource shape. -/
structure PreparationLeafPlacement (k : PreparationTreeKind) (v base ambient sourceRounds : ℕ)
    (plans : List MBQCCopyPlan) where
  selected : List ℕ
  first : ℕ
  distinct : selected.Nodup
  fits : ∀ (j : ℕ), j ∈ selected →
    ∃ hi : first+j < (mbqcVerifierCopies 0 0 sourceRounds plans).length,
      let p := (mbqcVerifierCopies 0 0 sourceRounds plans)[first+j]'hi
      (p.layout.rows,p.layout.columns) = k.dimensions v ∧
      base+p.layout.firstVertex+p.layout.columns*p.layout.rows ≤ ambient

namespace PreparationLeafPlacement

variable {k : PreparationTreeKind} {v base ambient sourceRounds : ℕ} {plans : List MBQCCopyPlan}
    (L : PreparationLeafPlacement k v base ambient sourceRounds plans)

noncomputable def copyIndex (i : Fin L.selected.length) : Fin (mbqcVerifierCopies 0 0 sourceRounds plans).length :=
  ⟨L.first+L.selected[i],(L.fits L.selected[i] (List.getElem_mem i.isLt)).choose⟩

noncomputable def wire (i : Fin L.selected.length) : Fin (k.resourceRows v) ↪ Fin ambient :=
  let h := (L.fits L.selected[i] (List.getElem_mem i.isLt)).choose_spec
  preparationResourceWire k v base ((mbqcVerifierCopies 0 0 sourceRounds plans)[L.copyIndex i]) h.1 h.2

theorem copyIndex_injective : Function.Injective L.copyIndex := by
  intro i j h
  have hValue : L.first+L.selected[i] = L.first+L.selected[j] := congrArg Fin.val h
  exact List.nodup_iff_injective_getElem.mp L.distinct (Nat.add_left_cancel hValue)

private theorem cvqcPrivate5_wire_lt (i j : Fin L.selected.length) (h : (L.copyIndex i).val < (L.copyIndex j).val)
    (r s : Fin (k.resourceRows v)) : (L.wire i r).val < (L.wire j s).val := by
  let copies := mbqcVerifierCopies 0 0 sourceRounds plans
  let p := copies[L.copyIndex i]
  let q := copies[L.copyIndex j]
  have hLayout : p.layout.firstVertex+p.layout.columns*p.layout.rows ≤ q.layout.firstVertex :=
    mbqcVerifierCopies_separated sourceRounds plans (L.copyIndex i) (L.copyIndex j) h
  have hpShape := (L.fits L.selected[i] (List.getElem_mem i.isLt)).choose_spec
  have hqShape := (L.fits L.selected[j] (List.getElem_mem j.isLt)).choose_spec
  have hp : (L.wire i r).val < base+p.layout.firstVertex+p.layout.columns*p.layout.rows :=
    (preparationResourceWire_interval k v base p hpShape.1 hpShape.2 r).2
  have hq : base+q.layout.firstVertex ≤ (L.wire j s).val :=
    (preparationResourceWire_interval k v base q hqShape.1 hqShape.2 s).1
  omega

/-- The selected preparation ciphertexts occupy a single injectively
addressed bank in their disclosed leaf order and native row order. -/
noncomputable def placement : Fin L.selected.length × Fin (k.resourceRows v) ↪ Fin ambient where
  toFun a := L.wire a.1 a.2
  inj' := by
    intro a b he
    have hv : (L.wire a.1 a.2).val = (L.wire b.1 b.2).val := congrArg Fin.val he
    have hIndex : L.copyIndex a.1 = L.copyIndex b.1 := by
      apply Fin.ext
      rcases lt_trichotomy (L.copyIndex a.1).val (L.copyIndex b.1).val with h | h | h
      · exact False.elim ((Nat.ne_of_lt (L.cvqcPrivate5_wire_lt a.1 b.1 h a.2 b.2)) hv)
      · exact h
      · exact False.elim ((Nat.ne_of_lt (L.cvqcPrivate5_wire_lt b.1 a.1 h b.2 a.2)) hv.symm)
    have hFirst := L.copyIndex_injective hIndex
    apply Prod.ext hFirst
    change L.wire a.1 a.2 = L.wire b.1 b.2 at he
    exact (L.wire a.1).injective (by rwa [← hFirst] at he)

/-- Tie the typed placement to the exact wire field in the accepted
preparation record, preserving the matching terminal Pauli key field. -/
theorem record_eq (keys : List Str) (i : Fin L.selected.length) :
    let copies := mbqcVerifierCopies 0 0 sourceRounds plans
    let firstKey := mbqcTerminalKeyIndex copies (L.copyIndex i).val 0
    (preparationSelectedRunBank k v base L.first copies keys L.selected)[i.val]'(by simp [preparationSelectedRunBank]) =
      tup [wireList (List.ofFn fun r : Fin (k.resourceRows v) => L.placement (i,r)),
        tup ((keys.drop firstKey).take (k.resourceRows v))] := by
  intro copies firstKey
  let p := copies[L.copyIndex i]
  have hp := (L.fits L.selected[i] (List.getElem_mem i.isLt)).choose_spec
  have h := preparationSelectedResourceRecord_eq k v base firstKey p keys hp.1 hp.2
  simp only [preparationSelectedRunBank,List.getElem_map]
  change preparationSelectedResourceRecord k v base firstKey
    (copies.getD (L.copyIndex i).val ⟨⟨0,0,0,0,0⟩,.trap false⟩) keys = _
  rw [List.getD_eq_getElem _ _ (L.copyIndex i).isLt]
  exact h

end PreparationLeafPlacement

private theorem cvqcPrivate5_preparationRevealRow_leaves (v depth bits : ℕ) (π : Equiv.Perm (Fin (3*7^v)))
    (jobs : List PreparationTreeKind) (tapes : List Str) (hLen : jobs.length = tapes.length) (i : Fin jobs.length) :
    let row := (preparationRosterRevealRows v depth bits π jobs tapes).getD i.val ([],[])
    row.2.Nodup ∧ row.2.length = jobs[i].realCopies depth := by
  intro row
  have hi : i.val < tapes.length := hLen ▸ i.isLt
  let q := preparationRunPlans v π (preparationRunTapeFromWord jobs[i] depth bits tapes[i.val])
  have hZip : (jobs.zip tapes)[i.val]? = some (jobs[i],tapes[i.val]) :=
    List.getElem?_zip_eq_some.mpr ⟨List.getElem?_eq_getElem i.isLt,List.getElem?_eq_getElem hi⟩
  have hRow : row = (mbqcRealMask q,mbqcRealPositions q) := by
    change (preparationRosterRevealRows v depth bits π jobs tapes).getD i.val ([],[]) = _
    rw [List.getD_eq_getElem?_getD]
    simp only [preparationRosterRevealRows,List.getElem?_map,hZip]
    rfl
  rw [hRow]
  exact ⟨(List.nodup_range).filter _,preparationRunPlans_realPositions v π _⟩

/-- Take the exact disclosed row of one roster job and retain its original
wire addresses, from the same chronological layout as the terminal keys. -/
noncomputable def preparationRosterLeafPlacement (v depth bits base ambient sourceRounds : ℕ)
    (π : Equiv.Perm (Fin (3*7^v))) (jobs : List PreparationTreeKind) (tapes : List Str) (keys : List Str)
    (hLen : jobs.length = tapes.length)
    (hData : base+mbqcPlanVertices (preparationRosterPlans v depth bits π jobs tapes) ≤ ambient)
    (hKeys : ((mbqcVerifierCopies 0 0 sourceRounds (preparationRosterPlans v depth bits π jobs tapes)).map
      MBQCVerifierCopy.terminalRounds).sum ≤ keys.length) (i : Fin jobs.length) :
    PreparationLeafPlacement jobs[i] v base ambient sourceRounds (preparationRosterPlans v depth bits π jobs tapes) where
  selected := ((preparationRosterRevealRows v depth bits π jobs tapes).getD i.val ([],[])).2
  first := preparationRevealCopyOffset (preparationRosterRevealRows v depth bits π jobs tapes) i.val
  distinct := (cvqcPrivate5_preparationRevealRow_leaves v depth bits π jobs tapes hLen i).1
  fits j hj := by
    obtain ⟨h,hShape,hFit,_⟩ := preparationRosterSelected_fits v depth bits base ambient sourceRounds π jobs tapes keys
      hLen hData hKeys i j hj
    exact ⟨h,hShape,hFit⟩

theorem preparationRosterLeafPlacement_count (v depth bits base ambient sourceRounds : ℕ)
    (π : Equiv.Perm (Fin (3*7^v))) (jobs : List PreparationTreeKind) (tapes : List Str) (keys : List Str)
    (hLen : jobs.length = tapes.length)
    (hData : base+mbqcPlanVertices (preparationRosterPlans v depth bits π jobs tapes) ≤ ambient)
    (hKeys : ((mbqcVerifierCopies 0 0 sourceRounds (preparationRosterPlans v depth bits π jobs tapes)).map
      MBQCVerifierCopy.terminalRounds).sum ≤ keys.length) (i : Fin jobs.length) :
    (preparationRosterLeafPlacement v depth bits base ambient sourceRounds π jobs tapes keys hLen hData hKeys i).selected.length =
      jobs[i].realCopies depth :=
  (cvqcPrivate5_preparationRevealRow_leaves v depth bits π jobs tapes hLen i).2

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolSelectedJobSeparation


set_option autoImplicit false
set_option maxRecDepth 3500
set_option maxHeartbeats 1300000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity

private theorem cvqcPrivate6_take_sum_mono (xs : List ℕ) {i j : ℕ} (h : i ≤ j) : (xs.take i).sum ≤ (xs.take j).sum := by
  have hTake : (xs.take j).take i = xs.take i := by rw [List.take_take,Nat.min_eq_left h]
  conv_rhs => rw [← List.take_append_drop i (xs.take j)]
  rw [hTake,List.sum_append]
  exact Nat.le_add_right _ _

/-- The selected copies keep the chronological order of their original jobs. -/
theorem preparationRosterLeafPlacement_copyIndex_lt
    (v depth bits base ambient sourceRounds : ℕ)
    (π : Equiv.Perm (Fin (3*7^v))) (jobs : List PreparationTreeKind) (tapes : List Str) (keys : List Str)
    (hLen : jobs.length = tapes.length)
    (hData : base+mbqcPlanVertices (preparationRosterPlans v depth bits π jobs tapes) ≤ ambient)
    (hKeys : ((mbqcVerifierCopies 0 0 sourceRounds (preparationRosterPlans v depth bits π jobs tapes)).map
      MBQCVerifierCopy.terminalRounds).sum ≤ keys.length)
    (i j : Fin jobs.length) (hij : i.val < j.val) :
    let L := preparationRosterLeafPlacement v depth bits base ambient sourceRounds π jobs tapes keys hLen hData hKeys i
    let K := preparationRosterLeafPlacement v depth bits base ambient sourceRounds π jobs tapes keys hLen hData hKeys j
    ∀ (a : Fin L.selected.length) (b : Fin K.selected.length), (L.copyIndex a).val < (K.copyIndex b).val := by
  let plans := preparationRosterPlans v depth bits π jobs tapes
  let reveals := preparationRosterRevealRows v depth bits π jobs tapes
  let L := preparationRosterLeafPlacement v depth bits base ambient sourceRounds π jobs tapes keys hLen hData hKeys i
  let K := preparationRosterLeafPlacement v depth bits base ambient sourceRounds π jobs tapes keys hLen hData hKeys j
  change ∀ (a : Fin L.selected.length) (b : Fin K.selected.length), (L.copyIndex a).val < (K.copyIndex b).val
  intro a b
  have hSelected : L.selected[a] < jobs[i].copies depth :=
    preparationRosterRevealRows_selected v depth bits π jobs tapes hLen i L.selected[a] (List.getElem_mem a.isLt)
  let widths := jobs.map (fun k => k.copies depth)
  have hFirst : L.first = (widths.take i.val).sum := by
    change preparationRevealCopyOffset reveals i.val = _
    rw [preparationRevealCopyOffset_eq v depth bits π jobs tapes hLen i.val, List.map_take]
  have hSecond : K.first = (widths.take j.val).sum := by
    change preparationRevealCopyOffset reveals j.val = _
    rw [preparationRevealCopyOffset_eq v depth bits π jobs tapes hLen j.val, List.map_take]
  have hWidths : i.val < widths.length := by simpa only [widths,List.length_map] using i.isLt
  have hPrefix := cvqcPrivate6_take_sum_mono widths (show i.val+1 ≤ j.val by omega)
  rw [List.take_succ_eq_append_getElem hWidths,List.sum_append,List.sum_singleton,← hFirst,← hSecond] at hPrefix
  have hWidth : widths[i.val] = jobs[i].copies depth := by simp only [widths,List.getElem_map]; rfl
  rw [hWidth] at hPrefix
  change L.first+L.selected[a] < K.first+K.selected[b]
  omega

/-- Original physical wire intervals are strictly ordered across
distinct preparation jobs, even after independently selecting leaves
and retaining the first root of each four-ary run. -/
theorem preparationRosterLeafPlacement_wire_lt
    (v depth bits base ambient sourceRounds : ℕ)
    (π : Equiv.Perm (Fin (3*7^v))) (jobs : List PreparationTreeKind) (tapes : List Str) (keys : List Str)
    (hLen : jobs.length = tapes.length)
    (hData : base+mbqcPlanVertices (preparationRosterPlans v depth bits π jobs tapes) ≤ ambient)
    (hKeys : ((mbqcVerifierCopies 0 0 sourceRounds (preparationRosterPlans v depth bits π jobs tapes)).map
      MBQCVerifierCopy.terminalRounds).sum ≤ keys.length)
    (i j : Fin jobs.length) (hij : i.val < j.val) :
    let L := preparationRosterLeafPlacement v depth bits base ambient sourceRounds π jobs tapes keys hLen hData hKeys i
    let K := preparationRosterLeafPlacement v depth bits base ambient sourceRounds π jobs tapes keys hLen hData hKeys j
    ∀ (a : Fin L.selected.length) (b : Fin K.selected.length)
      (r : Fin (jobs[i].resourceRows v)) (s : Fin (jobs[j].resourceRows v)),
      (L.wire a r).val < (K.wire b s).val := by
  let plans := preparationRosterPlans v depth bits π jobs tapes
  let copies := mbqcVerifierCopies 0 0 sourceRounds plans
  intro L K a b r s
  have hOrder : (L.copyIndex a).val < (K.copyIndex b).val :=
    preparationRosterLeafPlacement_copyIndex_lt v depth bits base ambient sourceRounds π jobs tapes keys hLen hData hKeys i j hij a b
  let p := copies[L.copyIndex a]
  let q := copies[K.copyIndex b]
  have hCopies : p.layout.firstVertex+p.layout.columns*p.layout.rows ≤ q.layout.firstVertex :=
    mbqcVerifierCopies_separated sourceRounds plans (L.copyIndex a) (K.copyIndex b) hOrder
  have hL := (L.fits L.selected[a] (List.getElem_mem a.isLt)).choose_spec
  have hK := (K.fits K.selected[b] (List.getElem_mem b.isLt)).choose_spec
  have hp : (L.wire a r).val < base+p.layout.firstVertex+p.layout.columns*p.layout.rows :=
    (preparationResourceWire_interval jobs[i] v base p hL.1 hL.2 r).2
  have hq : base+q.layout.firstVertex ≤ (K.wire b s).val :=
    (preparationResourceWire_interval jobs[j] v base q hK.1 hK.2 s).1
  omega

/-- Logical location of an authenticated physical address in the
original accepted jobs, their selected leaves and within-copy rows. -/
abbrev PreparedRosterAddress (v depth : ℕ) (jobs : List PreparationTreeKind) :=
  Σ j : Fin jobs.length, Fin (jobs[j].realCopies depth) × Fin (jobs[j].resourceRows v)

/-- Exact original wire embedding on the entire accepted preparation
roster. No assumption of address disjointness is needed beyond the
verified source geometry and selected-copy records. -/
noncomputable def preparationRosterWirePlacement
    (v depth bits base ambient sourceRounds : ℕ)
    (π : Equiv.Perm (Fin (3*7^v))) (jobs : List PreparationTreeKind) (tapes : List Str) (keys : List Str)
    (hLen : jobs.length = tapes.length)
    (hData : base+mbqcPlanVertices (preparationRosterPlans v depth bits π jobs tapes) ≤ ambient)
    (hKeys : ((mbqcVerifierCopies 0 0 sourceRounds (preparationRosterPlans v depth bits π jobs tapes)).map
      MBQCVerifierCopy.terminalRounds).sum ≤ keys.length) : PreparedRosterAddress v depth jobs ↪ Fin ambient := by
  let L (j : Fin jobs.length) :=
    preparationRosterLeafPlacement v depth bits base ambient sourceRounds π jobs tapes keys hLen hData hKeys j
  let count (j : Fin jobs.length) := preparationRosterLeafPlacement_count v depth bits base ambient sourceRounds π
    jobs tapes keys hLen hData hKeys j
  let within j := ((finCongr (count j).symm).toEmbedding.prodMap (Function.Embedding.refl _)).trans (L j).placement
  refine ⟨fun a => within a.1 a.2,?_⟩
  rintro ⟨i,a⟩ ⟨j,b⟩ h
  have hSame : i = j := by
    apply Fin.ext
    rcases lt_trichotomy i.val j.val with hij | hij | hji
    · have ht := preparationRosterLeafPlacement_wire_lt v depth bits base ambient sourceRounds π jobs tapes keys
        hLen hData hKeys i j hij (Fin.cast (count i).symm a.1) (Fin.cast (count j).symm b.1) a.2 b.2
      exact (Nat.ne_of_lt ht (congrArg Fin.val h)).elim
    · exact hij
    · have ht := preparationRosterLeafPlacement_wire_lt v depth bits base ambient sourceRounds π jobs tapes keys
        hLen hData hKeys j i hji (Fin.cast (count j).symm b.1) (Fin.cast (count i).symm a.1) b.2 a.2
      exact (Nat.ne_of_lt ht (congrArg Fin.val h.symm)).elim
  subst j
  exact congrArg (Sigma.mk i) ((within i).injective h)

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolGadgetTerminalCNOT


set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity Distillation PauliBinary
open NativeProgramEncoding
open scoped Classical Matrix

noncomputable section

private abbrev cvqcPrivate7_cnotKind := PreparationTreeKind.cnotPair
private abbrev cvqcPrivate7_blockSize (v : ℕ) := 3*7^v
private abbrev cvqcPrivate7_cnotRows (v : ℕ) := cvqcPrivate7_cnotKind.resourceRows v

/-- The original bare gadget's physical chart, ordered by member, layer,
track, input block, endpoint side, and within-block coordinate. -/
def gadgetTerminalLayout (v : ℕ) : GadgetEndpoint 2 × Fin (cvqcPrivate7_blockSize v) ≃ Fin (cvqcPrivate7_cnotRows v) :=
  (PreparationTreeKind.cnotGadgetEndpoints.prodCongr (Equiv.refl _)).trans finProdFinEquiv

/-- The two transversal gates act on the second endpoints of the lower
input track of both members. The secret route bit is absent from this word. -/
def gadgetTerminalRow (v : ℕ) (member : Bool) (port : Fin 2) (j : Fin (cvqcPrivate7_blockSize v)) : Fin (cvqcPrivate7_cnotRows v) :=
  gadgetTerminalLayout v (((member,true,true,port),1),j)

theorem gadgetTerminalRow_val (v : ℕ) (member : Bool) (port : Fin 2) (j : Fin (cvqcPrivate7_blockSize v)) :
    (gadgetTerminalRow v member port j).val =
      (if member then (if port = 0 then 29 else 31) else (if port = 0 then 13 else 15)) * cvqcPrivate7_blockSize v+j.val := by
  have h : (PreparationTreeKind.cnotGadgetEndpoints ((member,true,true,port),1)).val =
      (if member then (if port = 0 then 29 else 31) else (if port = 0 then 13 else 15)) := by
    cases member <;> fin_cases port <;> decide
  change j.val+cvqcPrivate7_blockSize v*(PreparationTreeKind.cnotGadgetEndpoints ((member,true,true,port),1)).val = _
  rw [h]
  ac_rfl

/-- The ambient addresses come from the original first selected leaf.
Successful distillation only retains that leaf's register. -/
abbrev gadgetTerminalFirstLeaf {v base ambient sourceRounds : ℕ} {plans : List MBQCCopyPlan}
    (L : PreparationLeafPlacement cvqcPrivate7_cnotKind v base ambient sourceRounds plans)
    (hFirst : 0 < L.selected.length) : Fin (cvqcPrivate7_cnotRows v) ↪ Fin ambient :=
  L.wire ⟨0,hFirst⟩

private def cvqcPrivate7_terminalColumns (v : ℕ) : List (Bool × Fin (cvqcPrivate7_blockSize v)) :=
  List.ofFn (fun j => (false,j)) ++ List.ofFn (fun j => (true,j))

private theorem cvqcPrivate7_terminalColumns_nodup (v : ℕ) : (cvqcPrivate7_terminalColumns v).Nodup := by
  rw [cvqcPrivate7_terminalColumns,List.nodup_append]
  refine ⟨List.nodup_ofFn.mpr (fun _ _ h => congrArg Prod.snd h),
    List.nodup_ofFn.mpr (fun _ _ h => congrArg Prod.snd h),?_⟩
  intro a ha b hb h
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hb
  exact Bool.false_ne_true (congrArg Prod.fst h)

private theorem cvqcPrivate7_terminalColumns_mem (v : ℕ) (s : Bool × Fin (cvqcPrivate7_blockSize v)) : s ∈ cvqcPrivate7_terminalColumns v := by
  obtain ⟨b,j⟩ := s
  cases b
  · exact List.mem_append_left _ (List.mem_ofFn.mpr ⟨j,rfl⟩)
  · exact List.mem_append_right _ (List.mem_ofFn.mpr ⟨j,rfl⟩)

private theorem cvqcPrivate7_column_target_injective (v : ℕ) :
    Function.Injective (fun a : Bool × Fin (cvqcPrivate7_blockSize v) => gadgetTerminalRow v a.1 1 a.2) := by
  intro a b h
  have he := (gadgetTerminalLayout v).injective h
  exact Prod.ext (congrArg (fun z => z.1.1.1) he)
    (congrArg (fun z : GadgetEndpoint 2 × Fin (cvqcPrivate7_blockSize v) => z.2) he)

private theorem cvqcPrivate7_column_separated (v : ℕ) (a b : Bool × Fin (cvqcPrivate7_blockSize v)) :
    gadgetTerminalRow v a.1 0 a.2 ≠ gadgetTerminalRow v b.1 1 b.2 := by
  intro h
  have he := congrArg (fun z => z.1.1.2.2.2) ((gadgetTerminalLayout v).injective h)
  exact (by decide : (0 : Fin 2) ≠ 1) he

/-- Execute exactly one CNOT for each member and within-endpoint position,
using the original physical placement and no output measurement. -/
def gadgetTerminalCircuit {ambient : ℕ} (v : ℕ) (place : Fin (cvqcPrivate7_cnotRows v) ↪ Fin ambient) : Layered ambient :=
  (cvqcPrivate7_terminalColumns v).map fun a : Bool × Fin (cvqcPrivate7_blockSize v) =>
    [Instr.cnot (place (gadgetTerminalRow v a.1 0 a.2)) (place (gadgetTerminalRow v a.1 1 a.2))
      (fun h => cvqcPrivate7_column_separated v a a (place.injective h))]

/-- The gate at one within-block coordinate of the chosen physical member. -/
def gadgetTerminalInstruction {ambient : ℕ} (v : ℕ) (place : Fin (cvqcPrivate7_cnotRows v) ↪ Fin ambient)
    (b : Bool) (i : Fin (cvqcPrivate7_blockSize v)) : Instr ambient :=
  .cnot (place (gadgetTerminalRow v b 0 i)) (place (gadgetTerminalRow v b 1 i))
    (fun h => cvqcPrivate7_column_separated v (b,i) (b,i) (place.injective h))

theorem gadgetTerminalCircuit_members {ambient : ℕ} (v : ℕ) (place : Fin (cvqcPrivate7_cnotRows v) ↪ Fin ambient) :
    gadgetTerminalCircuit v place =
      (List.ofFn fun i => [gadgetTerminalInstruction v place false i]) ++
      (List.ofFn fun i => [gadgetTerminalInstruction v place true i]) := by
  simp only [gadgetTerminalCircuit,cvqcPrivate7_terminalColumns,List.map_append,List.map_ofFn]
  rfl

def gadgetTerminalEval {ambient : ℕ} (v : ℕ) (place : Fin (cvqcPrivate7_cnotRows v) ↪ Fin ambient) : EvalCircuit :=
  ⟨ambient,gadgetTerminalCircuit v place,[]⟩

def gadgetTerminalProgram {ambient : ℕ} (v : ℕ) (place : Fin (cvqcPrivate7_cnotRows v) ↪ Fin ambient)
    (gates reports : ℕ) : Str :=
  evalProgram ambient gates reports (gadgetTerminalEval v place) le_rfl

theorem gadgetTerminalCircuit_gateCount {ambient : ℕ} (v : ℕ) (place : Fin (cvqcPrivate7_cnotRows v) ↪ Fin ambient) :
    (gadgetTerminalCircuit v place).flatten.length = 2*cvqcPrivate7_blockSize v := by
  have hLen (b : Bool) : (List.ofFn (fun i => [gadgetTerminalInstruction v place b i])).flatten.length = cvqcPrivate7_blockSize v := by
    rw [List.ofFn_eq_map]
    change ((List.finRange (cvqcPrivate7_blockSize v)).flatMap (fun i => [gadgetTerminalInstruction v place b i])).length = _
    rw [← List.flatMap_map (gadgetTerminalInstruction v place b) (fun g => [g]),
      List.flatMap_singleton',List.length_map,List.length_finRange]
  rw [gadgetTerminalCircuit_members,List.flatten_append,List.length_append,hLen,hLen,Nat.two_mul]

/-- This is the existing physical word and Pauli-key update in the original
first-leaf chart. It leaves the common permutation and private order bit alone. -/
def gadgetTerminalLayer (v : ℕ) : CNOTLayer (cvqcPrivate7_cnotRows v) :=
  gadgetTerminalLowerCNOT (gadgetTerminalLayout v) 0 1 (by decide)

def alignedCnotPullback {ι : Type*} {n : ℕ} (c t : ι → Fin n) (a : ι) (x : Qubits n) : Qubits n :=
  Function.update x (t a) (xor (x (t a)) (x (c a)))

theorem runAlignedCnotColumns {ι : Type*} {n : ℕ} (c t : ι → Fin n) (h : ∀ a, c a ≠ t a)
    (ls : List ι) (ψ : QState n) (x : Qubits n) :
    runLayered (ls.map fun a => [.cnot (c a) (t a) (h a)]) ψ x = ψ (ls.foldr (alignedCnotPullback c t) x) := by
  induction ls generalizing ψ with
  | nil => rfl
  | cons a rest ih =>
    simp only [runLayered,List.map_cons,List.foldl_cons]
    rw [← runLayered,ih]
    rfl

theorem alignedCnotColumns_preserve {ι : Type*} {n : ℕ} (c t : ι → Fin n) (ls : List ι) (x : Qubits n)
    (j : Fin n) (hj : ∀ a ∈ ls, j ≠ t a) : ls.foldr (alignedCnotPullback c t) x j = x j := by
  induction ls with
  | nil => rfl
  | cons a rest ih =>
    rw [List.foldr_cons,alignedCnotPullback,Function.update_of_ne (hj a List.mem_cons_self)]
    exact ih (fun b hb => hj b (List.mem_cons_of_mem a hb))

theorem alignedCnotColumns_target {ι : Type*} {n : ℕ} (c t : ι → Fin n) (ht : Function.Injective t)
    (hs : ∀ a b, c a ≠ t b) (ls : List ι) (hls : ls.Nodup) (x : Qubits n) (a : ι) (ha : a ∈ ls) :
    ls.foldr (alignedCnotPullback c t) x (t a) = xor (x (t a)) (x (c a)) := by
  classical
  induction ls with
  | nil => simp at ha
  | cons b rest ih =>
    rw [List.foldr_cons,alignedCnotPullback]
    by_cases h : a = b
    · subst b
      rw [Function.update_self,alignedCnotColumns_preserve c t rest x (c a) (fun b _ => hs a b)]
      rw [alignedCnotColumns_preserve c t rest x (t a)
        (fun b hb he => (List.nodup_cons.mp hls).1 (ht he ▸ hb))]
    · rw [Function.update_of_ne (fun he => h (ht he))]
      exact ih (List.nodup_cons.mp hls).2 ((List.mem_cons.mp ha).resolve_left h)

/-- This native gate list realizes the formal Section 8 CNOT layer exactly,
including an arbitrary quantum vector on spectator wires. -/
theorem gadgetTerminalCircuit_run {ambient : ℕ} (v : ℕ) (place : Fin (cvqcPrivate7_cnotRows v) ↪ Fin ambient)
    (ψ : QState ambient) (x : Qubits ambient) :
    runLayered (gadgetTerminalCircuit v place) ψ x =
      ψ (Steane.replaceBits place x ((bitsEquiv _)
        ((gadgetTerminalLayer v).pullback ((bitsEquiv _).symm (x ∘ place))))) := by
  let c (a : Bool × Fin (cvqcPrivate7_blockSize v)) := place (gadgetTerminalRow v a.1 0 a.2)
  let t (a : Bool × Fin (cvqcPrivate7_blockSize v)) := place (gadgetTerminalRow v a.1 1 a.2)
  have hSep (a b : Bool × Fin (cvqcPrivate7_blockSize v)) : c a ≠ t b := fun h => cvqcPrivate7_column_separated v a b (place.injective h)
  change runLayered ((cvqcPrivate7_terminalColumns v).map (fun a => [.cnot (c a) (t a) (hSep a a)])) ψ x = _
  rw [runAlignedCnotColumns]
  apply congrArg ψ
  funext j
  by_cases hj : j ∈ Set.range place
  · obtain ⟨i,rfl⟩ := hj
    obtain ⟨⟨⟨⟨b,input,lower,port⟩,side⟩,k⟩,rfl⟩ := (gadgetTerminalLayout v).surjective i
    rw [Steane.replaceBits_inside]
    have hLayer := gadgetTerminalLowerCNOT_at (gadgetTerminalLayout v) 0 1 (by decide)
      ((bitsEquiv _).symm (x ∘ place)) b input lower port side k
    change (gadgetTerminalLayer v).pullback _ _ = _ at hLayer
    change _ = decide ((gadgetTerminalLayer v).pullback _ _ = 1)
    rw [hLayer]
    by_cases hOn : input && lower && decide (side = 1) && decide (port = 1)
    · have hParts : input = true ∧ lower = true ∧ side = 1 ∧ port = 1 := by simpa [and_assoc] using hOn
      rcases hParts with ⟨rfl,rfl,rfl,rfl⟩
      let a : Bool × Fin (cvqcPrivate7_blockSize v) := ⟨b,k⟩
      change _ = decide ((if _ then _ else _) = (1 : ZMod 2))
      rw [if_pos (by decide : true && true && decide ((1 : Fin 2) = 1) && decide ((1 : Fin 2) = 1))]
      have hAt := alignedCnotColumns_target c t (place.injective.comp (cvqcPrivate7_column_target_injective v)) hSep
        (cvqcPrivate7_terminalColumns v) (cvqcPrivate7_terminalColumns_nodup v) x a (cvqcPrivate7_terminalColumns_mem v a)
      change (cvqcPrivate7_terminalColumns v).foldr (alignedCnotPullback c t) x (t a) = _
      rw [hAt]
      change xor (x (t a)) (x (c a)) =
        decide (((if x (t a) then 1 else 0) : ZMod 2)+(if x (c a) then 1 else 0) = 1)
      cases x (t a) <;> cases x (c a) <;> decide
    · rw [if_neg hOn]
      let i := gadgetTerminalLayout v (((b,input,lower,port),side),k)
      have hOff (a : Bool × Fin (cvqcPrivate7_blockSize v)) (_ : a ∈ cvqcPrivate7_terminalColumns v) : place i ≠ t a := by
        intro he
        have hChart := (gadgetTerminalLayout v).injective (place.injective he)
        have hi : input = true := congrArg (fun z => z.1.1.2.1) hChart
        have hl : lower = true := congrArg (fun z => z.1.1.2.2.1) hChart
        have hs : side = 1 := congrArg (fun z => z.1.2) hChart
        have hp : port = 1 := congrArg (fun z => z.1.1.2.2.2) hChart
        exact hOn (by simp [hi,hl,hs,hp])
      rw [alignedCnotColumns_preserve c t (cvqcPrivate7_terminalColumns v) x (place i) hOff]
      exact congrFun ((bitsEquiv _).apply_symm_apply (x ∘ place)).symm i
  · rw [Steane.replaceBits_outside _ _ _ _ hj]
    exact alignedCnotColumns_preserve c t (cvqcPrivate7_terminalColumns v) x j (fun a _ he => hj ⟨gadgetTerminalRow v a.1 1 a.2,he.symm⟩)

/-- The exact physical root pad update is conjugation by the same lower-track
gate, with no reordering of the encrypted gadget members or their endpoints. -/
theorem gadgetTerminal_pad (v : ℕ) (p : (Fin (cvqcPrivate7_cnotRows v) → ZMod 2) × (Fin (cvqcPrivate7_cnotRows v) → ZMod 2))
    (ψ : (Fin (cvqcPrivate7_cnotRows v) → ZMod 2) → ℂ) :
    (wordPadMatrix p *ᵥ ψ) ∘ (gadgetTerminalLayer v).pullback =
      wordPadMatrix ((gadgetTerminalLayer v).padUpdate p) *ᵥ (ψ ∘ (gadgetTerminalLayer v).pullback) :=
  (gadgetTerminalLayer v).wordPad p ψ

/-- The native survivor update uses the original physical coordinates.
On an active pair, X propagates from control to target and Z from target
to control, with the same ordering in both members. -/
theorem gadgetTerminal_pad_at (v : ℕ)
    (p : (Fin (cvqcPrivate7_cnotRows v) → ZMod 2) × (Fin (cvqcPrivate7_cnotRows v) → ZMod 2))
    (member input lower : Bool) (port side : Fin 2) (j : Fin (cvqcPrivate7_blockSize v)) :
    let i := gadgetTerminalLayout v (((member,input,lower,port),side),j)
    let c := gadgetTerminalLayout v (((member,input,lower,0),side),j)
    let t := gadgetTerminalLayout v (((member,input,lower,1),side),j)
    (((gadgetTerminalLayer v).padUpdate p).1 i =
      if input && lower && decide (side = 1) && decide (port = 1) then p.1 i+p.1 c else p.1 i) ∧
    (((gadgetTerminalLayer v).padUpdate p).2 i =
      if input && lower && decide (side = 1) && decide (port = 0) then p.2 i+p.2 t else p.2 i) := by
  intro i c t
  constructor
  · exact gadgetTerminalLowerCNOT_at (gadgetTerminalLayout v) 0 1 (by decide) p.1 member input lower port side j
  · let L := gadgetTerminalLayer v
    have hPair (port : Fin 2) :
        L.pairing (gadgetTerminalLayout v (((member,input,lower,port),side),j)) =
          gadgetTerminalLayout v (((member,input,lower,(Equiv.swap 0 1) port),side),j) := by
      simp only [L,gadgetTerminalLayer,gadgetTerminalLowerCNOT,Equiv.trans_apply,Equiv.symm_apply_apply]
      rfl
    have hTarget (port : Fin 2) :
        L.target (gadgetTerminalLayout v (((member,input,lower,port),side),j)) =
          (input && lower && decide (side = 1) && decide (port = 1)) := by
      simp only [L,gadgetTerminalLayer,gadgetTerminalLowerCNOT,Equiv.symm_apply_apply]
      rfl
    change p.2 i+(if L.target (L.pairing i) then p.2 (L.pairing i) else 0) = _
    unfold i
    rw [hPair,hTarget]
    fin_cases port <;> simp [t,add_ite]

end

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolDistillationTreePrograms


set_option autoImplicit false
set_option maxHeartbeats 2200000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity Distillation HonestSourceEval UnaryTupleArithmetic

/-- The per-block orientation of the Section 7 distillation circuit. The
Hadamard pair uses opposite orientations on its two endpoints. Every bare
CNOT gadget endpoint uses the same orientation on both physical tracks. -/
def PreparationTreeKind.distillationBlockOrientation (k : PreparationTreeKind) (i : Fin k.logicalWires) : Bool :=
  match k with
  | .plus => true
  | .hadamard => decide (i.val = 1)
  | _ => false

def PreparationTreeKind.distillationOrientation (k : PreparationTreeKind) (v : ℕ) (i : Fin (k.resourceRows v)) : Bool :=
  k.distillationBlockOrientation
    ((finProdFinEquiv : Fin k.logicalWires × Fin (3*7^v) ≃ Fin (k.resourceRows v)).symm i).1

private theorem cvqcPrivate8_distillationBlockWord_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ k : PreparationTreeKind, f k.code = tup (List.ofFn fun j => [k.distillationBlockOrientation j]) := by
  let advance (q : Fin 8) (b : Bool) : Fin 8 := ⟨(2*q.val+b.toNat)%8,Nat.mod_lt _ (by decide)⟩
  let kinds : Fin 8 → PreparationTreeKind := ![.zero,.plus,.hadamard,.cnotPair,.ccz,.zero,.zero,.zero]
  let emit (q : Fin 8) := tup (List.ofFn fun j => [(kinds q).distillationBlockOrientation j])
  exact ⟨fun w => emit (w.foldl advance 0),FiniteStateReadout.polytime advance emit 0,fun k => by cases k <;> rfl⟩

/-- Compile the public reversed-control flags in the actual flattened
resource coordinate order. No permutation or pad enters this program. -/
theorem distillationOrientation_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ v (k : PreparationTreeKind), f (tup [unary (7^v),k.code]) =
      tup (List.ofFn fun i => [k.distillationOrientation v i]) := by
  obtain ⟨flags,hFlags,hf⟩ := cvqcPrivate8_distillationBlockWord_polytime
  obtain ⟨lookup,hLookup,hl⟩ := unaryTupleLookup_polytime
  obtain ⟨resource,hResource,hr⟩ := preparationResourceRows_polytime
  obtain ⟨block,hBlock,hq⟩ := UnaryVariableDivision.div (argument (1 : Fin 2)) (mul (constant 3) (argument 0))
  choose pair hPair hP using (fun j : Fin 2 => tupField_polytime j)
  let width := pair 0 ∘ pair 0
  let kind := pair 1 ∘ pair 0
  let address (w : Str) := block (tup [width w,pair 1 w])
  have hAddress : PolyTimeComputable address := hBlock.comp (((hPair 0).comp (hPair 0)).tup2 (hPair 1))
  let pick (w : Str) := lookup (tup [address w,flags (kind w)])
  have hPick : PolyTimeComputable pick := hLookup.comp (hAddress.tup2 (hFlags.comp ((hPair 1).comp (hPair 0))))
  let emit := selfDelim ∘ pick
  have hEmit : PolyTimeComputable emit := StringTransducers.selfDelim_polytime.comp hPick
  obtain ⟨loop,hLoop,h⟩ := NativeTemplateStream.indexedRows_polytime hEmit
  let same := StringTransducers.rewriteBits [] [] (fun b => [b])
  have hSame : PolyTimeComputable same := StringTransducers.rewriteBits_polytime ..
  refine ⟨fun w => loop (tup [same w,resource w]),hLoop.comp (hSame.tup2 hResource),?_⟩
  intro v k
  let request := tup [unary (7^v),k.code]
  let choices := List.ofFn fun j => [k.distillationBlockOrientation j]
  have hSame' : same request = request := by simp [same,StringTransducers.rewriteBits]
  have hResource' : resource request = unary (k.resourceRows v) := hr v k
  have ht (i : Fin (k.resourceRows v)) :
      emit (tup [request,unary i.val]) = selfDelim [k.distillationOrientation v i] := by
    let w := tup [request,unary i.val]
    let idx := ((finProdFinEquiv : Fin k.logicalWires × Fin (3*7^v) ≃ Fin (k.resourceRows v)).symm i).1
    have h0 : pair 0 w = request := hP 0 ![request,unary i.val]
    have h1 : pair 1 w = unary i.val := hP 1 ![request,unary i.val]
    have hk : kind w = k.code := (congrArg (pair 1) h0).trans (hP 1 ![unary (7^v),k.code])
    have hWidth : width w = unary (7^v) := (congrArg (pair 0) h0).trans (hP 0 ![unary (7^v),k.code])
    have hAddress' : address w = unary idx.val := by
      change block (tup [width w,pair 1 w]) = _
      rw [hWidth,h1]
      exact hq ![7^v,i.val]
    change selfDelim (lookup (tup [address w,flags (kind w)])) = _
    rw [hAddress',hk,hf,hl _ _ (by simp [idx]),List.getElem_ofFn]
    rfl
  change loop (tup [same request,resource request]) = _
  rw [hSame',hResource',h,← TicketRows.finRange_values,List.flatMap_map]
  change (List.finRange (k.resourceRows v)).flatMap (fun i => emit (tup [request,unary i.val])) = _
  rw [List.flatMap_congr (fun i _ => ht i)]
  simp only [tup,List.ofFn_eq_map,List.flatMap_map]

namespace PreparationLeafPlacement

variable {k : PreparationTreeKind} {v base ambient sourceRounds : ℕ} {plans : List MBQCCopyPlan}
    (L : PreparationLeafPlacement k v base ambient sourceRounds plans)

/-- A four-ary run indexes the original selected bank by its exact number
of leaves. The conversion only changes the proof of the index bound. -/
noncomputable def fourPlacement {depth : ℕ} (hLeaves : L.selected.length = 4^depth) :
    Fin (4^depth) × Fin (k.resourceRows v) ↪ Fin ambient where
  toFun q := L.placement (Fin.cast hLeaves.symm q.1,q.2)
  inj' := by
    intro a b h
    have he := L.placement.injective h
    have he₁ : Fin.cast hLeaves.symm a.1 = Fin.cast hLeaves.symm b.1 :=
      congrArg (fun p : Fin L.selected.length × Fin (k.resourceRows v) => p.1) he
    have he₂ : a.2 = b.2 := congrArg (fun p : Fin L.selected.length × Fin (k.resourceRows v) => p.2) he
    exact Prod.ext (Fin.cast_injective hLeaves.symm he₁) he₂

private theorem cvqcPrivate8_wireRecords_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {k : PreparationTreeKind} {v base ambient sourceRounds : ℕ} {plans : List MBQCCopyPlan}
      (L : PreparationLeafPlacement k v base ambient sourceRounds plans) (keys : List Str),
      let bank := preparationSelectedRunBank k v base L.first (mbqcVerifierCopies 0 0 sourceRounds plans) keys L.selected
      f (tup bank) = tup (List.ofFn fun j : Fin L.selected.length =>
        wireList (List.ofFn fun r : Fin (k.resourceRows v) => L.placement (j,r))) := by
  obtain ⟨wires,hWires,hw⟩ := tupField_polytime (0 : Fin 2)
  obtain ⟨f,hf,h⟩ := StackMachineComposition.TupleMap.map_polytime
    (StringTransducers.selfDelim_polytime.comp hWires)
  refine ⟨f,hf,?_⟩
  intro k v base ambient sourceRounds plans L keys bank
  have hLen : bank.length = L.selected.length := by simp only [bank,preparationSelectedRunBank,List.length_map]
  rw [h]
  let value (j : Fin L.selected.length) := wireList (List.ofFn fun r : Fin (k.resourceRows v) => L.placement (j,r))
  have hTable : bank.map wires = List.ofFn value := by
    apply List.ext_getElem
    · rw [List.length_map,List.length_ofFn,hLen]
    · intro i hi hj
      let j : Fin L.selected.length := ⟨i,by simpa only [List.length_ofFn] using hj⟩
      let copies := mbqcVerifierCopies 0 0 sourceRounds plans
      let firstKey := mbqcTerminalKeyIndex copies (L.copyIndex j).val 0
      let keyWord := tup ((keys.drop firstKey).take (k.resourceRows v))
      rw [List.getElem_map,List.getElem_ofFn]
      have hRecord : bank[i]'(by simpa only [List.length_map] using hi) = tup [value j,keyWord] := L.record_eq keys j
      rw [hRecord]
      exact hw ![value j,keyWord]
  change bank.flatMap (selfDelim ∘ wires) = tup (List.ofFn value)
  rw [← show (bank.map wires).flatMap selfDelim = bank.flatMap (selfDelim ∘ wires) from List.flatMap_map wires selfDelim bank, hTable]
  rfl

/-- Drop the private key fields and construct the exact public circuit
compiler input from the recorded preparation handoff for a single run. -/
theorem distillationTreeInput_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {k : PreparationTreeKind} {v base ambient sourceRounds depth : ℕ} {plans : List MBQCCopyPlan}
      (L : PreparationLeafPlacement k v base ambient sourceRounds plans) (keys : List Str)
      (hLeaves : L.selected.length = 4^depth),
      let bank := preparationSelectedRunBank k v base L.first (mbqcVerifierCopies 0 0 sourceRounds plans) keys L.selected
      f (tup [unary ambient,tup [unary (7^v),k.code],tup bank]) =
        distillationTreeEvalInput (k.distillationOrientation v) (L.fourPlacement hLeaves) := by
  obtain ⟨wires,hWires,hw⟩ := cvqcPrivate8_wireRecords_polytime
  obtain ⟨orientation,hOrientation,ho⟩ := distillationOrientation_polytime
  obtain ⟨width,hWidth,hn⟩ := preparationResourceRows_polytime
  obtain ⟨count,hCount,hc⟩ := NativeProgramEncoding.count_rows_polytime
  choose field hField hF using (fun j : Fin 3 => tupField_polytime j)
  let fields : List (Str → Str) := [field 0,width ∘ field 1,count ∘ field 2,orientation ∘ field 1,wires ∘ field 2]
  refine ⟨fun w => tup (fields.map fun f => f w),tuple_polytime fields ?_,?_⟩
  · intro f hf
    simp only [fields,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact hField 0
    · exact hWidth.comp (hField 1)
    · exact hCount.comp (hField 2)
    · exact hOrientation.comp (hField 1)
    · exact hWires.comp (hField 2)
  intro k v base ambient sourceRounds depth plans L keys hLeaves bank
  let params := tup [unary (7^v),k.code]
  let w := tup [unary ambient,params,tup bank]
  have h0 : field 0 w = unary ambient := hF 0 ![unary ambient,params,tup bank]
  have h1 : field 1 w = params := hF 1 ![unary ambient,params,tup bank]
  have h2 : field 2 w = tup bank := hF 2 ![unary ambient,params,tup bank]
  change tup [field 0 w,width (field 1 w),count (field 2 w),orientation (field 1 w),wires (field 2 w)] = _
  rw [h0,h1,h2,hn,hc,ho,hw L keys]
  have hLen : bank.length = 4^depth := by
    simpa only [bank,preparationSelectedRunBank,List.length_map] using hLeaves
  have hWireTable :
      List.ofFn (fun j : Fin L.selected.length =>
        wireList (List.ofFn fun r : Fin (k.resourceRows v) => L.placement (j,r))) =
      List.ofFn (fun j : Fin (4^depth) =>
        wireList (List.ofFn fun r : Fin (k.resourceRows v) => L.fourPlacement hLeaves (j,r))) := by
    apply List.ext_getElem
    · simpa only [List.length_ofFn] using hLeaves
    · intro i hi hj
      rw [List.getElem_ofFn,List.getElem_ofFn]
      rfl
  rw [hLen,hWireTable]
  rfl

/-- From the accepted preparation's record, build every padded quantum
command for the same ordered physical leaves. -/
theorem distillationTreePrograms_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {k : PreparationTreeKind} {v base ambient sourceRounds depth : ℕ} {plans : List MBQCCopyPlan}
      (L : PreparationLeafPlacement k v base ambient sourceRounds plans) (keys : List Str)
      (hLeaves : L.selected.length = 4^depth) (gates reports : ℕ),
      6*k.resourceRows v ≤ gates → 3*k.resourceRows v ≤ reports →
      let bank := preparationSelectedRunBank k v base L.first (mbqcVerifierCopies 0 0 sourceRounds plans) keys L.selected
      f (tup [unary gates,unary reports,tup [unary ambient,tup [unary (7^v),k.code],tup bank]]) =
        tup ((fourTreeNodeOrder depth).map fun node =>
          node.program (k.distillationOrientation v) (L.fourPlacement hLeaves) gates reports) := by
  obtain ⟨layout,hLayout,hl⟩ := distillationTreeInput_polytime
  obtain ⟨program,hProgram,hp⟩ := nativeDistillationTreeEvalPrograms_polytime
  choose field hField hF using (fun j : Fin 3 => tupField_polytime j)
  let args (w : Str) := tup [field 0 w,field 1 w,layout (field 2 w)]
  have hArgs : PolyTimeComputable args := by
    apply tuple_polytime [field 0,field 1,layout ∘ field 2]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hField 0
    · exact hField 1
    · exact hLayout.comp (hField 2)
  refine ⟨program ∘ args,hProgram.comp hArgs,?_⟩
  intro k v base ambient sourceRounds depth plans L keys hLeaves gates reports hG hR bank
  let input := tup [unary ambient,tup [unary (7^v),k.code],tup bank]
  let w := tup [unary gates,unary reports,input]
  have hAt (j : Fin 3) : field j w = (![unary gates,unary reports,input] : Fin 3 → Str) j :=
    hF j ![unary gates,unary reports,input]
  change program (tup [field 0 w,field 1 w,layout (field 2 w)]) = _
  rw [show field 0 w = unary gates from hAt 0,show field 1 w = unary reports from hAt 1,
    show field 2 w = input from hAt 2,hl L keys hLeaves]
  exact hp _ _ gates reports hG hR

end PreparationLeafPlacement

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolPrivatePermutationTable


set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic

/-- The same private permutation that the preparation circuits apply to
every encoded block is used to interpret all authenticated reports. -/
noncomputable def protocolPrivatePermutation (lam : ℕ) (C : TargetCircuit) (first : ℕ) (raw : Str) :
    Equiv.Perm (Fin (3*7^Nat.clog 3 ((protocolScale lam C.encode.length)^3))) :=
  priorityOrder (priorityTapeEquiv _ _ (protocolPermutationTape lam C first raw))

private theorem cvqcPrivate9_privatePermutationTable_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ v ell bits (tape : Qubits ((3*7^v)*(2*(3*7^v)+bits))),
      f (tup [runPlanHeader v ell bits,List.ofFn tape]) =
        wireList (List.ofFn (priorityOrder (priorityTapeEquiv (3*7^v) (2*(3*7^v)+bits) tape))) := by
  obtain ⟨shuffle,hShuffle,hs⟩ := priorityShuffleFromTape_polytime
  obtain ⟨coordinates,hCoordinates,hc⟩ := mul (constant 3) (argument (0 : Fin 1))
  obtain ⟨size,hSize,hz⟩ := add (mul (constant 2) (argument (0 : Fin 2))) (argument 1)
  choose pair hPair hP using (fun i : Fin 2 => tupField_polytime i)
  choose value hValue hV using (fun i : Fin 4 => tupField_polytime i)
  let block := value 0 ∘ pair 0
  have hBlock : PolyTimeComputable block := (hValue 0).comp (hPair 0)
  let n := coordinates ∘ selfDelim ∘ block
  have hN : PolyTimeComputable n := hCoordinates.comp (StringTransducers.selfDelim_polytime.comp hBlock)
  let precision := value 1 ∘ pair 0
  have hPrecision : PolyTimeComputable precision := (hValue 1).comp (hPair 0)
  let width (w : Str) := size (tup [n w,precision w])
  have hWidth : PolyTimeComputable width := hSize.comp (hN.tup2 hPrecision)
  let empty := StringTransducers.rewriteBits [] [] (fun _ => [])
  have hEmpty : PolyTimeComputable empty := StringTransducers.rewriteBits_polytime ..
  let seed (w : Str) := tup [pair 1 w,empty w,width w]
  have hSeed : PolyTimeComputable seed := by
    apply tuple_polytime [pair 1,empty,width]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hPair 1
    · exact hEmpty
    · exact hWidth
  refine ⟨fun w => shuffle (tup [seed w,n w]),hShuffle.comp (hSeed.tup2 hN),?_⟩
  intro v ell bits tape
  let header := runPlanHeader v ell bits
  let w := tup [header,List.ofFn tape]
  let a : Fin 4 → Str := ![unary (7^v),unary bits,unary (4^ell),unary (14^ell)]
  have h0 : pair 0 w = header := hP 0 ![header,List.ofFn tape]
  have h1 : pair 1 w = List.ofFn tape := hP 1 ![header,List.ofFn tape]
  have hBlockEq : block w = unary (7^v) := by
    change value 0 (pair 0 w) = _
    rw [h0]
    exact hV 0 a
  have hPrecisionEq : precision w = unary bits := by
    change value 1 (pair 0 w) = _
    rw [h0]
    exact hV 1 a
  have hNof (b : ℕ) : coordinates (selfDelim (unary b)) = unary (3*b) := by
    simpa only [input,List.ofFn_succ,List.ofFn_zero,Matrix.cons_val_zero,tup,List.flatMap_cons,List.flatMap_nil,List.append_nil]
      using hc ![b]
  have hNEq : n w = unary (3*7^v) := by
    change coordinates (selfDelim (block w)) = _
    rw [hBlockEq,hNof]
  have hWidthEq : width w = unary (2*(3*7^v)+bits) := by
    change size (tup [n w,precision w]) = _
    rw [hNEq,hPrecisionEq]
    exact hz ![3*7^v,bits]
  have hSeedEq : seed w = tup [List.ofFn tape,unary 0,unary (2*(3*7^v)+bits)] := by
    have he : w.flatMap (fun _ => ([] : Str)) = [] := List.flatMap_eq_nil_iff.mpr (fun _ _ => rfl)
    have hh : empty w = unary 0 := by
      simp only [empty,StringTransducers.rewriteBits,he,List.append_nil]
      rfl
    change tup [pair 1 w,empty w,width w] = _
    rw [h1,hh,hWidthEq]
  change shuffle (tup [seed w,n w]) = _
  rw [hSeedEq,hNEq,hs]
  simp only [wireList,List.map_ofFn]
  rfl

attribute [local irreducible] protocolScale protocolPreparationJobs protocolPreparationRunTapes

/-- Read the exact ordered permutation chart directly from the full
private tape and the same public boundary as the preparation compiler. -/
theorem protocolPrivatePermutationTable_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ lam C first raw, f (tup [commonInput lam C,unary first,raw]) =
      wireList (List.ofFn (protocolPrivatePermutation lam C first raw)) := by
  obtain ⟨input,hInput,hi⟩ := protocolRosterInputFromTape_polytime
  obtain ⟨firstField,hFirst,hf⟩ := TupleFieldEmitter.extractField_polytime 0
  obtain ⟨chart,hChart,hc⟩ := cvqcPrivate9_privatePermutationTable_polytime
  refine ⟨chart ∘ firstField ∘ input,hChart.comp (hFirst.comp hInput),?_⟩
  intro lam C first raw
  let μ := protocolScale lam C.encode.length
  let v := Nat.clog 3 (μ^3)
  let ell := Nat.clog 2 (μ^3+2*(8*μ)+1)
  let bits := HNTest.NativeMeasurement.protocolCoinPrecision μ
  let tape := protocolPermutationTape lam C first raw
  let header := tup [runPlanHeader v ell bits,List.ofFn tape]
  let js := protocolPreparationJobs lam C
  let tail := tup [preparationJobsCode js,tup (protocolPreparationRunTapes lam C first raw),unary js.length]
  let w := tup [commonInput lam C,unary first,raw]
  have hPacked : input w = tup [] ++ selfDelim header ++ tail := hi lam C first raw
  have hHeader : firstField (input w) = header := (congrArg firstField hPacked).trans (hf [] rfl header tail)
  have hResult : chart header = wireList (List.ofFn (protocolPrivatePermutation lam C first raw)) := hc v ell bits tape
  exact (congrArg chart hHeader).trans hResult

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolAuthenticatedHandoff


set_option autoImplicit false
set_option maxHeartbeats 1700000

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic

/-- Exact physical addresses and private terminal keys reconstructed from the
accepted original preparation transcript. -/
def ProtocolAuthenticatedHandoffSpec (S : QFHEScheme)
    (config geometry offset physicalBase extract : Str → Str) : Prop :=
  ∀ (V : ClassicalVerifier) lam C (tape : Str) (tr : List (Str × Str))
    (p : RSPPublicSetup) [NeZero p.side] (base capacity : ℕ),
    let x := commonInput lam C
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let boundary := (offset x).length
    let plans := protocolRosterPlansFromTape lam C boundary tape
    let N := rspAttemptCount p.calibration p.modes.length p.defect
    let sourceRounds := 2*N+1
    let sourceBits := N*rspAttemptCoinWidth S p.security p.depth p.bits
    let m := mbqcPlanVertices plans
    let first := sourceRounds+mbqcPlanEdgeRounds plans
    let copies := mbqcVerifierCopies 0 0 sourceRounds plans
    let raw := (tr.take sourceRounds).map fun row => row.2.take (V.msgBound x)
    let log := rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes
      (sourceFirstDecoder p.evalCode) tape raw
    let keys := rspMBQCKeyList log m (mbqcKeyTape tape sourceBits m)
    let masks := mbqcMaskTape tape sourceBits m
    let recorded := (List.range (copies.map MBQCVerifierCopy.terminalRounds).sum).map
      (mbqcTerminalKeyAt first copies keys masks V x tr)
    config (tup [x,tape]) = tup [p.encode,tup (plans.map MBQCCopyPlan.encode)] →
    geometry x = tup ((protocolPreparationGeometry lam C).map MBQCDimensions.code) →
    offset x = unary boundary → physicalBase x = unary base → base+m ≤ capacity →
    p.Valid → p.modes = rspPaddedModes p.defect (rspCopyModes (plans.map MBQCCopyPlan.shape)) →
    rspVerifierAccepted S p.security p.depth p.bits p.calibration p.defect p.side p.modes
      (sourceFirstDecoder p.evalCode) tape raw = true →
    first+(copies.map MBQCVerifierCopy.terminalRounds).sum ≤ tr.length →
    extract (V.view x tape tr) = tup [wireList (List.ofFn (protocolPrivatePermutation lam C boundary tape)),
      tup (preparationSelectedRosterBank v base (protocolPreparationJobs lam C)
        (protocolPreparationRevealRows lam C boundary tape) copies recorded)]

/-- The accepted preparation prefix supplies the verifier's private
permutation and the ordered physical leaves with their actual Pauli keys.
The program receives the original clipped view and preserves the copy
addresses of that view's source and terminal phases. -/
theorem protocolAuthenticatedHandoff_polytime {S : QFHEScheme} (hS : S.Efficient)
    {config geometry offset physicalBase : Str → Str} (hConfig : PolyTimeComputable config)
    (hGeometry : PolyTimeComputable geometry) (hOffset : PolyTimeComputable offset)
    (hBase : PolyTimeComputable physicalBase) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ProtocolAuthenticatedHandoffSpec S config geometry offset physicalBase f := by
  obtain ⟨bank,hBank,hb⟩ := rspAcceptedTerminalBank_polytime hS hConfig hGeometry
  obtain ⟨select,hSelect,hs⟩ := protocolSelectedResourceHandoff_polytime
  obtain ⟨permutation,hPermutation,hp⟩ := protocolPrivatePermutationTable_polytime
  choose field hField hF using (fun i : Fin 3 => tupField_polytime i)
  let first := offset ∘ field 0
  have hFirst : PolyTimeComputable first := hOffset.comp (hField 0)
  let base := physicalBase ∘ field 0
  have hPublicBase : PolyTimeComputable base := hBase.comp (hField 0)
  let permInput (w : Str) := tup [field 0 w,first w,field 1 w]
  have hPermInput : PolyTimeComputable permInput := by
    apply tuple_polytime [field 0,first,field 1]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hField 0
    · exact hFirst
    · exact hField 1
  let args (w : Str) := tup [field 0 w,first w,field 1 w,base w,bank w]
  have hArgs : PolyTimeComputable args := by
    apply tuple_polytime [field 0,first,field 1,base,bank]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact hField 0
    · exact hFirst
    · exact hField 1
    · exact hPublicBase
    · exact hBank
  refine ⟨fun w => tup [permutation (permInput w),select (args w)],(hPermutation.comp hPermInput).tup2 (hSelect.comp hArgs),?_⟩
  intro V lam C tape tr p hSide baseIndex capacity x μ v boundary plans N sourceRounds sourceBits m terminalFirst copies raw log keys masks recorded
    hConfigEq hGeo hOffsetEq hBaseEq hCapacity hValid hModes hAccepted hFull
  let w := V.view x tape tr
  let trans := tup (tr.flatMap fun row => [row.1.take (V.msgBound x),row.2.take (V.msgBound x)])
  have h0 : field 0 w = x := hF 0 ![x,tape,trans]
  have h1 : field 1 w = tape := hF 1 ![x,tape,trans]
  have hFirstEq : first w = unary boundary := (congrArg offset h0).trans hOffsetEq
  have hBaseValue : base w = unary baseIndex := (congrArg physicalBase h0).trans hBaseEq
  have hpGeo : geometry x = tup ((plans.map MBQCCopyPlan.dimensions).map MBQCDimensions.code) := by
    rw [show plans.map MBQCCopyPlan.dimensions = protocolPreparationGeometry lam C from
      protocolRosterPlansFromTape_geometry lam C boundary tape]
    exact hGeo
  let bankWord := tup [tup (copies.map MBQCVerifierCopy.code),tup recorded]
  have hBankEq : bank w = bankWord := hb V x tape tr p plans hConfigEq hpGeo hValid hModes hAccepted hFull
  have hArg : args w = tup [x,unary boundary,tape,unary baseIndex,bankWord] := by
    change tup [field 0 w,first w,field 1 w,base w,bank w] = _
    rw [h0,hFirstEq,h1,hBaseValue,hBankEq]
  have hPerm : permutation (permInput w) = wireList (List.ofFn (protocolPrivatePermutation lam C boundary tape)) := by
    change permutation (tup [field 0 w,first w,field 1 w]) = _
    rw [h0,hFirstEq,h1]
    exact hp lam C boundary tape
  have hKeyCount : (copies.map MBQCVerifierCopy.terminalRounds).sum ≤ recorded.length := by
    simp only [recorded,List.length_map,List.length_range,le_refl]
  have hLeaf := hs lam C boundary tape baseIndex capacity sourceRounds recorded hCapacity hKeyCount
  change tup [permutation (permInput w),select (args w)] = _
  rw [hPerm,hArg]
  exact congrArg (fun leaves : Str => tup [wireList (List.ofFn (protocolPrivatePermutation lam C boundary tape)),leaves]) hLeaf

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolDistillationOrderTable


set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval

/-- The secret first-endpoint order from each original private run tape. -/
def protocolDistillationOrderTable (lam : ℕ) (C : TargetCircuit) (first : ℕ) (raw : Str) : List Bool :=
  (protocolPreparationRunTapes lam C first raw).map (fun w => w.getD 0 false)

attribute [local irreducible] protocolScale protocolPreparationJobs protocolPreparationRunTapes

theorem protocolDistillationOrderTable_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ lam C first raw,
      f (tup [commonInput lam C,unary first,raw]) =
        tup ((protocolDistillationOrderTable lam C first raw).map fun b => [b]) := by
  obtain ⟨runs,hRuns,hr⟩ := protocolRosterInputFromTape_polytime
  obtain ⟨field,hField,hf⟩ := tupField_polytime (2 : Fin 4)
  let step (s : Option Bool) (b : Bool) := s.or (some b)
  let first := fun w : Str => [(w.foldl step none).getD false]
  have hFirst : PolyTimeComputable first :=
    FiniteStateReadout.polytime step (fun s => [s.getD false]) none
  have hFold (w : Str) (s : Option Bool) : w.foldl step s = s.or w.head? := by
    induction w generalizing s with
    | nil => cases s <;> rfl
    | cons b bs ih => rw [List.foldl_cons,ih]; cases s <;> rfl
  have hFirst' (w : Str) : first w = [w.getD 0 false] := by
    change [(w.foldl step none).getD false] = _
    rw [hFold]
    cases w <;> rfl
  obtain ⟨emit,hEmit,he⟩ := StackMachineComposition.TupleMap.map_polytime
    (StringTransducers.selfDelim_polytime.comp hFirst)
  refine ⟨fun w => emit (field (runs w)),hEmit.comp (hField.comp hRuns),?_⟩
  intro lam C firstIndex raw
  let w := tup [commonInput lam C,unary firstIndex,raw]
  let tapes := protocolPreparationRunTapes lam C firstIndex raw
  let μ := protocolScale lam C.encode.length
  let v := Nat.clog 3 (μ^3)
  let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
  let bits := HNTest.NativeMeasurement.protocolCoinPrecision μ
  let jobs := protocolPreparationJobs lam C
  let header := tup [runPlanHeader v depth bits,List.ofFn (protocolPermutationTape lam C firstIndex raw)]
  have hRun : runs w = tup [header,preparationJobsCode jobs,tup tapes,unary jobs.length] := hr lam C firstIndex raw
  have hAt : field (runs w) = tup tapes := by
    rw [hRun]
    exact hf ![header,preparationJobsCode jobs,tup tapes,unary jobs.length]
  change emit (field (runs w)) = _
  rw [hAt,he]
  simp only [protocolDistillationOrderTable,tup,List.map_map,List.flatMap_map,Function.comp_def,hFirst']
  rfl

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolFrontPrivateConfig


set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic

/-- First private preparation position, after the source, graph pad, and
measurement mask tapes. Its offset depends only on public geometry. -/
def rspFrontPreparationOffset (S : QFHEScheme) (p : RSPPublicSetup) (plans : List MBQCCopyPlan) : ℕ :=
  rspAttemptCount p.calibration p.modes.length p.defect * rspAttemptCoinWidth S p.security p.depth p.bits +
    4*mbqcPlanVertices plans+mbqcPlanVertices plans

private def cvqcPrivate12_geometryPlans (ds : List MBQCDimensions) : List MBQCCopyPlan :=
  ds.map fun d => ⟨⟨d.1,d.2,none⟩,[]⟩

private theorem cvqcPrivate12_geometryPlans_dimensions (ds : List MBQCDimensions) :
    (cvqcPrivate12_geometryPlans ds).map MBQCCopyPlan.dimensions = ds := by
  induction ds with
  | nil => rfl
  | cons x xs ih => cases x; exact congrArg (List.cons _) ih

private theorem cvqcPrivate12_rspFrontPreparationOffset_of_dimensions (S : QFHEScheme) (C₀ d κ depth bits cap : ℕ)
    (plans qs : List MBQCCopyPlan) (h : plans.map MBQCCopyPlan.dimensions = qs.map MBQCCopyPlan.dimensions)
    (code : Str) :
    rspFrontPreparationOffset S
        (rspSetupFromModes C₀ d κ depth bits cap (rspCopyModes (plans.map MBQCCopyPlan.shape)) code) plans =
      rspFrontPreparationOffset S
        (rspSetupFromModes C₀ d κ depth bits cap (rspCopyModes (qs.map MBQCCopyPlan.shape)) code) qs := by
  have hLen := (rspSetupFromPublicGeometry_sameSizes C₀ d κ depth bits cap plans code).2
  rw [h] at hLen
  have hModes := congrFun (hLen.symm.trans (rspSetupFromPublicGeometry_sameSizes C₀ d κ depth bits cap qs code).2) 1
  have hVerts : mbqcPlanVertices plans = mbqcPlanVertices qs := congrArg (fun ds => (ds.map MBQCDimensions.vertices).sum) h
  change rspAttemptCount C₀ _ d * rspAttemptCoinWidth S κ depth bits + _ + _ =
    rspAttemptCount C₀ _ d * rspAttemptCoinWidth S κ depth bits + _ + _
  rw [show (rspSetupFromModes C₀ d κ depth bits cap (rspCopyModes (plans.map MBQCCopyPlan.shape)) code).modes.length =
    (rspSetupFromModes C₀ d κ depth bits cap (rspCopyModes (qs.map MBQCCopyPlan.shape)) code).modes.length from hModes,hVerts]

private theorem cvqcPrivate12_publicPreparationOffset_polytime {S : QFHEScheme} (hS : S.Efficient) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ (C₀ d κ depth bits cap : ℕ) (plans : List MBQCCopyPlan) (code : Str),
      let ds := plans.map MBQCCopyPlan.dimensions
      let p := rspSetupFromModes C₀ d κ depth bits cap (rspCopyModes (plans.map MBQCCopyPlan.shape)) code
      f (tup [unary C₀,unary d,unary κ,unary depth,unary bits,unary cap,tup (ds.map MBQCDimensions.code),code]) =
        unary (rspFrontPreparationOffset S p plans) := by
  obtain ⟨bounds,hBounds,hb⟩ := rspFrontPublicBounds_polytime hS
  obtain ⟨boundary,hBoundary,he⟩ := TupleFieldEmitter.extractField_polytime 1
  refine ⟨boundary ∘ bounds,hBoundary.comp hBounds,?_⟩
  intro C₀ d κ depth bits cap plans code ds p
  let N := rspAttemptCount p.calibration p.modes.length p.defect
  let r := unary (2*N+1+mbqcPlanEdgeRounds plans+(ds.map MBQCDimensions.terminalRounds).sum)
  let c := unary (rspFrontPreparationOffset S p plans)
  let w := tup [unary C₀,unary d,unary κ,unary depth,unary bits,unary cap,tup (ds.map MBQCDimensions.code),code]
  have hBoundsEq : bounds w = tup [r,c,unary cap] := hb C₀ d κ depth bits cap plans code
  change boundary (bounds w) = c
  rw [hBoundsEq,show tup [r,c,unary cap] = tup [r] ++ selfDelim c ++ tup [unary cap] by
    simp only [tup,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.append_assoc]]
  exact he [r] rfl c (tup [unary cap])

/-- Replace the public geometry field with the full encoded private plan
word and normalize the requested source settings from the same word. -/
private theorem cvqcPrivate12_setupConfigWord_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (C₀ d κ depth bits cap : ℕ) (plans : List MBQCCopyPlan) (geometry code : Str),
      let planWord := tup (plans.map MBQCCopyPlan.encode)
      let p := rspSetupFromModes C₀ d κ depth bits cap (rspCopyModes (plans.map MBQCCopyPlan.shape)) code
      f (tup [tup [unary C₀,unary d,unary κ,unary depth,unary bits,unary cap,geometry,code],planWord]) =
        tup [p.encode,planWord] := by
  obtain ⟨setup,hSetup,hs⟩ := rspSetupFromPrivatePlans_polytime
  choose pair hPair hP using (fun i : Fin 2 => tupField_polytime i)
  choose field hField hF using (fun i : Fin 8 => tupField_polytime i)
  let item (i : Fin 8) := field i ∘ pair 0
  have hItem (i : Fin 8) : PolyTimeComputable (item i) := (hField i).comp (hPair 0)
  let args (w : Str) := tup [item 0 w,item 1 w,item 2 w,item 3 w,item 4 w,item 5 w,pair 1 w,item 7 w]
  have hArgs : PolyTimeComputable args := by
    apply tuple_polytime [item 0,item 1,item 2,item 3,item 4,item 5,pair 1,item 7]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hItem 0
    · exact hItem 1
    · exact hItem 2
    · exact hItem 3
    · exact hItem 4
    · exact hItem 5
    · exact hPair 1
    · exact hItem 7
  refine ⟨fun w => tup [setup (args w),pair 1 w],(hSetup.comp hArgs).tup2 (hPair 1),?_⟩
  intro C₀ d κ depth bits cap plans geometry code planWord p
  let a : Fin 8 → Str := ![unary C₀,unary d,unary κ,unary depth,unary bits,unary cap,geometry,code]
  let w := tup [tup (List.ofFn a),planWord]
  have h0 : pair 0 w = tup (List.ofFn a) := hP 0 ![tup (List.ofFn a),planWord]
  have h1 : pair 1 w = planWord := hP 1 ![tup (List.ofFn a),planWord]
  have hValue (i : Fin 8) : item i w = a i := by
    change field i (pair 0 w) = _
    rw [h0]
    exact hF i a
  have hSet : setup (args w) = p.encode := by
    change setup (tup [item 0 w,item 1 w,item 2 w,item 3 w,item 4 w,item 5 w,pair 1 w,item 7 w]) = _
    rw [show item 0 w = unary C₀ from hValue 0,show item 1 w = unary d from hValue 1,
      show item 2 w = unary κ from hValue 2,show item 3 w = unary depth from hValue 3,
      show item 4 w = unary bits from hValue 4,show item 5 w = unary cap from hValue 5,
      h1,show item 7 w = code from hValue 7]
    exact hs C₀ d κ depth bits cap plans code
  change tup [setup (args w),pair 1 w] = _
  rw [hSet,h1]

/-- Reconstruct the verifier's private preparation table at the end of
its actual source, pad and measurement-mask tape. The boundary is derived
from the common input before the private copy choices are evaluated. -/
theorem protocolFrontPrivateConfig_polytime {S : QFHEScheme} (hS : S.Efficient)
    {parameters : Str → Str} (hParameters : PolyTimeComputable parameters) :
    ∃ (offset config : Str → Str), PolyTimeComputable offset ∧ PolyTimeComputable config ∧
      ∀ lam C (C₀ d κ depth bits cap : ℕ) (code tape : Str),
        let x := commonInput lam C
        let first := (offset x).length
        let plans := protocolRosterPlansFromTape lam C first tape
        let p := rspSetupFromModes C₀ d κ depth bits cap (rspCopyModes (plans.map MBQCCopyPlan.shape)) code
        parameters x = tup [unary C₀,unary d,unary κ,unary depth,unary bits,unary cap,
          tup ((protocolPreparationGeometry lam C).map MBQCDimensions.code),code] →
        offset x = unary (rspFrontPreparationOffset S p plans) ∧
        config (tup [x,tape]) = tup [p.encode,tup (plans.map MBQCCopyPlan.encode)] := by
  obtain ⟨boundary,hBoundary,hb⟩ := cvqcPrivate12_publicPreparationOffset_polytime hS
  obtain ⟨roster,hRoster,hr⟩ := protocolRosterPlansFromTape_polytime
  obtain ⟨attach,hAttach,ha⟩ := cvqcPrivate12_setupConfigWord_polytime
  choose field hField hF using (fun i : Fin 2 => tupField_polytime i)
  let offset := boundary ∘ parameters
  have hOffset : PolyTimeComputable offset := hBoundary.comp hParameters
  let plans (w : Str) := roster (tup [field 0 w,offset (field 0 w),field 1 w])
  have hPlans : PolyTimeComputable plans := by
    apply hRoster.comp
    apply tuple_polytime [field 0,offset ∘ field 0,field 1]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hField 0
    · exact hOffset.comp (hField 0)
    · exact hField 1
  refine ⟨offset,fun w => attach (tup [parameters (field 0 w),plans w]),hOffset,
    hAttach.comp ((hParameters.comp (hField 0)).tup2 hPlans),?_⟩
  intro lam C C₀ d κ depth bits cap code tape x first actual p hParametersEq
  let ds := protocolPreparationGeometry lam C
  let ref := cvqcPrivate12_geometryPlans ds
  let q := rspSetupFromModes C₀ d κ depth bits cap (rspCopyModes (ref.map MBQCCopyPlan.shape)) code
  have hRef : ref.map MBQCCopyPlan.dimensions = ds := cvqcPrivate12_geometryPlans_dimensions ds
  have hAtRef := hb C₀ d κ depth bits cap ref code
  change boundary (tup [unary C₀,unary d,unary κ,unary depth,unary bits,unary cap,
    tup ((ref.map MBQCCopyPlan.dimensions).map MBQCDimensions.code),code]) = unary (rspFrontPreparationOffset S q ref) at hAtRef
  rw [hRef] at hAtRef
  have hOffsetEq : offset x = unary (rspFrontPreparationOffset S q ref) := (congrArg boundary hParametersEq).trans hAtRef
  have hActual : actual.map MBQCCopyPlan.dimensions = ds := protocolRosterPlansFromTape_geometry lam C first tape
  have hSame := cvqcPrivate12_rspFrontPreparationOffset_of_dimensions S C₀ d κ depth bits cap ref actual (hRef.trans hActual.symm) code
  have hOffsetActual : offset x = unary (rspFrontPreparationOffset S p actual) := hOffsetEq.trans (congrArg unary hSame)
  have hFirst : first = rspFrontPreparationOffset S p actual := (congrArg List.length hOffsetActual).trans List.length_replicate
  have hNat : offset x = unary first := hOffsetActual.trans (congrArg unary hFirst.symm)
  refine ⟨hOffsetActual,?_⟩
  let w := tup [x,tape]
  have hx : field 0 w = x := hF 0 ![x,tape]
  have hTape : field 1 w = tape := hF 1 ![x,tape]
  have hp : plans w = tup (actual.map MBQCCopyPlan.encode) := by
    change roster (tup [field 0 w,offset (field 0 w),field 1 w]) = _
    rw [hx,hTape,hNat,hr]
  change attach (tup [parameters (field 0 w),plans w]) = _
  rw [hx,hParametersEq,hp]
  exact ha C₀ d κ depth bits cap actual (tup (ds.map MBQCDimensions.code)) code

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolFrontVerifier


set_option autoImplicit false
set_option maxHeartbeats 1700000

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval

/-- The public cap used by the concrete source and preparation verifier. -/
noncomputable def protocolPreparationFrontCap (source : PublicSource) (b lam : ℕ) (C : TargetCircuit)
    (suffixCap : ℕ) : ℕ :=
  let μ := protocolScale lam C.encode.length
  let p := rspSetupFromPublicGeometry μ (8*μ) (μ^b) protocolSourceDepth (protocolCoinPrecision μ) 0
    (protocolPreparationGeometry lam C) source.circuit.code
  protocolFrontCap p source suffixCap

/-- The private source settings use the actual plan table, including both
trap colors and the angle words of the real copies. -/
noncomputable def protocolPreparationFrontSetup (source : PublicSource) (b lam : ℕ) (C : TargetCircuit)
    (suffixCap : ℕ) (plans : List MBQCCopyPlan) : RSPPublicSetup :=
  let μ := protocolScale lam C.encode.length
  rspSetupFromModes μ (8*μ) (μ^b) protocolSourceDepth (protocolCoinPrecision μ)
    (protocolPreparationFrontCap source b lam C suffixCap)
    (rspCopyModes (plans.map MBQCCopyPlan.shape)) source.circuit.code

theorem protocolPreparationFrontSetup_valid (source : PublicSource) (b lam : ℕ) (C : TargetCircuit)
    (suffixCap : ℕ) (plans : List MBQCCopyPlan) : (protocolPreparationFrontSetup source b lam C suffixCap plans).Valid := by
  let μ := protocolScale lam C.encode.length
  have hμ : 1 ≤ μ := by dsimp only [μ,protocolScale]; omega
  exact rspSetupFromModes_valid μ (8*μ) (μ^b) protocolSourceDepth (protocolCoinPrecision μ)
    (protocolPreparationFrontCap source b lam C suffixCap) _ _ hμ (by omega)

/-- The original source, graph-entangling and terminal preparation
callbacks with a fixed public source family and suffix capacity. -/
def ProtocolPreparationFrontSpec (S : QFHEScheme) (b : ℕ) (suffix : Str → Str)
    (V : ClassicalVerifier) (setup offset config encodeSource : Str → Str)
    (family : ℕ → TargetCircuit → PublicSource) : Prop :=
  ∀ lam C (tape : Str),
    let x := commonInput lam C
    let μ := protocolScale lam C.encode.length
    let src := family lam C
    let plans := protocolRosterPlansFromTape lam C (offset x).length tape
    let ds := protocolPreparationGeometry lam C
    let p := protocolPreparationFrontSetup src b lam C (suffix x).length plans
    letI : NeZero p.side := ⟨(protocolPreparationFrontSetup_valid src b lam C (suffix x).length plans).2.2.2.1.ne'⟩
    let N := rspAttemptCount p.calibration p.modes.length p.defect
    let sourceRounds := 2*N+1
    let sourceBits := N*rspAttemptCoinWidth S p.security p.depth p.bits
    let m := mbqcPlanVertices plans
    let keyTape := mbqcKeyTape tape sourceBits m
    let maskTape := mbqcMaskTape tape sourceBits m
    src.circuit = sourceCircuit ∧
    SourcePacketsFit S (μ^b) protocolSourceDepth src.packetSize src.data src.gates src.reports ∧
    encodeSource x = src.serialInput ∧
    p.Valid ∧ offset x = unary (rspFrontPreparationOffset S p plans) ∧
    config (tup [x,tape]) = tup [p.encode,tup (plans.map MBQCCopyPlan.encode)] ∧
    V.rounds x = sourceRounds+mbqcPlanEdgeRounds plans+(ds.map MBQCDimensions.terminalRounds).sum ∧
    V.coinLen x = rspFrontPreparationOffset S p plans+(protocolPreparationCoinWidths lam C).sum ∧
    V.msgBound x = p.messageCap ∧
    ∀ (tr : List (Str × Str)),
      setup (V.view x tape tr) = p.encode ∧
      RSPMBQCFrontNextSpec S setup V x tape keyTape maskTape tr sourceRounds p plans (V.next (V.view x tape tr)) ∧
      (sourceRounds+mbqcPlanEdgeRounds plans ≤ tr.length →
        let raw := (tr.take sourceRounds).map fun row => row.2.take p.messageCap
        let srcAccept := rspVerifierAccepted S p.security p.depth p.bits p.calibration p.defect p.side p.modes
          (sourceFirstDecoder p.evalCode) tape raw
        let log := rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes
          (sourceFirstDecoder p.evalCode) tape raw
        let keys := rspMBQCKeyList log m keyTape
        let checks := (mbqcVerifierCopies 0 0 sourceRounds plans).map
          (fun q => (q.layout.replay q.choice keys maskTape V x tr).accepts q.layout.columns)
        V.output (V.view x tape tr) = if srcAccept && checks.all id then some [] else none)

/-- Compile preparation using the same public source family as the
honest prover. The suffix capacity can depend on that prover's layout. -/
theorem protocolPreparationFrontVerifierFromSource {S : QFHEScheme} (hS : S.Efficient) (b : ℕ)
    (family : ℕ → TargetCircuit → PublicSource) {encodeSource : Str → Str}
    (hEncodeSource : PolyTimeComputable encodeSource)
    (hSource : ∀ lam C,
      let μ := protocolScale lam C.encode.length
      let d := family lam C
      encodeSource (commonInput lam C) = d.serialInput ∧ d.circuit = sourceCircuit ∧
        SourcePacketsFit S (μ^b) protocolSourceDepth d.packetSize d.data d.gates d.reports)
    {suffix : Str → Str} (hSuffix : PolyTimeComputable suffix) :
    ∃ (V : ClassicalVerifier) (setup offset config : Str → Str),
      V.IsPPT ∧ PolyTimeComputable setup ∧ PolyTimeComputable offset ∧ PolyTimeComputable config ∧
      ProtocolPreparationFrontSpec S b suffix V setup offset config encodeSource family := by
  obtain ⟨parameters,hParameters,hParams⟩ := protocolFrontParametersFromSource_polytime b family hEncodeSource hSource hSuffix
  obtain ⟨offset,config,hOffset,hConfig,hPrivate⟩ := protocolFrontPrivateConfig_polytime hS hParameters
  obtain ⟨extra,hExtra,hLen⟩ := protocolPreparationCoinLen_polytime
  obtain ⟨V,setup,hV,hSetup,hFront⟩ := uniformSourceMBQCVerifier hS hParameters hConfig hExtra
  refine ⟨V,setup,offset,config,hV,hSetup,hOffset,hConfig,?_⟩
  intro lam C tape x μ src plans ds p N sourceRounds sourceBits m keyTape maskTape
  let cap := protocolPreparationFrontCap src b lam C (suffix x).length
  let bits := protocolCoinPrecision μ
  have hParamsEq := hParams lam C
  obtain ⟨hSourceEq,hCircuit,hFit⟩ := hSource lam C
  have hPub : parameters x = tup [unary μ,unary (8*μ),unary (μ^b),unary protocolSourceDepth,unary bits,unary cap,
      tup (ds.map MBQCDimensions.code),src.circuit.code] := hParamsEq
  have hGeo : plans.map MBQCCopyPlan.dimensions = ds := protocolRosterPlansFromTape_geometry lam C (offset x).length tape
  have hValid : ∀ q ∈ plans,q.Valid := protocolRosterPlansFromTape_valid lam C (offset x).length tape
  obtain ⟨hOffsetEq,hConfigEq⟩ := hPrivate lam C μ (8*μ) (μ^b) protocolSourceDepth bits cap src.circuit.code tape hPub
  have hμ : 1 ≤ μ := by dsimp only [μ,protocolScale]; omega
  have hDefect : 0 < 8*μ := by omega
  have hSetupValid : p.Valid := rspSetupFromModes_valid μ (8*μ) (μ^b) protocolSourceDepth bits cap _ _ hμ hDefect
  have hSide : NeZero p.side := ⟨hSetupValid.2.2.2.1.ne'⟩
  have hPubActual : parameters x = tup [unary μ,unary (8*μ),unary (μ^b),unary protocolSourceDepth,unary bits,unary cap,
      tup ((plans.map MBQCCopyPlan.dimensions).map MBQCDimensions.code),src.circuit.code] := by rw [hGeo,hPub]
  obtain ⟨hRounds,hCoins,hCap,hReplay⟩ := @hFront μ (8*μ) (μ^b) protocolSourceDepth bits cap plans
    src.circuit.code x tape hSide hPubActual hConfigEq hμ hDefect hValid
  rw [hGeo] at hRounds
  refine ⟨hCircuit,hFit,hSourceEq,hSetupValid,hOffsetEq,hConfigEq,hRounds,?_,hCap,hReplay⟩
  rw [hLen lam C] at hCoins
  exact hCoins.trans (congrArg (fun k => rspFrontPreparationOffset S p plans+k) List.length_replicate)

/-- The preparation stages on the original common input with their
original shared permutation and private per-run coins. -/
theorem protocolPreparationFrontVerifier {S : QFHEScheme} (hS : S.Efficient) (b : ℕ)
    {suffix : Str → Str} (hSuffix : PolyTimeComputable suffix) :
    ∃ (V : ClassicalVerifier) (setup offset config encodeSource : Str → Str) (family : ℕ → TargetCircuit → PublicSource),
      V.IsPPT ∧ PolyTimeComputable setup ∧ PolyTimeComputable offset ∧ PolyTimeComputable config ∧
      PolyTimeComputable encodeSource ∧ ProtocolPreparationFrontSpec S b suffix V setup offset config encodeSource family := by
  obtain ⟨family,source,hSource,hs⟩ := protocolSourcePublicFamily hS b
  obtain ⟨V,setup,offset,config,hV,hSetup,hOffset,hConfig,h⟩ :=
    protocolPreparationFrontVerifierFromSource hS b family hSource hs hSuffix
  exact ⟨V,setup,offset,config,source,family,hV,hSetup,hOffset,hConfig,hSource,h⟩

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolGadgetTerminalProgram


set_option autoImplicit false
set_option maxHeartbeats 1700000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeProgramEncoding UnaryTupleArithmetic

private abbrev cvqcPrivate14_cnotKind := PreparationTreeKind.cnotPair
private abbrev cvqcPrivate14_blockSize (v : ℕ) := 3*7^v

private theorem cvqcPrivate14_constant_polytime (s : Str) : PolyTimeComputable (fun _ : Str => s) := by
  have he : StringTransducers.rewriteBits s [] (fun _ => []) = fun _ => s := by
    funext w
    simp [StringTransducers.rewriteBits]
  rw [← he]
  exact StringTransducers.rewriteBits_polytime ..

private theorem cvqcPrivate14_gadgetTerminalMember_polytime (b : Bool) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ {ambient : ℕ} (v : ℕ) (place : Fin (cvqcPrivate14_cnotKind.resourceRows v) ↪ Fin ambient),
        f (tup [unary (cvqcPrivate14_blockSize v),wireList (List.ofFn place)]) =
          (List.finRange (cvqcPrivate14_blockSize v)).flatMap (fun i => encLayer [gadgetTerminalInstruction v place b i]) := by
  let ctrl := if b then 29 else 13
  let tgt := if b then 31 else 15
  obtain ⟨source,hSource,hs⟩ := add (mul (constant ctrl) (argument (0 : Fin 2))) (argument 1)
  obtain ⟨target,hTarget,ht⟩ := add (mul (constant tgt) (argument (0 : Fin 2))) (argument 1)
  obtain ⟨lookup,hLookup,hl⟩ := unaryTupleLookup_polytime
  choose field hField hF using (fun j : Fin 2 => tupField_polytime j)
  let width := field 0 ∘ field 0
  let bank := field 1 ∘ field 0
  let args (w : Str) := tup [width w,field 1 w]
  have hArgs : PolyTimeComputable args := ((hField 0).comp (hField 0)).tup2 (hField 1)
  let operand (pos : Str → Str) (w : Str) := lookup (tup [pos (args w),bank w])
  have hOperand (pos : Str → Str) (hp : PolyTimeComputable pos) : PolyTimeComputable (operand pos) :=
    hLookup.comp ((hp.comp hArgs).tup2 ((hField 1).comp (hField 0)))
  let word (w : Str) := encNat 1 ++ encNat 4 ++ operand source w ++ [false] ++ operand target w ++ [false]
  have hWord : PolyTimeComputable word := by
    simpa only [word,List.append_assoc,Function.comp_def] using (StringTransducers.prepend_polytime (encNat 1 ++ encNat 4)).comp
      (((hOperand source hSource).append (cvqcPrivate14_constant_polytime [false])).append
        ((hOperand target hTarget).append (cvqcPrivate14_constant_polytime [false])))
  obtain ⟨loop,hLoop,hLoopSpec⟩ := NativeTemplateStream.indexedRows_polytime hWord
  have hIdEq : StringTransducers.rewriteBits [] [] (fun b => [b]) = id := by
    funext w
    simp [StringTransducers.rewriteBits]
  have hId : PolyTimeComputable (id : Str → Str) := hIdEq ▸ StringTransducers.rewriteBits_polytime ..
  refine ⟨fun w => loop (tup [w,field 0 w]),hLoop.comp (hId.tup2 (hField 0)),?_⟩
  intro ambient v place
  let rows := List.ofFn place
  let header := tup [unary (cvqcPrivate14_blockSize v),wireList rows]
  have hHeader : field 0 header = unary (cvqcPrivate14_blockSize v) := hF 0 ![unary (cvqcPrivate14_blockSize v),wireList rows]
  change loop (tup [header,field 0 header]) = _
  rw [hHeader,hLoopSpec,← TicketRows.finRange_values,List.flatMap_map]
  apply List.flatMap_congr
  intro i _
  let w := tup [header,unary i.val]
  have hPa : field 0 w = header := hF 0 ![header,unary i.val]
  have hPb : field 1 w = unary i.val := hF 1 ![header,unary i.val]
  have hW : width w = unary (cvqcPrivate14_blockSize v) := (congrArg (field 0) hPa).trans hHeader
  have hB : bank w = wireList rows := (congrArg (field 1) hPa).trans
    (hF 1 ![unary (cvqcPrivate14_blockSize v),wireList rows])
  have hArgs' : args w = input ![cvqcPrivate14_blockSize v,i.val] := by
    change tup [width w,field 1 w] = _
    rw [hW,hPb]
    rfl
  have hLookupRow (j : Fin (cvqcPrivate14_cnotKind.resourceRows v)) :
      lookup (tup [unary j.val,wireList rows]) = unary (place j).val := by
    have hBound : j.val < rows.length := by simpa only [rows,List.length_ofFn] using j.isLt
    have hMap : j.val < (rows.map fun i => unary i.val).length := by simpa only [List.length_map] using hBound
    change lookup (tup [unary j.val,tup (rows.map fun i => unary i.val)]) = _
    rw [hl _ _ hMap,List.getElem_map,List.getElem_ofFn]
  have hCtrl : (gadgetTerminalRow v b 0 i).val = ctrl*cvqcPrivate14_blockSize v+i.val := by
    rw [gadgetTerminalRow_val]
    simp [ctrl]
  have hTgt : (gadgetTerminalRow v b 1 i).val = tgt*cvqcPrivate14_blockSize v+i.val := by
    rw [gadgetTerminalRow_val]
    simp [tgt]
  have hSrc : operand source w = unary (place (gadgetTerminalRow v b 0 i)).val := by
    change lookup (tup [source (args w),bank w]) = _
    rw [hArgs',hs,hB]
    change lookup (tup [unary (ctrl*cvqcPrivate14_blockSize v+i.val),wireList rows]) = _
    rw [← hCtrl,hLookupRow]
  have hDst : operand target w = unary (place (gadgetTerminalRow v b 1 i)).val := by
    change lookup (tup [target (args w),bank w]) = _
    rw [hArgs',ht,hB]
    change lookup (tup [unary (tgt*cvqcPrivate14_blockSize v+i.val),wireList rows]) = _
    rw [← hTgt,hLookupRow]
  change word w = _
  simp only [word,hSrc,hDst,encLayer,encStr,List.length_singleton,List.map_cons,List.map_nil,List.flatten_cons,
    List.flatten_nil,List.append_nil,gadgetTerminalInstruction,encInstr,encNat,unary,List.append_assoc]

/-- Serialize the actual terminal gate list using only the first leaf's
ordered public physical addresses and the common block width. -/
theorem gadgetTerminalCircuit_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {ambient : ℕ} (v : ℕ) (place : Fin (cvqcPrivate14_cnotKind.resourceRows v) ↪ Fin ambient),
      f (tup [unary (cvqcPrivate14_blockSize v),wireList (List.ofFn place)]) = encCirc (gadgetTerminalCircuit v place) := by
  obtain ⟨first,hFirst,h0⟩ := cvqcPrivate14_gadgetTerminalMember_polytime false
  obtain ⟨second,hSecond,h1⟩ := cvqcPrivate14_gadgetTerminalMember_polytime true
  obtain ⟨width,hWidth,hw⟩ := tupField_polytime (0 : Fin 2)
  obtain ⟨count,hCount,hc⟩ := mul (constant 2) (argument (0 : Fin 1))
  let countCode (w : Str) := count (selfDelim (width w)) ++ [false]
  have hPrefix : PolyTimeComputable countCode :=
    (hCount.comp (StringTransducers.selfDelim_polytime.comp hWidth)).append
      (cvqcPrivate14_constant_polytime [false])
  refine ⟨fun w => countCode w ++ first w ++ second w,(hPrefix.append hFirst).append hSecond,?_⟩
  intro ambient v place
  let w := tup [unary (cvqcPrivate14_blockSize v),wireList (List.ofFn place)]
  have hSize : width w = unary (cvqcPrivate14_blockSize v) := hw ![unary (cvqcPrivate14_blockSize v),wireList (List.ofFn place)]
  have hPrefix' : countCode w = encNat (2*cvqcPrivate14_blockSize v) := by
    change count (selfDelim (width w)) ++ [false] = _
    rw [hSize,show selfDelim (unary (cvqcPrivate14_blockSize v)) = input ![cvqcPrivate14_blockSize v] from by
      simp [input,tup],hc]
    rfl
  change countCode w ++ first w ++ second w = _
  rw [hPrefix',h0,h1,gadgetTerminalCircuit_members]
  simp only [encCirc,encStr,List.map_append,List.length_append,List.length_map,List.length_finRange,
    List.flatten_append,List.ofFn_eq_map,List.map_map,List.append_assoc]
  rw [Nat.two_mul]
  rfl

/-- Pad the public terminal program to the common interpreter command shape. -/
theorem gadgetTerminalProgram_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {ambient : ℕ} (v : ℕ) (place : Fin (cvqcPrivate14_cnotKind.resourceRows v) ↪ Fin ambient) (gates reports : ℕ),
      2*cvqcPrivate14_blockSize v ≤ gates →
      f (tup [unary ambient,unary gates,unary reports,tup [unary (cvqcPrivate14_blockSize v),wireList (List.ofFn place)]]) =
        gadgetTerminalProgram v place gates reports := by
  obtain ⟨compile,hCompile,hc⟩ := gadgetTerminalCircuit_polytime
  obtain ⟨eval,hEval,he⟩ := evalProgram_polytime
  choose field hField hF using (fun j : Fin 4 => tupField_polytime j)
  let encoded (w : Str) := tup [field 0 w,compile (field 3 w),[]]
  have hEncoded : PolyTimeComputable encoded := by
    apply tuple_polytime [field 0,compile ∘ field 3,fun _ => []]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hField 0
    · exact hCompile.comp (hField 3)
    · exact cvqcPrivate14_constant_polytime []
  let args (w : Str) := tup [field 0 w,field 1 w,field 2 w,encoded w]
  have hArgs : PolyTimeComputable args := by
    apply tuple_polytime [field 0,field 1,field 2,encoded]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals first | exact hField _ | exact hEncoded
  refine ⟨eval ∘ args,hEval.comp hArgs,?_⟩
  intro ambient v place gates reports hGates
  let header := tup [unary (cvqcPrivate14_blockSize v),wireList (List.ofFn place)]
  let a : Fin 4 → Str := ![unary ambient,unary gates,unary reports,header]
  let w := tup (List.ofFn a)
  have hA (i : Fin 4) : field i w = a i := hF i a
  have hE : encoded w = (gadgetTerminalEval v place).encode := by
    change tup [field 0 w,compile (field 3 w),[]] = _
    rw [hA 0,show field 3 w = header from hA 3,hc]
    rfl
  change eval (tup [field 0 w,field 1 w,field 2 w,encoded w]) = _
  rw [hA 0,hA 1,hA 2,hE]
  exact he ambient gates reports (gadgetTerminalEval v place) le_rfl
    ((gadgetTerminalCircuit_gateCount v place).trans_le hGates) (Nat.zero_le reports)

/-- The selected resource bank already contains the original first leaf's
public ordering and private key records. Only its public wire field is used
to prepare the terminal circuit command. -/
theorem gadgetTerminalFirstLeafProgram_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {v base ambient sourceRounds : ℕ} {plans : List MBQCCopyPlan}
      (L : PreparationLeafPlacement cvqcPrivate14_cnotKind v base ambient sourceRounds plans)
      (keys : List Str) (hFirst : 0 < L.selected.length) (gates reports : ℕ),
      2*cvqcPrivate14_blockSize v ≤ gates →
      let copies := mbqcVerifierCopies 0 0 sourceRounds plans
      let bank := preparationSelectedRunBank cvqcPrivate14_cnotKind v base L.first copies keys L.selected
      f (tup [unary ambient,unary gates,unary reports,unary (7^v),tup bank]) =
        gadgetTerminalProgram v (gadgetTerminalFirstLeaf L hFirst) gates reports := by
  obtain ⟨compile,hCompile,hc⟩ := gadgetTerminalProgram_polytime
  obtain ⟨size,hSize,hs⟩ := mul (constant 3) (argument (0 : Fin 1))
  obtain ⟨select,hSelect,hSel⟩ := unaryTupleLookup_polytime
  obtain ⟨wires,hWires,hw⟩ := tupField_polytime (0 : Fin 2)
  choose field hField hF using (fun j : Fin 5 => tupField_polytime j)
  let block (w : Str) := size (selfDelim (field 3 w))
  have hBlock : PolyTimeComputable block := hSize.comp (StringTransducers.selfDelim_polytime.comp (hField 3))
  let first (w : Str) := select (tup [unary 0,field 4 w])
  have hFirstCode : PolyTimeComputable first := hSelect.comp ((cvqcPrivate14_constant_polytime (unary 0)).tup2 (hField 4))
  let data (w : Str) := tup [block w,wires (first w)]
  have hData : PolyTimeComputable data := hBlock.tup2 (hWires.comp hFirstCode)
  let args (w : Str) := tup [field 0 w,field 1 w,field 2 w,data w]
  have hArgs : PolyTimeComputable args := by
    apply tuple_polytime [field 0,field 1,field 2,data]
    intro g hg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl
    all_goals first | exact hField _ | exact hData
  refine ⟨compile ∘ args,hCompile.comp hArgs,?_⟩
  intro v base ambient sourceRounds plans L keys hFirst gates reports hGates copies bank
  let a : Fin 5 → Str := ![unary ambient,unary gates,unary reports,unary (7^v),tup bank]
  let w := tup (List.ofFn a)
  have hA (i : Fin 5) : field i w = a i := hF i a
  have hBlock' : block w = unary (cvqcPrivate14_blockSize v) := by
    change size (selfDelim (field 3 w)) = _
    rw [show field 3 w = unary (7^v) from hA 3]
    simpa only [input,List.ofFn_succ,List.ofFn_zero,List.map_cons,List.map_nil,tup,
      List.flatMap_cons,List.flatMap_nil,List.append_nil,Matrix.cons_val_zero] using hs ![7^v]
  have hBank : 0 < bank.length := by
    simpa only [bank,preparationSelectedRunBank,List.length_map] using hFirst
  let i : Fin L.selected.length := ⟨0,hFirst⟩
  let place := gadgetTerminalFirstLeaf L hFirst
  let start := mbqcTerminalKeyIndex copies (L.copyIndex i).val 0
  let pads := tup ((keys.drop start).take (cvqcPrivate14_cnotKind.resourceRows v))
  have hRecord : bank[0]'hBank = tup [wireList (List.ofFn place),pads] := L.record_eq keys i
  have hFirst' : first w = tup [wireList (List.ofFn place),pads] := by
    change select (tup [unary 0,field 4 w]) = _
    rw [show field 4 w = tup bank from hA 4,hSel bank 0 hBank,hRecord]
  have hData' : data w = tup [unary (cvqcPrivate14_blockSize v),wireList (List.ofFn place)] := by
    change tup [block w,wires (first w)] = _
    rw [hBlock',hFirst',show wires (tup [wireList (List.ofFn place),pads]) = wireList (List.ofFn place)
      from hw ![wireList (List.ofFn place),pads]]
  change compile (tup [field 0 w,field 1 w,field 2 w,data w]) = _
  rw [hA 0,hA 1,hA 2,hData']
  exact hc v place gates reports hGates

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolPreparationRevealCap


set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic

private theorem cvqcPrivate15_framedWord_length (w : Str) : (selfDelim w).length = 2*w.length+1 := by
  simp [selfDelim,Nat.two_mul]
  omega

private theorem cvqcPrivate15_framedPositions_length (n : ℕ) (is : List ℕ) (h : ∀ i ∈ is,i < n) :
    (tup (is.map unary)).length ≤ is.length*(2*n+1) := by
  induction is with
  | nil => simp [tup]
  | cons i is ih =>
    have hi : i < n := h i List.mem_cons_self
    have hs : ∀ j ∈ is,j < n := fun j hj => h j (List.mem_cons_of_mem _ hj)
    rw [show tup ((i::is).map unary) = selfDelim (unary i) ++ tup (is.map unary) from rfl,
      List.length_append,cvqcPrivate15_framedWord_length,List.length_cons,Nat.add_mul]
    simp only [unary,List.length_replicate]
    have ht := ih hs
    omega

private theorem cvqcPrivate15_framedRunReveal_le (needed : ℕ) (plans : List MBQCCopyPlan) :
    (selfDelim (mbqcRunReveal needed plans)).length ≤ 8*(1+plans.length*(2*plans.length)+plans.length) := by
  let mask := mbqcRealMask plans
  let ps := (mbqcRealPositions plans).take needed
  have hMask : mask.length = plans.length := List.length_map ..
  have hPositions : ∀ i ∈ ps,i < plans.length := by
    intro i hi
    have h := List.mem_of_mem_take hi
    exact List.mem_range.mp (List.mem_filter.mp h).1
  have hCount : ps.length ≤ plans.length := by
    have h := (List.length_take_le' needed (mbqcRealPositions plans)).trans
      (List.length_filter_le (fun i => (mbqcRealMask plans).getD i false) (List.range plans.length))
    simpa only [ps,List.length_range] using h
  have hBound := (cvqcPrivate15_framedPositions_length plans.length ps hPositions).trans
    (Nat.mul_le_mul_right (2*plans.length+1) hCount)
  change (selfDelim (tup [mask,tup (ps.map unary)])).length ≤ _
  rw [cvqcPrivate15_framedWord_length,show tup [mask,tup (ps.map unary)] = selfDelim mask ++ selfDelim (tup (ps.map unary)) by simp [tup],
    List.length_append,cvqcPrivate15_framedWord_length,cvqcPrivate15_framedWord_length,hMask]
  calc
    _ ≤ 2*((2*plans.length+1)+(2*(plans.length*(2*plans.length+1))+1))+1 :=
      Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.add_le_add_left
        (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hBound) 1) _)) 1
    _ ≤ _ := by
      let n := plans.length
      have h : 2*((2*n+1)+(2*(n*(2*n+1))+1))+1 = 8*n*n+8*n+5 := by ring
      have h' : 8*(1+n*(2*n)+n) = 16*n*n+8*n+8 := by ring
      change _ ≤ 8*(1+n*(2*n)+n)
      rw [show plans.length = n from rfl,h,h']
      nlinarith

private theorem cvqcPrivate15_preparationRosterReveal_length_le (v ell bits : ℕ) (π : Equiv.Perm (Fin (3*7^v)))
    (jobs : List PreparationTreeKind) (tapes : List Str) (hlen : jobs.length = tapes.length) :
    (tup (preparationRosterReveals v ell bits π jobs tapes)).length ≤
      8*(jobs.map fun k => preparationRunCoinWidth k ell bits).sum := by
  induction jobs generalizing tapes with
  | nil => simp [tup,preparationRosterReveals]
  | cons k ks ih =>
    cases tapes with
    | nil => simp at hlen
    | cons raw rest =>
      let p := preparationRunPlans v π (preparationRunTapeFromWord k ell bits raw)
      let w := mbqcRunReveal (k.realCopies ell) p
      have hLength : p.length = k.copies ell := List.length_ofFn
      have hTail : ks.length = rest.length := by simpa only [List.length_cons,Nat.add_right_cancel_iff] using hlen
      have hHead := cvqcPrivate15_framedRunReveal_le (k.realCopies ell) p
      rw [hLength] at hHead
      have hWidth : 1 + k.copies ell*(2*k.copies ell) + k.copies ell ≤ preparationRunCoinWidth k ell bits := by
        let n := k.copies ell
        change 1+n*(2*n)+n ≤ 1+n*(2*n+bits)+n
        exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left n (Nat.le_add_right _ _)) 1) n
      change (selfDelim w ++ tup (preparationRosterReveals v ell bits π ks rest)).length ≤
        8*(preparationRunCoinWidth k ell bits + (ks.map fun k => preparationRunCoinWidth k ell bits).sum)
      rw [List.length_append,Nat.mul_add]
      exact Nat.add_le_add (hHead.trans (Nat.mul_le_mul_left 8 hWidth)) (ih rest hTail)

/-- A public allowance that covers the complete reveal for every private
permutation, trap subset, and tape, including out-of-range transcript inputs. -/
def protocolPreparationRevealCap (lam : ℕ) (C : TargetCircuit) : ℕ :=
  8*(protocolPreparationCoinWidths lam C).sum

theorem protocolPreparationReveal_length_le (lam : ℕ) (C : TargetCircuit) (first : ℕ) (raw : Str) :
    (protocolPreparationReveal lam C first raw).length ≤ protocolPreparationRevealCap lam C := by
  unfold protocolPreparationReveal protocolPreparationRevealCap
  dsimp only
  apply (cvqcPrivate15_preparationRosterReveal_length_le _ _ _ _ _ _ (protocolPreparationRunTapes_length lam C first raw).symm).trans
  apply Nat.mul_le_mul_left
  unfold protocolPreparationCoinWidths
  rw [List.sum_cons]
  exact Nat.le_add_left _ _

/-- The reveal allowance depends only on the public coin-width roster. -/
theorem protocolPreparationRevealCap_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ lam C, f (commonInput lam C) = unary (protocolPreparationRevealCap lam C) := by
  obtain ⟨width,hWidth,hw⟩ := protocolPreparationCoinLen_polytime
  obtain ⟨scale,hScale,hs⟩ := mul (constant 8) (argument (0 : Fin 1))
  have hScaleAt (n : ℕ) : scale (selfDelim (unary n)) = unary (8*n) := by
    simpa only [input,List.ofFn_succ,List.ofFn_zero,Matrix.cons_val_zero,tup,List.flatMap_cons,List.flatMap_nil,List.append_nil]
      using hs ![n]
  refine ⟨scale ∘ selfDelim ∘ width,hScale.comp (StringTransducers.selfDelim_polytime.comp hWidth),?_⟩
  intro lam C
  change scale (selfDelim (width (commonInput lam C))) = _
  rw [hw,hScaleAt]
  rfl

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolLivePreparedRoster


set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace QSampVerif

/-- Live target wires retain their distinct original prepared addresses.
Every live packet after a gate prefix lies in an already used roster job. -/
structure LivePreparedRoster (v depth logical before : ℕ) (jobs : List PreparationTreeKind) where
  place : Fin logical × Fin (3*7^v) ↪ PreparedRosterAddress v depth jobs
  earlier (i : Fin logical) (j : Fin (3*7^v)) : (place (i,j)).1.val < before

namespace LivePreparedRoster

variable {v depth logical before after writes : ℕ} {jobs : List PreparationTreeKind}

private noncomputable def cvqcPrivate16_replacementAt
    (live : LivePreparedRoster v depth logical before jobs) (operands : Fin writes ↪ Fin logical)
    (fresh : Fin writes × Fin (3*7^v) ↪ PreparedRosterAddress v depth jobs) (i : Fin logical) (j : Fin (3*7^v)) :
    PreparedRosterAddress v depth jobs := by
  classical
  exact if h : ∃ r, operands r = i then fresh (h.choose,j) else live.place (i,j)

/-- Replace only the actual operand slots by the fresh surviving packets.
The global address chart stays injective and advances to the next
chronological roster prefix. -/
noncomputable def replace (live : LivePreparedRoster v depth logical before jobs)
    (operands : Fin writes ↪ Fin logical)
    (fresh : Fin writes × Fin (3*7^v) ↪ PreparedRosterAddress v depth jobs)
    (hBefore : before ≤ after)
    (hNew : ∀ r : Fin writes × Fin (3*7^v), before ≤ (fresh r).1.val ∧ (fresh r).1.val < after) :
    LivePreparedRoster v depth logical after jobs := by
  classical
  refine ⟨⟨fun p => cvqcPrivate16_replacementAt live operands fresh p.1 p.2,?_⟩,?_⟩
  · rintro ⟨i,j⟩ ⟨i',j'⟩ h
    change cvqcPrivate16_replacementAt live operands fresh i j = cvqcPrivate16_replacementAt live operands fresh i' j' at h
    unfold cvqcPrivate16_replacementAt at h
    by_cases hi : ∃ r, operands r = i
    · by_cases hi' : ∃ r, operands r = i'
      · rw [dif_pos hi,dif_pos hi'] at h
        have hp := fresh.injective h
        exact Prod.ext (hi.choose_spec.symm.trans ((congrArg (fun p => operands p.1) hp).trans hi'.choose_spec))
          (congrArg (fun p : Fin writes × Fin (3*7^v) => p.2) hp)
      · rw [dif_pos hi,dif_neg hi'] at h
        have hJob := congrArg (fun p : PreparedRosterAddress v depth jobs => p.1.val) h
        have hOld := live.earlier i' j'
        have hNew' := (hNew (hi.choose,j)).1
        omega
    · by_cases hi' : ∃ r, operands r = i'
      · rw [dif_neg hi,dif_pos hi'] at h
        have hJob := congrArg (fun p : PreparedRosterAddress v depth jobs => p.1.val) h
        have hOld := live.earlier i j
        have hNew' := (hNew (hi'.choose,j')).1
        omega
      · rw [dif_neg hi,dif_neg hi'] at h
        exact live.place.injective h
  · intro i j
    change (cvqcPrivate16_replacementAt live operands fresh i j).1.val < after
    unfold cvqcPrivate16_replacementAt
    split
    · rename_i hi
      exact (hNew (hi.choose,j)).2
    · exact (live.earlier i j).trans_le hBefore

/-- Each successful write lands back at its original logical operand
slot in exactly the new packet's coordinate order. -/
theorem replace_written (live : LivePreparedRoster v depth logical before jobs)
    (operands : Fin writes ↪ Fin logical)
    (fresh : Fin writes × Fin (3*7^v) ↪ PreparedRosterAddress v depth jobs)
    (hBefore : before ≤ after)
    (hNew : ∀ r : Fin writes × Fin (3*7^v), before ≤ (fresh r).1.val ∧ (fresh r).1.val < after)
    (r : Fin writes) (j : Fin (3*7^v)) :
    (live.replace operands fresh hBefore hNew).place (operands r,j) = fresh (r,j) := by
  classical
  have hr : ∃ t, operands t = operands r := ⟨r,rfl⟩
  change cvqcPrivate16_replacementAt live operands fresh (operands r) j = _
  unfold cvqcPrivate16_replacementAt
  rw [dif_pos hr,operands.injective hr.choose_spec]

/-- Logical slots outside this gate keep their exact physical records. -/
theorem replace_kept (live : LivePreparedRoster v depth logical before jobs)
    (operands : Fin writes ↪ Fin logical)
    (fresh : Fin writes × Fin (3*7^v) ↪ PreparedRosterAddress v depth jobs)
    (hBefore : before ≤ after)
    (hNew : ∀ r : Fin writes × Fin (3*7^v), before ≤ (fresh r).1.val ∧ (fresh r).1.val < after)
    (i : Fin logical) (j : Fin (3*7^v)) (hi : ∀ r, operands r ≠ i) :
    (live.replace operands fresh hBefore hNew).place (i,j) = live.place (i,j) := by
  classical
  change cvqcPrivate16_replacementAt live operands fresh i j = _
  unfold cvqcPrivate16_replacementAt
  exact dif_neg (fun ⟨r,hr⟩ => hi r hr)

end LivePreparedRoster

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolPreparationCoinLaw


set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HNTest.NativeMeasurement
open scoped Classical

noncomputable section

attribute [local irreducible] protocolScale protocolPreparationJobs

/-- A private word contains a priority table with independent exact bits
on either side. On a preparation run, these are the order and colors. -/
structure PreparationCoinSlot where
  before : ℕ
  size : ℕ
  after : ℕ

namespace PreparationCoinSlot

private def cvqcPrivate17_priorityWidth (s : PreparationCoinSlot) (bits : ℕ) : ℕ := s.size*(2*s.size+bits)

def width (s : PreparationCoinSlot) (bits : ℕ) : ℕ := s.before+s.cvqcPrivate17_priorityWidth bits+s.after

abbrev Exact (s : PreparationCoinSlot) := Qubits s.before × Qubits s.after

abbrev Order (s : PreparationCoinSlot) := Equiv.Perm (Fin s.size)

private def cvqcPrivate17_seedEquiv (s : PreparationCoinSlot) (bits : ℕ) :
    Qubits (s.width bits) ≃ s.Exact × Qubits (s.cvqcPrivate17_priorityWidth bits) :=
  (qubitsAppendEquiv (s.before+s.cvqcPrivate17_priorityWidth bits) s.after).trans
    (((qubitsAppendEquiv s.before (s.cvqcPrivate17_priorityWidth bits)).prodCongr (Equiv.refl _)).trans
      { toFun := fun ((early,p),late) => ((early,late),p)
        invFun := fun ((early,late),p) => ((early,p),late)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl })

/-- Interpret one fixed-width private word as the unchanged exact bits and
the permutation determined by its priority ranks. -/
def decode (s : PreparationCoinSlot) (bits : ℕ) (seed : Qubits (s.width bits)) : s.Exact × s.Order :=
  let a := s.cvqcPrivate17_seedEquiv bits seed
  (a.1,decodePriorityCoin s.size bits a.2)

/-- Encode exact before and after bits with canonical representatives of
the original priority ranks. -/
def encode (s : PreparationCoinSlot) (bits : ℕ) (exactBits : s.Exact) (π : s.Order) : Qubits (s.width bits) :=
  (s.cvqcPrivate17_seedEquiv bits).symm (exactBits,encodePriorityCoin s.size bits π)

@[simp] theorem decode_encode (s : PreparationCoinSlot) (bits : ℕ) (exactBits : s.Exact) (π : s.Order) :
    s.decode bits (s.encode bits exactBits π) = (exactBits,π) := by
  unfold decode encode
  rw [Equiv.apply_symm_apply]
  change (exactBits,decodePriorityCoin s.size bits (encodePriorityCoin s.size bits π)) = (exactBits,π)
  rw [decodePriorityCoin_encode]

/-- Rewrite the priority window of one literal word while preserving its
independent order bit and colors. -/
def setRanks (s : PreparationCoinSlot) (bits : ℕ) (seed : Qubits (s.width bits)) (π : s.Order) :
    Qubits (s.width bits) :=
  let e := s.cvqcPrivate17_seedEquiv bits
  let raw := e seed
  e.symm (raw.1,priorityTapeExactRanks s.size bits raw.2 π)

@[simp] theorem decode_setRanks (s : PreparationCoinSlot) (bits : ℕ) (seed : Qubits (s.width bits)) (π : s.Order) :
    s.decode bits (s.setRanks bits seed π) = ((s.decode bits seed).1,π) := by
  unfold decode setRanks
  rw [Equiv.apply_symm_apply]
  simp only [decodePriorityCoin_exactRanks]

end PreparationCoinSlot

/-- Decoding the typed run word preserves the actual order bit, color
word and trap subset selected by the verifier. -/
theorem preparationRunTapeFromWord_decoded (k : PreparationTreeKind) (ell bits : ℕ) :
    let s : PreparationCoinSlot := ⟨1,k.copies ell,k.copies ell⟩
    ∀ seed : Qubits (s.width bits),
      let run := preparationRunTapeFromWord k ell bits (List.ofFn seed)
      let choice := s.decode bits seed
      run.order = choice.1.1 0 ∧ run.colors = choice.1.2 ∧
        run.trapMask = permutationSelection (by
          change k.realCopies ell ≤ k.copies ell
          unfold PreparationTreeKind.copies
          omega) choice.2 := by
  intro s seed run choice
  let raw := s.cvqcPrivate17_seedEquiv bits seed
  have hAt (j : ℕ) (h : j < s.width bits) : (List.ofFn seed).getD j false = seed ⟨j,h⟩ := by
    rw [List.getD_eq_getElem _ _ (by rwa [List.length_ofFn]),List.getElem_ofFn]
  have hOrder : run.order = raw.1.1 0 := by
    change (List.ofFn seed).getD 0 false = seed ⟨0,_⟩
    exact hAt 0 _
  have hColors : run.colors = raw.1.2 := by
    funext j
    change (List.ofFn seed).getD (1+k.copies ell*(2*k.copies ell+bits)+j.val) false = seed ⟨_,_⟩
    exact hAt (1+k.copies ell*(2*k.copies ell+bits)+j.val) _
  have hPriority : run.priorities = raw.2 := by
    funext j
    change (List.ofFn seed).getD (1+j.val) false = seed ⟨_,_⟩
    exact hAt (1+j.val) _
  refine ⟨hOrder,hColors,?_⟩
  unfold PreparationRunTape.trapMask
  rw [hPriority]
  rfl

/-- The physical copy plan of a run depends only on its decoded
order bit, selected ranks and independent trap colors. -/
theorem preparationRunPlans_of_sameCoins (k : PreparationTreeKind) (v ell bits : ℕ)
    (π : Equiv.Perm (Fin (3*7^v))) :
    let s : PreparationCoinSlot := ⟨1,k.copies ell,k.copies ell⟩
    ∀ (u w : Qubits (s.width bits)), s.decode bits u = s.decode bits w →
      preparationRunPlans v π (preparationRunTapeFromWord k ell bits (List.ofFn u)) =
        preparationRunPlans v π (preparationRunTapeFromWord k ell bits (List.ofFn w)) := by
  intro s u w hu
  obtain ⟨hU,hUColor,hUMask⟩ := preparationRunTapeFromWord_decoded k ell bits u
  obtain ⟨hW,hWColor,hWMask⟩ := preparationRunTapeFromWord_decoded k ell bits w
  unfold preparationRunPlans
  rw [hU,hUColor,hUMask,hu,← hW,← hWColor,← hWMask]

/-- The first private word is the single shared trap-code permutation.
The remaining words carry the original independent preparation jobs. -/
def protocolPreparationCoinSlots (lam : ℕ) (C : TargetCircuit) : List PreparationCoinSlot :=
  let μ := protocolScale lam C.encode.length
  let v := Nat.clog 3 (μ^3)
  let ell := Nat.clog 2 (μ^3+2*(8*μ)+1)
  ⟨0,3*7^v,0⟩ :: (protocolPreparationJobs lam C).map (fun job => ⟨1,job.copies ell,job.copies ell⟩)

theorem protocolPreparationCoinSlots_widths (lam : ℕ) (C : TargetCircuit) :
    (protocolPreparationCoinSlots lam C).map (fun s => s.width (protocolCoinPrecision (protocolScale lam C.encode.length))) =
      protocolPreparationCoinWidths lam C := by
  unfold protocolPreparationCoinSlots protocolPreparationCoinWidths
  simp only [List.map_cons,List.map_map,Function.comp_def,PreparationCoinSlot.width,PreparationCoinSlot.cvqcPrivate17_priorityWidth,
    preparationRunCoinWidth,Nat.zero_add,Nat.add_zero]

abbrev PreparationExactCoins (s : List PreparationCoinSlot) :=
  (i : Fin s.length) → PreparationCoinSlot.Exact s[i]

abbrev PreparationPermutations (s : List PreparationCoinSlot) :=
  (i : Fin s.length) → PreparationCoinSlot.Order s[i]

/-- Reindex the original contiguous interval by its independent private words. -/
def preparationSlotWords (s : List PreparationCoinSlot) (bits : ℕ) :
    Qubits (s.map (fun x => x.width bits)).sum ≃ ((i : Fin s.length) → Qubits (s[i].width bits)) :=
  let hLen : (s.map (fun x => x.width bits)).length = s.length := List.length_map _
  (indexedTapeSeeds (s.map (fun x => x.width bits))).trans
    { toFun := fun words i => words (Fin.cast hLen.symm i) ∘ Fin.cast (List.getElem_map ..).symm
      invFun := fun words i => words (Fin.cast hLen i) ∘ Fin.cast (List.getElem_map ..)
      left_inv := by intro words; funext i j; rfl
      right_inv := by intro words; funext i j; rfl }

private theorem cvqcPrivate17_prepTapeWords_eq_originalSegments (s : List PreparationCoinSlot) (bits : ℕ)
    (seed : Qubits (s.map (fun x => x.width bits)).sum) (earlier : Str) :
    indexedTapeSegments earlier.length (s.map (fun x => x.width bits)) (earlier++List.ofFn seed) =
      List.ofFn (fun i => List.ofFn (preparationSlotWords s bits seed i)) := by
  rw [indexedTapeSegments_eq_seedWords]
  apply List.ext_getElem
  · simp only [List.length_ofFn,List.length_map]
  · intro j hj hJ
    rw [List.getElem_ofFn,List.getElem_ofFn]
    let i : Fin (s.map (fun x => x.width bits)).length := ⟨j,by simpa only [List.length_ofFn] using hj⟩
    let k : Fin s.length := ⟨j,by simpa only [List.length_ofFn] using hJ⟩
    let hLen : (s.map (fun x => x.width bits)).length = s.length := List.length_map _
    have hCast : Fin.cast hLen.symm k = i := Fin.ext rfl
    let a := indexedTapeSeeds (s.map (fun x => x.width bits)) seed
    change List.ofFn (a i) = List.ofFn (a (Fin.cast hLen.symm k) ∘ Fin.cast (List.getElem_map ..).symm)
    have hWord {n m : ℕ} (hn : n = m) (word : Qubits n) :
        List.ofFn word = List.ofFn (word ∘ Fin.cast hn.symm) := by subst m; rfl
    have he := hWord (List.getElem_map ..) (a (Fin.cast hLen.symm k))
    exact (congrArg (fun t => List.ofFn (a t)) hCast).symm.trans he

/-- Decode the globally shared permutation, the individual trap selection
permutations, and the independent order and color bits from the original
contiguous private tape interval. -/
def decodePreparationCoins (s : List PreparationCoinSlot) (bits : ℕ)
    (seed : Qubits (s.map (fun x => x.width bits)).sum) : PreparationExactCoins s × PreparationPermutations s :=
  let words := preparationSlotWords s bits seed
  (fun i => (s[i].decode bits (words i)).1,fun i => (s[i].decode bits (words i)).2)

/-- Split the original private roster word into its exact order and
color bits, and the original words encoding priority ranks. -/
def preparationCoinExactPriorityEquiv (s : List PreparationCoinSlot) (bits : ℕ) :
    Qubits (s.map (fun x => x.width bits)).sum ≃
      PreparationExactCoins s × ((i : Fin s.length) → Qubits (s[i].cvqcPrivate17_priorityWidth bits)) :=
  (preparationSlotWords s bits).trans
    ((Equiv.piCongrRight (fun i : Fin s.length => s[i].cvqcPrivate17_seedEquiv bits)).trans
      { toFun := fun rows => (fun i => (rows i).1,fun i => (rows i).2)
        invFun := fun (exactBits,priorities) i => (exactBits i,priorities i)
        left_inv := by intro rows; funext i; exact Prod.eta _
        right_inv := fun _ => Prod.eta _ })

theorem preparationCoinExactPriorityEquiv_exact (s : List PreparationCoinSlot) (bits : ℕ)
    (seed : Qubits (s.map (fun x => x.width bits)).sum) :
    (preparationCoinExactPriorityEquiv s bits seed).1 = (decodePreparationCoins s bits seed).1 := rfl

/-- Realize the exact independent private choices in the original
contiguous preparation coin interval. -/
def encodePreparationCoins (s : List PreparationCoinSlot) (bits : ℕ)
    (exactBits : PreparationExactCoins s) (π : PreparationPermutations s) :
    Qubits (s.map (fun x => x.width bits)).sum :=
  (preparationSlotWords s bits).symm (fun i => s[i].encode bits (exactBits i) (π i))

@[simp] theorem decodePreparationCoins_encode (s : List PreparationCoinSlot) (bits : ℕ)
    (exactBits : PreparationExactCoins s) (π : PreparationPermutations s) :
    decodePreparationCoins s bits (encodePreparationCoins s bits exactBits π) = (exactBits,π) := by
  unfold decodePreparationCoins encodePreparationCoins
  rw [Equiv.apply_symm_apply]
  apply Prod.ext <;> funext i <;> simp

/-- Assign fresh independent permutation ranks in the same original
contiguous preparation tape. -/
def preparationCoinSlotsSetRanks (s : List PreparationCoinSlot) (bits : ℕ)
    (seed : Qubits (s.map (fun x => x.width bits)).sum) (π : PreparationPermutations s) :
    Qubits (s.map (fun x => x.width bits)).sum :=
  let e := preparationSlotWords s bits
  e.symm (fun i => s[i].setRanks bits (e seed i) (π i))

@[simp] theorem decodePreparationCoins_setRanks (s : List PreparationCoinSlot) (bits : ℕ)
    (seed : Qubits (s.map (fun x => x.width bits)).sum) (π : PreparationPermutations s) :
    decodePreparationCoins s bits (preparationCoinSlotsSetRanks s bits seed π) =
      ((decodePreparationCoins s bits seed).1,π) := by
  unfold decodePreparationCoins preparationCoinSlotsSetRanks
  rw [Equiv.apply_symm_apply]
  apply Prod.ext <;> funext i <;> simp only [PreparationCoinSlot.decode_setRanks]

/-- Assign exact uniform ranks in the original private preparation tape.
The test can depend on every raw bit, including arbitrary independent
source, pad, and measurement coins outside the preparation interval. -/
theorem preparationCoinSlots_originalTape_expectation_le {E : Type*} [Fintype E] [Nonempty E]
    (s : List PreparationCoinSlot) (bits : ℕ)
    (test : E × Qubits (s.map (fun x => x.width bits)).sum → ℝ)
    (hLower : ∀ w, 0 ≤ test w) (hUpper : ∀ w, test w ≤ 1) :
    let Tape := E × Qubits (s.map (fun x => x.width bits)).sum
    let Perms := PreparationPermutations s
    |(Fintype.card Tape : ℝ)⁻¹ * (∑ w : Tape, test w) - (Fintype.card Tape : ℝ)⁻¹ *
      ∑ w : Tape, (Fintype.card Perms : ℝ)⁻¹ * ∑ π : Perms,
        test (w.1,preparationCoinSlotsSetRanks s bits w.2 π)| ≤ (s.length : ℝ)*((2 : ℝ)^bits)⁻¹ := by
  intro Tape Perms
  let width (i : Fin s.length) := s[i].cvqcPrivate17_priorityWidth bits
  let Seed := (i : Fin s.length) → Qubits (width i)
  let Exact := PreparationExactCoins s
  let Tape' := (E × Exact) × Seed
  let e₀ := preparationSlotWords s bits
  let e₁ := Equiv.piCongrRight (fun i : Fin s.length => s[i].cvqcPrivate17_seedEquiv bits)
  let e₂ : E × ((i : Fin s.length) → s[i].Exact × Qubits (width i)) ≃ Tape' :=
    ⟨fun (a,arr) => ((a,fun i => (arr i).1),fun i => (arr i).2),
      fun ((a,b),w) => (a,fun i => (b i,w i)),
      fun _ => Prod.ext rfl (funext fun _ => rfl),fun _ => rfl⟩
  let e : Tape ≃ Tape' := ((Equiv.refl E).prodCongr (e₀.trans e₁)).trans e₂
  let test' (w : Tape') := test (e.symm w)
  let replace (w : Tape') (π : Perms) : Tape' :=
    (w.1,fun i => priorityTapeExactRanks s[i].size bits (w.2 i) (π i))
  have hReplace (w : Tape) (π : Perms) : e.symm (replace (e w) π) =
      (w.1,preparationCoinSlotsSetRanks s bits w.2 π) := by
    apply Prod.ext
    · rfl
    · rfl
  have hOriginal : (∑ w : Tape, test w) = ∑ w : Tape', test' w :=
    Fintype.sum_equiv e _ _ (fun w => congrArg test (e.symm_apply_apply w).symm)
  have hReordered : (∑ w : Tape, (Fintype.card Perms : ℝ)⁻¹ * ∑ π : Perms,
      test (w.1,preparationCoinSlotsSetRanks s bits w.2 π)) =
      ∑ w : Tape', (Fintype.card Perms : ℝ)⁻¹ * ∑ π : Perms, test' (replace w π) := by
    apply Fintype.sum_equiv e
    intro w
    exact congrArg (_ * ·) (Finset.sum_congr rfl fun π _ => congrArg test (hReplace w π).symm)
  rw [Fintype.card_congr e,hOriginal,hReordered]
  exact priorityTapeArrayExactRanks_expectation_le s.length (fun i => s[i].size) bits test'
    (fun w => hLower _) (fun w => hUpper _)

/-- The finite verifier preparation tape and the exact independent
permutations give any bounded continued experiment within one collision
allowance per original priority word. -/
theorem preparationCoinSlots_expectation_le (s : List PreparationCoinSlot) (bits : ℕ)
    (test : PreparationExactCoins s → PreparationPermutations s → ℝ)
    (hLower : ∀ e π, 0 ≤ test e π) (hUpper : ∀ e π, test e π ≤ 1) :
    let Tape := Qubits (s.map (fun x => x.width bits)).sum
    let Ideal := PreparationExactCoins s × PreparationPermutations s
    |(Fintype.card Tape : ℝ)⁻¹ * (∑ seed : Tape, test (decodePreparationCoins s bits seed).1 (decodePreparationCoins s bits seed).2) -
      (Fintype.card Ideal : ℝ)⁻¹ * (∑ z : Ideal, test z.1 z.2)| ≤ (s.length : ℝ)*((2 : ℝ)^bits)⁻¹ := by
  intro Tape Ideal
  let width (i : Fin s.length) := s[i].cvqcPrivate17_priorityWidth bits
  let Seeds := (i : Fin s.length) → Qubits (width i)
  let E := preparationCoinExactPriorityEquiv s bits
  have hCard : Fintype.card Tape = Fintype.card (PreparationExactCoins s × Seeds) := Fintype.card_congr E
  have hSum : (∑ seed : Tape, test (decodePreparationCoins s bits seed).1 (decodePreparationCoins s bits seed).2) =
      ∑ z : PreparationExactCoins s × Seeds, test z.1 (fun i => decodePriorityCoin s[i].size bits (z.2 i)) :=
    Fintype.sum_equiv E _ _ (fun _ => rfl)
  rw [hCard,hSum]
  exact priorityCoinArray_withPrivateCoins_le s.length (fun i => s[i].size) bits test hLower hUpper

/-- The decoder uses the original indexed permutation and preparation-run
words after the earlier source, pad and measurement-mask bits. -/
theorem protocolPreparationCoinSlots_words (lam : ℕ) (C : TargetCircuit) (earlier : Str) :
    let bits := protocolCoinPrecision (protocolScale lam C.encode.length)
    let slots := protocolPreparationCoinSlots lam C
    ∀ seed : Qubits (slots.map (fun s => s.width bits)).sum,
      indexedTapeSegments earlier.length (protocolPreparationCoinWidths lam C) (earlier++List.ofFn seed) =
        List.ofFn (fun i => List.ofFn (preparationSlotWords slots bits seed i)) := by
  intro bits slots seed
  have hWidths : (slots.map (fun s => s.width bits)) = protocolPreparationCoinWidths lam C :=
    protocolPreparationCoinSlots_widths lam C
  rw [← hWidths]
  exact cvqcPrivate17_prepTapeWords_eq_originalSegments slots bits seed earlier

/-- The shared code permutation decoded from the first private slot is
exactly the permutation the verifier uses for its physical packet charts. -/
theorem protocolPreparationCoinSlots_permutation (lam : ℕ) (C : TargetCircuit) (earlier : Str) :
    let bits := protocolCoinPrecision (protocolScale lam C.encode.length)
    let slots := protocolPreparationCoinSlots lam C
    let first : Fin slots.length := ⟨0,by unfold slots protocolPreparationCoinSlots; simp⟩
    ∀ seed : Qubits (slots.map (fun s => s.width bits)).sum,
      protocolPrivatePermutation lam C earlier.length (earlier++List.ofFn seed) =
        (decodePreparationCoins slots bits seed).2 first := by
  intro bits slots first seed
  let n := 3*7^Nat.clog 3 ((protocolScale lam C.encode.length)^3)
  let a := protocolPermutationTape lam C earlier.length (earlier++List.ofFn seed)
  let row := preparationSlotWords slots bits seed first
  have hRead : (indexedTapeSegments earlier.length (protocolPreparationCoinWidths lam C)
      (earlier++List.ofFn seed)).head? = some (List.ofFn a) := by
    unfold indexedTapeSegments
    have hWidths : protocolPreparationCoinWidths lam C = n*(2*n+bits) :: (protocolPreparationCoinWidths lam C).tail := rfl
    conv_lhs => rw [hWidths,List.ofFn_succ,List.head?_cons]
    rfl
  have hHead := congrArg List.head? (protocolPreparationCoinSlots_words lam C earlier seed)
  have hWord : List.ofFn a = List.ofFn row := by
    rw [hRead] at hHead
    change some (List.ofFn a) = (List.ofFn (fun i => List.ofFn (preparationSlotWords slots bits seed i))).head? at hHead
    rw [List.head?_eq_getElem?,List.getElem?_ofFn,dif_pos (show 0 < slots.length from first.isLt)] at hHead
    exact Option.some.inj hHead
  change decodePriorityCoin n bits a = decodePriorityCoin n bits ((slots[first]).cvqcPrivate17_seedEquiv bits row).2
  apply congrArg (decodePriorityCoin n bits)
  funext i
  let j : Fin (slots[first].width bits) := ⟨i.val,by
    have hi : i.val < n*(2*n+bits) := i.isLt
    change i.val < 0+n*(2*n+bits)+0
    omega⟩
  have hAt := congrArg (fun w : Str => w.getD i.val false) hWord
  change (List.ofFn a).getD i.val false = (List.ofFn row).getD j.val false at hAt
  rw [List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact i.isLt),
    List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact j.isLt),List.getElem_ofFn,List.getElem_ofFn] at hAt
  change a i = row j at hAt
  refine hAt.trans (congrArg row (Fin.ext ?_))
  change i.val = 0+i.val
  omega

/-- Every original run uses the exact fixed-width word in its decoded
slot, with the shared code-permutation word preceding the whole roster. -/
theorem protocolPreparationCoinSlots_runWord (lam : ℕ) (C : TargetCircuit) (earlier : Str) :
    let bits := protocolCoinPrecision (protocolScale lam C.encode.length)
    let depth := Nat.clog 2 ((protocolScale lam C.encode.length)^3+2*(8*protocolScale lam C.encode.length)+1)
    let slots := protocolPreparationCoinSlots lam C
    let jobs := protocolPreparationJobs lam C
    ∀ (seed : Qubits (slots.map (fun s => s.width bits)).sum) (j : Fin jobs.length),
      let k := jobs[j]
      let site : Fin slots.length := ⟨j.val+1,by
        simp only [slots,protocolPreparationCoinSlots,List.length_cons,List.length_map]
        exact Nat.succ_lt_succ j.isLt⟩
      let s : PreparationCoinSlot := ⟨1,k.copies depth,k.copies depth⟩
      let hSlot : slots[site] = s := by
        change (⟨0,3*7^Nat.clog 3 ((protocolScale lam C.encode.length)^3),0⟩ ::
          jobs.map (fun k => (⟨1,k.copies depth,k.copies depth⟩ : PreparationCoinSlot)))[j.val+1] = s
        rw [List.getElem_cons_succ,List.getElem_map]
        rfl
      let word : Qubits (s.width bits) := congrArg (fun S : PreparationCoinSlot => S.width bits) hSlot ▸
        preparationSlotWords slots bits seed site
      (protocolPreparationRunTapes lam C earlier.length (earlier++List.ofFn seed))[j.val]? =
        some (List.ofFn word) ∧
      s.decode bits word = hSlot ▸ (slots[site].decode bits (preparationSlotWords slots bits seed site)) := by
  intro bits depth slots jobs seed j k site s hSlot word
  constructor
  · unfold protocolPreparationRunTapes
    rw [protocolPreparationCoinSlots_words lam C earlier seed,List.getElem?_tail,List.getElem?_ofFn,
      dif_pos site.isLt]
    have hWord {a : PreparationCoinSlot} (h : a = s) (w : Qubits (a.width bits)) :
        List.ofFn w = List.ofFn (congrArg (fun S : PreparationCoinSlot => S.width bits) h ▸ w) := by
      subst a
      rfl
    exact congrArg some (hWord hSlot _)
  · have hDecode {a : PreparationCoinSlot} (h : a = s) (w : Qubits (a.width bits)) :
        s.decode bits (congrArg (fun S : PreparationCoinSlot => S.width bits) h ▸ w) = h ▸ a.decode bits w := by
      subst a
      rfl
    exact hDecode hSlot _

/-- The one shared code permutation and all original preparation runs cost
only `J+1` collision allowances. The tests may be adaptive once those
coins have been sampled. -/
theorem protocolPreparationCoinSlots_expectation_le (lam : ℕ) (C : TargetCircuit) :
    let bits := protocolCoinPrecision (protocolScale lam C.encode.length)
    let slots := protocolPreparationCoinSlots lam C
    let Tape := Qubits (slots.map (fun s => s.width bits)).sum
    let Ideal := PreparationExactCoins slots × PreparationPermutations slots
    ∀ (test : PreparationExactCoins slots → PreparationPermutations slots → ℝ),
      (∀ e π, 0 ≤ test e π) → (∀ e π, test e π ≤ 1) →
      |(Fintype.card Tape : ℝ)⁻¹ * (∑ seed : Tape, test (decodePreparationCoins slots bits seed).1 (decodePreparationCoins slots bits seed).2) -
        (Fintype.card Ideal : ℝ)⁻¹ * (∑ z : Ideal, test z.1 z.2)| ≤
        ((protocolPreparationJobs lam C).length+1 : ℝ)*((2 : ℝ)^bits)⁻¹ := by
  intro bits slots Tape Ideal test hLower hUpper
  have h := preparationCoinSlots_expectation_le slots bits test hLower hUpper
  have hCount : slots.length = (protocolPreparationJobs lam C).length+1 := by
    simp only [slots,protocolPreparationCoinSlots,List.length_cons,List.length_map]
  simpa only [hCount,Nat.cast_add,Nat.cast_one] using h

/-- Switch the independent ranks of the literal original private tape
for a bounded continued protocol experiment. The error counts the one
code-permutation word and the words of all original preparation jobs. -/
theorem protocolPreparationCoinSlots_originalTape_expectation_le {E : Type*} [Fintype E] [Nonempty E]
    (lam : ℕ) (C : TargetCircuit) :
    let bits := protocolCoinPrecision (protocolScale lam C.encode.length)
    let slots := protocolPreparationCoinSlots lam C
    let Tape := E × Qubits (slots.map (fun s => s.width bits)).sum
    let Perms := PreparationPermutations slots
    ∀ (test : Tape → ℝ), (∀ w, 0 ≤ test w) → (∀ w, test w ≤ 1) →
      |(Fintype.card Tape : ℝ)⁻¹ * (∑ w : Tape, test w) - (Fintype.card Tape : ℝ)⁻¹ *
        ∑ w : Tape, (Fintype.card Perms : ℝ)⁻¹ * ∑ π : Perms,
          test (w.1,preparationCoinSlotsSetRanks slots bits w.2 π)| ≤
        ((protocolPreparationJobs lam C).length+1 : ℝ)*((2 : ℝ)^bits)⁻¹ := by
  intro bits slots Tape Perms test hLower hUpper
  have h := preparationCoinSlots_originalTape_expectation_le slots bits test hLower hUpper
  have hCount : slots.length = (protocolPreparationJobs lam C).length+1 := by
    simp only [slots,protocolPreparationCoinSlots,List.length_cons,List.length_map]
  simpa only [hCount,Nat.cast_add,Nat.cast_one] using h

end

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolExactPreparationRoster


set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 11500

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval HNTest.NativeMeasurement

attribute [local irreducible] protocolScale protocolPreparationJobs Fintype.equivFin

noncomputable section

/-- Equal decoded priority choices preserve the real/trap plans, original
reveal and all original gadget orders. The exact representative can
therefore be used at the full verifier boundary. -/
theorem protocolPreparationRoster_of_sameCoins (lam : ℕ) (C : TargetCircuit) (earlier : Str) :
    let bits := protocolCoinPrecision (protocolScale lam C.encode.length)
    let slots := protocolPreparationCoinSlots lam C
    ∀ u w : Qubits (slots.map (fun s => s.width bits)).sum,
      decodePreparationCoins slots bits u = decodePreparationCoins slots bits w →
      let left := earlier++List.ofFn u
      let right := earlier++List.ofFn w
      protocolPrivatePermutation lam C earlier.length left = protocolPrivatePermutation lam C earlier.length right ∧
      protocolRosterPlansFromTape lam C earlier.length left = protocolRosterPlansFromTape lam C earlier.length right ∧
      protocolPreparationRevealRows lam C earlier.length left = protocolPreparationRevealRows lam C earlier.length right ∧
      protocolPreparationReveal lam C earlier.length left = protocolPreparationReveal lam C earlier.length right ∧
      protocolDistillationOrderTable lam C earlier.length left = protocolDistillationOrderTable lam C earlier.length right := by
  intro bits slots u w hDecode left right
  let μ := protocolScale lam C.encode.length
  let v := Nat.clog 3 (μ^3)
  let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
  let jobs := protocolPreparationJobs lam C
  let start := earlier.length
  let π := protocolPrivatePermutation lam C start left
  let L := protocolPreparationRunTapes lam C start left
  let R := protocolPreparationRunTapes lam C start right
  have hπ : π = protocolPrivatePermutation lam C start right := by
    unfold π left right start
    rw [protocolPreparationCoinSlots_permutation lam C earlier u,protocolPreparationCoinSlots_permutation lam C earlier w,hDecode]
  have hL : L.length = jobs.length := protocolPreparationRunTapes_length ..
  have hR : R.length = jobs.length := protocolPreparationRunTapes_length ..
  have hAt (j : Fin jobs.length) :
      let a := preparationRunTapeFromWord jobs[j] depth bits (L.getD j.val [])
      let b := preparationRunTapeFromWord jobs[j] depth bits (R.getD j.val [])
      a.order = b.order ∧ preparationRunPlans v π a = preparationRunPlans v π b := by
    obtain ⟨hWordL,hDecodeL⟩ := protocolPreparationCoinSlots_runWord lam C earlier u j
    obtain ⟨hWordR,hDecodeR⟩ := protocolPreparationCoinSlots_runWord lam C earlier w j
    let k := jobs[j]
    let site : Fin slots.length := ⟨j.val+1,by
      simp only [slots,protocolPreparationCoinSlots,List.length_cons,List.length_map]
      exact Nat.succ_lt_succ j.isLt⟩
    have hDecoded : slots[site].decode bits (preparationSlotWords slots bits u site) =
        slots[site].decode bits (preparationSlotWords slots bits w site) := by
      apply Prod.ext
      · exact congrFun (congrArg Prod.fst hDecode) site
      · exact congrFun (congrArg Prod.snd hDecode) site
    let s : PreparationCoinSlot := ⟨1,k.copies depth,k.copies depth⟩
    have hs : slots[site] = s := by
      change (⟨0,3*7^v,0⟩ :: jobs.map (fun k => (⟨1,k.copies depth,k.copies depth⟩ : PreparationCoinSlot)))[j.val+1] = s
      rw [List.getElem_cons_succ,List.getElem_map]
      rfl
    let localWord (z : Qubits (slots.map (fun s => s.width bits)).sum) : Qubits (s.width bits) :=
      congrArg (fun S : PreparationCoinSlot => S.width bits) hs ▸ preparationSlotWords slots bits z site
    have hLocal : s.decode bits (localWord u) = s.decode bits (localWord w) :=
      hDecodeL.trans ((congrArg (fun q : slots[site].Exact × slots[site].Order =>
        (hs ▸ q : s.Exact × s.Order)) hDecoded).trans hDecodeR.symm)
    have hEL : L.getD j.val [] = List.ofFn (localWord u) := by
      rw [List.getD_eq_getElem?_getD,show L[j.val]? = some (List.ofFn (localWord u)) from hWordL]
      rfl
    have hER : R.getD j.val [] = List.ofFn (localWord w) := by
      rw [List.getD_eq_getElem?_getD,show R[j.val]? = some (List.ofFn (localWord w)) from hWordR]
      rfl
    dsimp only
    rw [hEL,hER]
    refine ⟨?_,preparationRunPlans_of_sameCoins k v depth bits π (localWord u) (localWord w) hLocal⟩
    exact (preparationRunTapeFromWord_decoded k depth bits (localWord u)).1.trans
      ((congrArg (fun q : s.Exact × s.Order => q.1.1 0) hLocal).trans
        (preparationRunTapeFromWord_decoded k depth bits (localWord w)).1.symm)
  let plans (tape : List Str) := (jobs.zip tape).map fun (k,word) =>
    (k,preparationRunPlans v π (preparationRunTapeFromWord k depth bits word))
  have hPlans : plans L = plans R := by
    apply List.ext_getElem
    · simp [plans,hL,hR]
    · intro i hi hj
      have hJob : i < jobs.length := by simpa [plans,hL] using hi
      have hLi : i < L.length := hL ▸ hJob
      have hRi : i < R.length := hR ▸ hJob
      let render (p : PreparationTreeKind × Str) :=
        (p.1,preparationRunPlans v π (preparationRunTapeFromWord p.1 depth bits p.2))
      change ((jobs.zip L).map render)[i] = ((jobs.zip R).map render)[i]
      rw [List.getElem_map,List.getElem_map,List.getElem_zip,List.getElem_zip]
      have h := (hAt ⟨i,hJob⟩).2
      rw [List.getD_eq_getElem _ _ hLi,List.getD_eq_getElem _ _ hRi] at h
      exact congrArg (jobs[i], ·) h
  refine ⟨hπ,?_,?_,?_,?_⟩
  · change preparationRosterPlans v depth bits π jobs L =
      preparationRosterPlans v depth bits (protocolPrivatePermutation lam C start right) jobs R
    rw [← hπ]
    have h := congrArg (List.flatMap Prod.snd) hPlans
    simpa only [plans,List.flatMap_map,Function.comp_def,preparationRosterPlans] using h
  · change preparationRosterRevealRows v depth bits π jobs L =
      preparationRosterRevealRows v depth bits (protocolPrivatePermutation lam C start right) jobs R
    rw [← hπ]
    have h := congrArg (fun p : List (PreparationTreeKind × List MBQCCopyPlan) =>
      p.map (fun (_,ps) => (mbqcRealMask ps,mbqcRealPositions ps))) hPlans
    simpa only [plans,List.map_map,Function.comp_def,preparationRosterRevealRows] using h
  · change tup (preparationRosterReveals v depth bits π jobs L) =
      tup (preparationRosterReveals v depth bits (protocolPrivatePermutation lam C start right) jobs R)
    rw [← hπ]
    have h := congrArg (fun p : List (PreparationTreeKind × List MBQCCopyPlan) =>
      tup (p.map fun (k,ps) => mbqcRunReveal (k.realCopies depth) ps)) hPlans
    simpa only [plans,List.map_map,Function.comp_def,preparationRosterReveals] using h
  · change L.map (fun w => w.getD 0 false) = R.map (fun w => w.getD 0 false)
    apply List.ext_getElem
    · simp [hL,hR]
    · intro i hi hj
      have hLi : i < L.length := by simpa only [List.length_map] using hi
      have hRi : i < R.length := by simpa only [List.length_map] using hj
      have h := (hAt ⟨i,hL ▸ hLi⟩).1
      rw [List.getD_eq_getElem _ _ hLi,List.getD_eq_getElem _ _ hRi] at h
      rw [List.getElem_map,List.getElem_map]
      exact h

end

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolOriginalRankedTrapCoins


set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 10000

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity
open scoped Classical

noncomputable section

/-- The trap positions of one fixed-size original selection, written as
an ordinary subset of the physical copy index. -/
def originalRunSelectionFinset {n k : ℕ} (w : FixedSelection n k) : Finset (Fin n) :=
  Finset.univ.filter (fun i => w.val i = true)

private def cvqcPrivate19_originalRunSelectionEquiv (n k : ℕ) :
    FixedSelection n k ≃ ↥((Finset.univ : Finset (Fin n)).powersetCard k) where
  toFun w := ⟨originalRunSelectionFinset w,Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,by
    unfold originalRunSelectionFinset
    rw [← selectionCount_eq_card]
    exact w.property⟩⟩
  invFun w := ⟨fun i => decide (i ∈ w.val),by
    rw [selectionCount_eq_card]
    have hSet : Finset.univ.filter (fun i => i ∈ w.val) = w.val := by ext i; simp
    simpa only [decide_eq_true_eq,hSet] using (Finset.mem_powersetCard.mp w.property).2⟩
  left_inv w := by
    apply Subtype.ext
    funext i
    simp only [originalRunSelectionFinset,Finset.mem_filter,Finset.mem_univ,true_and]
    cases w.val i <;> rfl
  right_inv w := by
    apply Subtype.ext
    ext i
    simp only [originalRunSelectionFinset,Finset.mem_filter,Finset.mem_univ,true_and,decide_eq_true_eq]

private def cvqcPrivate19_originalRunComplementEquiv (n k : ℕ) (h : n = 2*k) :
    ↥((Finset.univ : Finset (Fin n)).powersetCard k) ≃ ↥((Finset.univ : Finset (Fin n)).powersetCard k) where
  toFun w := ⟨Finset.univ \ w.val,Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,by
    have hCount := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ w.val)
    rw [(Finset.mem_powersetCard.mp w.property).2,Finset.card_univ,Fintype.card_fin] at hCount
    omega⟩⟩
  invFun w := ⟨Finset.univ \ w.val,Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,by
    have hCount := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ w.val)
    rw [(Finset.mem_powersetCard.mp w.property).2,Finset.card_univ,Fintype.card_fin] at hCount
    omega⟩⟩
  left_inv w := by apply Subtype.ext; ext i; simp
  right_inv w := by apply Subtype.ext; ext i; simp

private theorem cvqcPrivate19_originalPermutationSelection_expectation {n k : ℕ} (hk : k ≤ n) (f : FixedSelection n k → ℝ) :
    (n.factorial : ℝ)⁻¹ * ∑ π : Equiv.Perm (Fin n), f (permutationSelection hk π) =
      (n.choose k : ℝ)⁻¹ * ∑ w : FixedSelection n k, f w := by
  have hMeasure (w : FixedSelection n k) :
      (∑ π : Equiv.Perm (Fin n), (n.factorial : ℝ)⁻¹ * permutationSelectionKernel hk π w) = (n.choose k : ℝ)⁻¹ := by
    simpa only [applyFiniteKernel,one_div] using congrFun (permutationSelection_uniform hk) w
  have hPoint (π : Equiv.Perm (Fin n)) :
      (n.factorial : ℝ)⁻¹ * f (permutationSelection hk π) =
        ∑ w : FixedSelection n k, ((n.factorial : ℝ)⁻¹ * permutationSelectionKernel hk π w) * f w := by
    simp [permutationSelectionKernel,mul_ite,ite_mul]
  rw [Finset.mul_sum,Finset.mul_sum]
  simp only [hPoint]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun w _ => by rw [← Finset.sum_mul,hMeasure])

/-- Holding the original order bit fixed, the exact encoded private job
word samples an independent uniform real subset and trap-color word.
The reader uses the actual decoded order, selection and colors. -/
theorem originalPreparationRun_rankColorAverage (k : PreparationTreeKind) (ell bits : ℕ) (order : Bool)
    (read : Bool → Finset (Fin (k.copies ell)) → (Fin (k.copies ell) → Bool) → ℝ) :
    let slot : PreparationCoinSlot := ⟨1,k.copies ell,k.copies ell⟩
    let n := k.copies ell
    let size := k.realCopies ell
    let bank : Finset (Fin n) := Finset.univ
    let run (rank : Equiv.Perm (Fin n)) (color : Fin n → Bool) :=
      preparationRunTapeFromWord k ell bits (List.ofFn (slot.encode bits ((fun _ => order),color) rank))
    (n.factorial : ℝ)⁻¹ * (∑ rank : Equiv.Perm (Fin n), ((2 : ℝ)^n)⁻¹ * ∑ color : Fin n → Bool,
      read (run rank color).order (bank \ originalRunSelectionFinset (run rank color).trapMask) (run rank color).colors) =
    (∑ real ∈ bank.powersetCard size, ((2 : ℝ)^n)⁻¹ * ∑ color : Fin n → Bool, read order real color) /
      (bank.powersetCard size).card := by
  intro slot n size bank run
  have hSize : size ≤ n := by unfold size n PreparationTreeKind.copies; omega
  have hRun (rank : Equiv.Perm (Fin n)) (color : Fin n → Bool) :
      read (run rank color).order (bank \ originalRunSelectionFinset (run rank color).trapMask) (run rank color).colors =
        read order (bank \ originalRunSelectionFinset (permutationSelection hSize rank)) color := by
    have hDecode := preparationRunTapeFromWord_decoded k ell bits (slot.encode bits ((fun _ => order),color) rank)
    dsimp only at hDecode
    rw [PreparationCoinSlot.decode_encode] at hDecode
    have hOrder : (run rank color).order = order := hDecode.1
    have hColors : (run rank color).colors = color := hDecode.2.1
    have hSelect : (run rank color).trapMask = permutationSelection hSize rank := hDecode.2.2
    rw [hOrder,hColors,hSelect]
  let payoff (real : Finset (Fin n)) := ((2 : ℝ)^n)⁻¹ * ∑ color : Fin n → Bool, read order real color
  simp only [hRun]
  change (n.factorial : ℝ)⁻¹ * ∑ rank : Equiv.Perm (Fin n), payoff (bank \ originalRunSelectionFinset (permutationSelection hSize rank)) = _
  have hAverage := cvqcPrivate19_originalPermutationSelection_expectation hSize (fun trap => payoff (bank \ originalRunSelectionFinset trap))
  rw [hAverage]
  have hCopies : n = 2*size := rfl
  let E := (cvqcPrivate19_originalRunSelectionEquiv n size).trans (cvqcPrivate19_originalRunComplementEquiv n size hCopies)
  have hShift := E.sum_comp (fun real => payoff real.val)
  change (∑ trap : FixedSelection n size, payoff (bank \ originalRunSelectionFinset trap)) =
    ∑ real : ↥(bank.powersetCard size), payoff real.val at hShift
  change (n.choose size : ℝ)⁻¹ * (∑ trap : FixedSelection n size, payoff (bank \ originalRunSelectionFinset trap)) =
    (∑ real ∈ bank.powersetCard size, payoff real) / (bank.powersetCard size).card
  rw [hShift,Finset.sum_coe_sort,div_eq_mul_inv,mul_comm]
  simp only [bank,Finset.card_powersetCard,Finset.card_univ,Fintype.card_fin]

/-- Charge the original rank and color average to the detected-copy
support, with a common nonnegative reference across the private choices. -/
theorem originalPreparationRun_rankColorTrapBound (k : PreparationTreeKind) (ell bits : ℕ) (order : Bool)
    (support : Finset (Fin (k.copies ell))) (passes : Fin (k.copies ell) → Bool → Bool)
    (hReject : ∀ i ∈ support, ∃ color, passes i color = false) (reference : ℝ) (hRef : 0 ≤ reference)
    (mass : Equiv.Perm (Fin (k.copies ell)) → (Fin (k.copies ell) → Bool) → ℝ) :
    let slot : PreparationCoinSlot := ⟨1,k.copies ell,k.copies ell⟩
    let n := k.copies ell
    let _size := k.realCopies ell
    let _bank : Finset (Fin n) := Finset.univ
    let run (rank : Equiv.Perm (Fin n)) (color : Fin n → Bool) :=
      preparationRunTapeFromWord k ell bits (List.ofFn (slot.encode bits ((fun _ => order),color) rank))
    (∀ rank color,
      mass rank color ≤ reference * if ∀ i ∈ originalRunSelectionFinset (run rank color).trapMask,
        passes i ((run rank color).colors i) = true then 1 else 0) →
    (n.factorial : ℝ)⁻¹ * (∑ rank : Equiv.Perm (Fin n), ((2 : ℝ)^n)⁻¹ * ∑ color : Fin n → Bool, mass rank color) ≤
      reference * (3/4 : ℝ)^support.card := by
  intro slot n size bank run hMass
  let reader (_ : Bool) (real : Finset (Fin n)) (color : Fin n → Bool) :=
    reference * if ∀ i ∈ bank \ real, passes i (color i) = true then 1 else 0
  have hRun (rank : Equiv.Perm (Fin n)) (color : Fin n → Bool) :
      mass rank color ≤ reader (run rank color).order (bank \ originalRunSelectionFinset (run rank color).trapMask)
        (run rank color).colors := by
    have hComp (u : Finset (Fin n)) : bank \ (bank \ u) = u := by ext i; simp [bank]
    simpa only [reader,hComp] using hMass rank color
  have hAvg := originalPreparationRun_rankColorAverage k ell bits order reader
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun rank _ =>
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun colors _ => hRun rank colors)) (by positivity))) (by positivity)).trans ?_
  rw [hAvg]
  have hColor (real : Finset (Fin n)) :
      ((2 : ℝ)^n)⁻¹ * ∑ color : Fin n → Bool, reader order real color = reference * trapColorsAllPass (bank \ real) passes := by
    unfold reader trapColorsAllPass
    rw [Fintype.card_fin,← Finset.mul_sum,mul_left_comm]
    apply congrArg (fun total : ℝ => reference * (((2 : ℝ)^n)⁻¹ * total))
    refine Finset.sum_congr rfl (fun color _ => ?_)
    apply congrArg (fun inst : Decidable (∀ i ∈ bank \ real, passes i (color i) = true) => @ite ℝ _ inst 1 0)
    exact Subsingleton.elim _ _
  change (∑ real ∈ bank.powersetCard size, ((2 : ℝ)^n)⁻¹ * ∑ color : Fin n → Bool, reader order real color) /
    (bank.powersetCard size).card ≤ _
  simp only [hColor,← Finset.mul_sum]
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (cutAndChoose_trapColors_accept_le bank support size
    (by simp only [bank,Finset.card_univ,Fintype.card_fin]; rfl) (Finset.subset_univ _) passes hReject) hRef

end

end QSampVerif.HNTest.NativeMeasurement

end


