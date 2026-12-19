-- Prove2me | Definitions.hex_8d.hex_fc.Def_CVQC_CCZ_320db217f8
-- name    : CVQC_CCZ_320db217f8
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T18:27:53.973614+00:00
-- url     : https://prove2.me/theorems/8dfc49ed-cd6f-5fd3-b94a-efe617e150f4
-- title:
--   CCZ Root Schedule
-- statement:
--   - **CCZ Root Schedule.** The native CCZ roots occur in the original preparation roster order, and each index is the first job of its own complete gate block.
--   - **CCZ Native Global Clock.** The common request at an absolute round within the native CCZ stage. The base address is read from the original preparation jobs.
--   - **CCZ Clock Runtime.** Immutable data read from the original accepted preparation context. The physical packet width and both arity powers share its original depth.
--   - **CCZ Global Reply.** Feed the same state request used by the literal command to the private reply machine, adding only the original clipped report and order table.
--
--   The corresponding formal source files are [Lem_QSampVerif_ProtocolCCZRootSchedule](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolCCZRootSchedule.lean), [Lem_QSampVerif_CCZNativeGlobalClock](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeGlobalClock.lean), [Lem_QSampVerif_ProtocolCCZClockRuntime](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolCCZClockRuntime.lean), [Lem_QSampVerif_ProtocolCCZGlobalReply](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolCCZGlobalReply.lean), [Lem_QSampVerif_ProtocolCCZRun](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolCCZRun.lean), [Lem_QSampVerif_ProtocolCCZRunReplay](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolCCZRunReplay.lean), [Lem_QSampVerif_ProtocolCCZViewContext](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolCCZViewContext.lean), [Lem_QSampVerif_ProtocolCCZRunSend](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolCCZRunSend.lean), [Lem_QSampVerif_ProtocolCCZViewReplay](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolCCZViewReplay.lean), [Lem_QSampVerif_ProtocolCCZViewCallbacks](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolCCZViewCallbacks.lean), [Lem_QSampVerif_ProtocolCCZLiteralPrefix](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolCCZLiteralPrefix.lean), [Lem_QSampVerif_ProtocolCCZLiteralAcceptedTrajectory](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolCCZLiteralAcceptedTrajectory.lean), [Lem_QSampVerif_ProtocolCCZStaticNodeCommands](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolCCZStaticNodeCommands.lean), [Lem_QSampVerif_ProtocolCCZOriginalNodeClipping](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolCCZOriginalNodeClipping.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolCCZRootSchedule.lean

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

import Definitions.hex_fa.hex_0c.Def_CVQC_CCZ_12d64a49da
import Definitions.hex_4c.hex_ce.Def_CVQC_FourState_60c1695536
import Definitions.hex_04.hex_91.Def_CVQC_CCZ_4356b4ed06
import Definitions.hex_53.hex_e8.Def_CVQC_CCZ_f40e83122b
import Definitions.hex_05.hex_e0.Def_CVQC_Protocol_d53fdb115b
import Definitions.hex_62.hex_fc.Def_CVQC_CCZ_dc498d2dcb
import Definitions.hex_fb.hex_b1.Def_CVQC_QuantumCircuits_4cdd1a595e
import Definitions.hex_86.hex_b3.Def_CVQC_QuantumCircuits_d5ded99746
import Definitions.hex_ce.hex_33.Def_CVQC_CCZ_826aa7c2f6


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolCCZRootSchedule


set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic

/-- The native CCZ roots occur in the original preparation roster order,
and each index is the first job of its own complete gate block. -/
def cczRootJobIndices (jobs : List PreparationTreeKind) : List ℕ :=
  (List.range jobs.length).filter (fun j => decide (jobs.getD j .ccz = .ccz))

theorem cczRootJobIndices_length (jobs : List PreparationTreeKind) :
    (cczRootJobIndices jobs).length = (jobs.filter fun k => decide (k = .ccz)).length := by
  have hList : (List.range jobs.length).map (fun j => jobs.getD j .ccz) = jobs := by
    apply List.ext_getElem
    · simp
    · intro j hj hJ
      rw [List.getElem_map,List.getElem_range,List.getD_eq_getElem _ _ hJ]
  have hMap : (cczRootJobIndices jobs).map (fun j => jobs.getD j .ccz) =
      jobs.filter (fun k => decide (k = .ccz)) := by
    conv_rhs => rw [← hList]
    simp only [cczRootJobIndices,List.filter_map,Function.comp_def]
  simpa only [List.length_map] using congrArg List.length hMap

theorem cczRootJobIndices_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ jobs : List PreparationTreeKind, f (preparationJobsCode jobs) = tup ((cczRootJobIndices jobs).map unary) :=
  QSampVerif.preparationJobIndices_polytime (fun k => decide (k = .ccz))

private theorem cvqcPrivate1_cczGateJobs_first (nodes : ℕ) :
    ∃ rest, gatePreparationJobs nodes true = .ccz :: rest ∧ .ccz ∉ rest := by
  let rest := cczEvaluationJobs.tail ++ (List.replicate nodes cczDistillationNodeJobs).flatten
  refine ⟨rest,rfl,?_⟩
  have hEvaluation : PreparationTreeKind.ccz ∉ cczEvaluationJobs.tail := by decide
  have hNode : PreparationTreeKind.ccz ∉ cczDistillationNodeJobs := by decide
  have hAux : PreparationTreeKind.ccz ∉ (List.replicate nodes cczDistillationNodeJobs).flatten := by
    intro h
    obtain ⟨block,hBlock,hMember⟩ := List.mem_flatten.mp h
    exact hNode ((List.mem_replicate.mp hBlock).2 ▸ hMember)
  simpa only [rest,List.mem_append,not_or] using And.intro hEvaluation hAux

private theorem cvqcPrivate1_cczFlatGateJobs_block (depth : ℕ) (tags : Str) (i : ℕ)
    (hKind : (tags.flatMap (gatePreparationJobs (cczDistillationNodes depth)))[i]? = some .ccz) :
    ∃ before after, tags.flatMap (gatePreparationJobs (cczDistillationNodes depth)) =
      cczGlobalJobs depth before after ∧ before.length = i := by
  let block := gatePreparationJobs (cczDistillationNodes depth)
  induction tags generalizing i with
  | nil => simp at hKind
  | cons tag tags ih =>
    change (block tag ++ tags.flatMap block)[i]? = some .ccz at hKind
    by_cases hInside : i < (block tag).length
    · rw [List.getElem?_append_left hInside] at hKind
      cases tag with
      | false =>
        have hB : block false = [.hadamard] := rfl
        rw [hB] at hKind hInside
        have hi : i = 0 := by simpa using hInside
        simp [hi] at hKind
      | true =>
        obtain ⟨rest,hB,hRest⟩ := cvqcPrivate1_cczGateJobs_first (cczDistillationNodes depth)
        change block true = .ccz :: rest at hB
        rw [hB] at hKind
        have hi : i = 0 := by
          cases i with
          | zero => rfl
          | succ i =>
            rw [List.getElem?_cons_succ] at hKind
            exact (hRest (List.mem_of_getElem? hKind)).elim
        exact ⟨[],tags.flatMap block,rfl,hi.symm⟩
    · have hBefore : (block tag).length ≤ i := Nat.le_of_not_gt hInside
      rw [List.getElem?_append_right hBefore] at hKind
      obtain ⟨before,after,he,hLen⟩ := ih (i-(block tag).length) hKind
      refine ⟨block tag ++ before,after,?_,?_⟩
      · change block tag ++ tags.flatMap block = _
        rw [show tags.flatMap block = _ from he]
        simp [cczGlobalJobs,List.append_assoc]
      · rw [List.length_append,hLen]
        omega

/-- A scheduled root really has the complete CCZ preparation interval at
its absolute job address, even with other target gates on either side. -/
theorem preparationCCZRoot_hasBlock (wires depth : ℕ) (tags : Str) (index : ℕ)
    (hi : index ∈ cczRootJobIndices (preparationJobs wires (cczDistillationNodes depth) tags)) :
    ∃ before after, preparationJobs wires (cczDistillationNodes depth) tags =
      cczGlobalJobs depth before after ∧ before.length = index := by
  let jobs := preparationJobs wires (cczDistillationNodes depth) tags
  obtain ⟨hRange,hKind⟩ := List.mem_filter.mp hi
  have hIn : index < jobs.length := List.mem_range.mp hRange
  have hAt : jobs[index]? = some .ccz := by
    rw [List.getElem?_eq_getElem hIn]
    have h := of_decide_eq_true hKind
    rw [List.getD_eq_getElem _ _ hIn] at h
    exact congrArg some h
  let data := List.replicate wires PreparationTreeKind.zero
  have hJobs : jobs = data ++ tags.flatMap (gatePreparationJobs (cczDistillationNodes depth)) := rfl
  rw [hJobs] at hAt
  have hData : data.length ≤ index := by
    by_contra h
    have hL : index < data.length := Nat.lt_of_not_ge h
    rw [List.getElem?_append_left hL,List.getElem?_eq_getElem hL] at hAt
    simp [data] at hAt
  rw [List.getElem?_append_right hData] at hAt
  obtain ⟨before,after,he,hLen⟩ := cvqcPrivate1_cczFlatGateJobs_block depth tags (index-data.length) hAt
  refine ⟨data++before,after,?_,?_⟩
  · change jobs = _
    rw [hJobs,he]
    simp [cczGlobalJobs,List.append_assoc]
  · rw [List.length_append,hLen]
    omega

/-- Translate a chronological CCZ round into the absolute original
preparation job, the node ordinal within that tree, and its local round. -/
theorem cczRootRoundAddress_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (jobs : List PreparationTreeKind) depth k,
      let a := cczDistillationRoundAddress depth k
      ∀ h : a.1 < (cczRootJobIndices jobs).length,
        f (tup [preparationJobsCode jobs,unary (14^depth),unary k]) =
          tup [unary ((cczRootJobIndices jobs)[a.1]'h),unary a.2.1,unary a.2.2] := by
  obtain ⟨root,hRoot,hr⟩ := cczRootJobIndices_polytime
  obtain ⟨address,hAddress,ha⟩ := cczDistillationRoundAddress_polytime
  obtain ⟨lookup,hLookup,hl⟩ := unaryTupleLookup_polytime
  choose field hField hF using (fun j : Fin 3 => tupField_polytime j)
  let ordinal (w : Str) := address (tup [field 1 w,field 2 w])
  have hOrdinal : PolyTimeComputable ordinal := hAddress.comp ((hField 1).tup2 (hField 2))
  let part (j : Fin 3) := field j ∘ ordinal
  have hPart (j : Fin 3) : PolyTimeComputable (part j) := (hField j).comp hOrdinal
  let job (w : Str) := lookup (tup [part 0 w,root (field 0 w)])
  have hJob : PolyTimeComputable job := hLookup.comp ((hPart 0).tup2 (hRoot.comp (hField 0)))
  refine ⟨fun w => tup [job w,part 1 w,part 2 w],tuple_polytime [job,part 1,part 2] ?_,?_⟩
  · intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hJob
    · exact hPart 1
    · exact hPart 2
  intro jobs depth k a h
  let fields : Fin 3 → Str := ![preparationJobsCode jobs,unary (14^depth),unary k]
  let w := tup (List.ofFn fields)
  have hA (j : Fin 3) : field j w = fields j := hF j fields
  have hOrdinal' : ordinal w = tup [unary a.1,unary a.2.1,unary a.2.2] := by
    change address (tup [field 1 w,field 2 w]) = _
    rw [hA,hA]
    exact ha depth k
  have hPart' (j : Fin 3) : part j w = (![unary a.1,unary a.2.1,unary a.2.2] : Fin 3 → Str) j :=
    (congrArg (field j) hOrdinal').trans (hF j ![unary a.1,unary a.2.1,unary a.2.2])
  have hJob' : job w = unary ((cczRootJobIndices jobs)[a.1]'h) := by
    change lookup (tup [part 0 w,root (field 0 w)]) = _
    rw [show part 0 w = unary a.1 from hPart' 0,show field 0 w = preparationJobsCode jobs from hA 0,hr,
      hl _ _ (by simpa only [List.length_map] using h),List.getElem_map]
  change tup [job w,part 1 w,part 2 w] = _
  rw [hJob',hPart',hPart']
  rfl

end QSampVerif.TriorthogonalCCZ

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeGlobalClock


set_option autoImplicit false
set_option maxRecDepth 4800
set_option maxHeartbeats 2000000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic

/-- The common request at an absolute round within the native CCZ
stage. The base address is read from the original preparation jobs. -/
def cczGlobalClockRequest (depth width round : ℕ) (jobs : List PreparationTreeKind) (state : NativeCCZVerifierState)
    (roster : List Str) : Str :=
  tup [unary (4^depth),unary (14^depth),unary width,preparationJobsCode jobs,unary round,state.code,tup roster]

/-- Translate the actual chronology into the nine fields shared by
the native send and reply dispatchers, including the absolute control
bank offset for this original target gate. -/
theorem cczRoundStateRequestFromClock_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (depth width round : ℕ) (jobs : List PreparationTreeKind) (state : NativeCCZVerifierState) (roster : List Str),
      let a := cczDistillationRoundAddress depth round
      ∀ h : a.1 < (cczRootJobIndices jobs).length,
        f (cczGlobalClockRequest depth width round jobs state roster) =
          tup [unary a.2.2,unary (4^depth),unary (cczDistillationNodes depth),unary a.2.1,
            unary ((cczRootJobIndices jobs)[a.1]'h),unary width,
            unary (a.1*cczDistillationNodes depth),state.code,tup roster] := by
  obtain ⟨clock,hClock,hC⟩ := cczDistillationRoundAddress_polytime
  obtain ⟨address,hAddress,hA⟩ := cczRootRoundAddress_polytime
  obtain ⟨count,hCount,hN⟩ := cczDistillationNodeCount_polytime
  obtain ⟨mul,hMul,hm⟩ := UnaryTupleArithmetic.mul (argument (0 : Fin 2)) (argument 1)
  choose field hField hF using (fun j : Fin 7 => tupField_polytime j)
  choose part hPart hP using (fun j : Fin 3 => tupField_polytime j)
  let chrono (w : Str) := clock (tup [field 1 w,field 4 w])
  have hChrono : PolyTimeComputable chrono := hClock.comp ((hField 1).tup2 (hField 4))
  let addr (w : Str) := address (tup [field 3 w,field 1 w,field 4 w])
  have hAddr : PolyTimeComputable addr := hAddress.comp <| by
    apply tuple_polytime [field 3,field 1,field 4]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl <;> exact hField _
  let job := part 0 ∘ addr
  let node := part 1 ∘ addr
  let localRound := part 2 ∘ addr
  let total := count ∘ field 1
  let first (w : Str) := mul (tup [part 0 (chrono w),total w])
  have hTotal : PolyTimeComputable total := hCount.comp (hField 1)
  have hFirst : PolyTimeComputable first := hMul.comp (((hPart 0).comp hChrono).tup2 hTotal)
  let words := [localRound,field 0,total,node,job,field 2,first,field 5,field 6]
  refine ⟨fun w => tup (words.map fun f => f w),tuple_polytime words ?_,?_⟩
  · intro f hf
    simp only [words,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact hField _ | exact hTotal | exact hFirst | exact (hPart _).comp hAddr
  intro depth width round jobs state roster a hRoot
  let b : Fin 7 → Str := ![unary (4^depth),unary (14^depth),unary width,preparationJobsCode jobs,unary round,state.code,tup roster]
  let w := tup (List.ofFn b)
  let q := (cczRootJobIndices jobs)[a.1]'hRoot
  have hB (j : Fin 7) : field j w = b j := hF j b
  have hChronoAt : chrono w = tup [unary a.1,unary a.2.1,unary a.2.2] := by
    change clock (tup [field 1 w,field 4 w]) = _
    rw [hB,hB]
    exact hC depth round
  have hAddrAt : addr w = tup [unary q,unary a.2.1,unary a.2.2] := by
    change address (tup [field 3 w,field 1 w,field 4 w]) = _
    rw [hB,hB,hB]
    exact hA jobs depth round hRoot
  have hPartAt (j : Fin 3) : part j (addr w) = (![unary q,unary a.2.1,unary a.2.2] : Fin 3 → Str) j :=
    (congrArg (part j) hAddrAt).trans (hP j ![unary q,unary a.2.1,unary a.2.2])
  have hTotalAt : total w = unary (cczDistillationNodes depth) := (congrArg count (hB 1)).trans (hN depth)
  have hRootAt : part 0 (chrono w) = unary a.1 :=
    (congrArg (part 0) hChronoAt).trans (hP 0 ![unary a.1,unary a.2.1,unary a.2.2])
  have hFirstAt : first w = unary (a.1*cczDistillationNodes depth) := by
    change mul (tup [part 0 (chrono w),total w]) = _
    rw [hRootAt,hTotalAt]
    exact hm ![a.1,cczDistillationNodes depth]
  change tup [part 2 (addr w),field 0 w,total w,part 1 (addr w),part 0 (addr w),field 2 w,first w,field 5 w,field 6 w] = _
  rw [hPartAt,hB,hTotalAt,hPartAt,hPartAt,hB,hFirstAt,hB,hB]
  rfl

/-- Compile a send word directly from the absolute CCZ-stage clock and
the same accepted job roster read by the verifier. -/
theorem cczGlobalClockCommand_polytime (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {v depth ambient : ℕ} {before after : List PreparationTreeKind}
    (P : CCZGlobalPreparationLayout v depth ambient before after) (node : CCZTreeNode depth)
    (s : NativeCCZVerifierState) (round gates reports : ℕ),
      let jobs := cczGlobalJobs depth before after
      let a := cczDistillationRoundAddress depth round
      ∀ (hRoot : a.1 < (cczRootJobIndices jobs).length) (k : Fin cczDistillationNodeRounds),
      (cczRootJobIndices jobs)[a.1]'hRoot = before.length →
      a.2.1 = (cczTreeNodeOrdinal node).val → a.2.2 = k.val →
      42*(a.1+1)*cczDistillationNodes depth ≤ s.controls.length →
      (∀ entry ∈ s.controls, entry.length ≤ 2) →
      195*(3*7^v) ≤ gates → 36*(3*7^v) ≤ reports →
      let member := cczStateMembers (a.1*cczDistillationNodes depth) s
      f (tup [unary ambient,unary gates,unary reports,cczGlobalClockRequest depth (3*7^v) round jobs s P.roster]) =
        NativeProgramEncoding.evalProgram ambient gates reports (P.roundEval split tracks node member k)
          (P.roundEval_wires split tracks node member k).le := by
  obtain ⟨request,hRequest,hR⟩ := cczRoundStateRequestFromClock_polytime
  obtain ⟨command,hCommand,hC⟩ := cczRoundCommandFromState_polytime split tracks
  choose field hField hF using (fun j : Fin 4 => tupField_polytime j)
  let setup := request ∘ field 3
  let fields := [field 0,field 1,field 2,setup]
  refine ⟨fun w => command (tup (fields.map fun f => f w)),hCommand.comp (tuple_polytime fields ?_),?_⟩
  · intro f hf
    simp only [fields,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals first | exact hField _ | exact hRequest.comp (hField 3)
  intro v depth ambient before after P node s round gates reports jobs a hRoot k hJob hNode hRound hFit hWidth hg hr member
  let q := cczGlobalClockRequest depth (3*7^v) round jobs s P.roster
  let b : Fin 4 → Str := ![unary ambient,unary gates,unary reports,q]
  let w := tup (List.ofFn b)
  have hB (j : Fin 4) : field j w = b j := hF j b
  have hQ : setup w = tup [unary k.val,unary (4^depth),unary (cczDistillationNodes depth),
      unary (cczTreeNodeOrdinal node).val,unary before.length,unary (3*7^v),
      unary (a.1*cczDistillationNodes depth),s.code,tup P.roster] := by
    change request (field 3 w) = _
    rw [show field 3 w = q from hB 3,show request q = _ from hR depth _ round jobs s P.roster hRoot,hJob,hNode,hRound]
  change command (tup [field 0 w,field 1 w,field 2 w,setup w]) = _
  rw [hB,hB,hB,hQ]
  exact hC P node k _ s gates reports (by simpa only [Nat.mul_assoc,Nat.add_mul,Nat.one_mul] using hFit) hWidth hg hr

end QSampVerif.TriorthogonalCCZ

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolCCZClockRuntime


set_option autoImplicit false
set_option maxHeartbeats 1550000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms.Complexity HonestSourceEval TrapCode UnaryTupleArithmetic

/-- Immutable data read from the original accepted preparation context.
The physical packet width and both arity powers share its original depth. -/
def cczClockReplayContext (depth v : ℕ) (jobs : List PreparationTreeKind) (roster : List Str) (perm orders : Str) : Str :=
  tup [unary (4^depth),unary (14^depth),unary (3*7^v),preparationJobsCode jobs,tup roster,unary (7^v),perm,orders]

theorem nativeCCZClockSetup_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ depth v (jobs : List PreparationTreeKind) (roster : List Str) perm orders (r : ℕ) (s : NativeCCZVerifierState),
      f (tup [cczClockReplayContext depth v jobs roster perm orders,unary r,s.code]) =
        cczGlobalClockRequest depth (3*7^v) r jobs s roster := by
  choose pair hPair hp using (fun j : Fin 3 => tupField_polytime j)
  choose field hField hF using (fun j : Fin 8 => tupField_polytime j)
  let context (j : Fin 8) := field j ∘ pair 0
  have hContext (j : Fin 8) : PolyTimeComputable (context j) := (hField j).comp (hPair 0)
  let parts := [context 0,context 1,context 2,context 3,pair 1,pair 2,context 4]
  refine ⟨fun w => tup (parts.map fun f => f w),tuple_polytime parts ?_,?_⟩
  · intro f hf
    simp only [parts,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact hContext _ | exact hPair _
  intro depth v jobs roster perm orders r s
  let args : Fin 8 → Str := ![unary (4^depth),unary (14^depth),unary (3*7^v),preparationJobsCode jobs,tup roster,unary (7^v),perm,orders]
  let ctx := cczClockReplayContext depth v jobs roster perm orders
  let w := tup [ctx,unary r,s.code]
  have hAt (j : Fin 8) : context j w = args j := (congrArg (field j) (hp 0 ![ctx,unary r,s.code])).trans (hF j args)
  change tup [context 0 w,context 1 w,context 2 w,context 3 w,pair 1 w,pair 2 w,context 4 w] = _
  rw [hAt,hAt,hAt,hAt,show pair 1 w = unary r from hp 1 ![ctx,unary r,s.code],
    show pair 2 w = s.code from hp 2 ![ctx,unary r,s.code],hAt]
  rfl

theorem nativeCCZClockHorizon_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ depth v (jobs : List PreparationTreeKind) (roster : List Str) perm orders,
      f (cczClockReplayContext depth v jobs roster perm orders) =
        unary ((cczRootJobIndices jobs).length*cczDistillationNodes depth*cczDistillationNodeRounds) := by
  obtain ⟨roots,hRoots,hr⟩ := cczPreparationJobCount_polytime
  obtain ⟨nodes,hNodes,hn⟩ := cczDistillationNodeCount_polytime
  obtain ⟨count,hCount,hc⟩ := mul (mul (argument (0 : Fin 2)) (argument 1)) (constant cczDistillationNodeRounds)
  choose field hField hF using (fun j : Fin 8 => tupField_polytime j)
  let nroots := roots ∘ field 3
  let nnodes := nodes ∘ field 1
  have hRootCount : PolyTimeComputable nroots := hRoots.comp (hField 3)
  have hNodeCount : PolyTimeComputable nnodes := hNodes.comp (hField 1)
  refine ⟨fun w => count (tup [nroots w,nnodes w]),hCount.comp (hRootCount.tup2 hNodeCount),?_⟩
  intro depth v jobs roster perm orders
  let a : Fin 8 → Str := ![unary (4^depth),unary (14^depth),unary (3*7^v),preparationJobsCode jobs,tup roster,unary (7^v),perm,orders]
  let w := tup (List.ofFn a)
  have hR : nroots w = unary (cczRootJobIndices jobs).length := by
    change roots (field 3 w) = _
    rw [show field 3 w = preparationJobsCode jobs from hF 3 a,hr,cczRootJobIndices_length]
  have hN : nnodes w = unary (cczDistillationNodes depth) := by
    change nodes (field 1 w) = _
    rw [show field 1 w = unary (14^depth) from hF 1 a,hn]
  change count (tup [nroots w,nnodes w]) = _
  rw [hR,hN]
  exact hc ![(cczRootJobIndices jobs).length,cczDistillationNodes depth]

/-- Ignore any attempted suffix state transition outside the original
public CCZ horizon. All in-range records retain the same raw reply. -/
theorem nativeCCZGuardedRecordReply_polytime {reply : Str → Str} (hReply : PolyTimeComputable reply) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ depth v (jobs : List PreparationTreeKind) (roster : List Str) perm orders r raw (state : Str),
      let ctx := cczClockReplayContext depth v jobs roster perm orders
      let w := tup [verifierReplayRecord ctx r raw,state]
      f w = if r < (cczRootJobIndices jobs).length*cczDistillationNodes depth*cczDistillationNodeRounds then reply w else [false] := by
  obtain ⟨horizon,hHorizon,hh⟩ := nativeCCZClockHorizon_polytime
  obtain ⟨lookup,hLookup,hl⟩ := unaryTupleLookup_polytime
  obtain ⟨select,hSelect,hs⟩ := ifLt (argument (0 : Fin 2)) (argument 1) (constant 1) (constant 0)
  obtain ⟨outer,hOuter,ho⟩ := tupField_polytime (0 : Fin 2)
  choose field hField hF using (fun j : Fin 3 => tupField_polytime j)
  let chrono := field 1 ∘ outer
  let cap := horizon ∘ field 0 ∘ outer
  have hChrono : PolyTimeComputable chrono := (hField 1).comp hOuter
  have hCap : PolyTimeComputable cap := hHorizon.comp ((hField 0).comp hOuter)
  let index (w : Str) := select (tup [chrono w,cap w])
  have hIndex : PolyTimeComputable index := hSelect.comp (hChrono.tup2 hCap)
  let no := StringTransducers.rewriteBits [false] [] (fun _ => [])
  have hNo : PolyTimeComputable no := StringTransducers.rewriteBits_polytime ..
  refine ⟨fun w => lookup (tup [index w,tup [no w,reply w]]),hLookup.comp (hIndex.tup2 (hNo.tup2 hReply)),?_⟩
  intro depth v jobs roster perm orders r raw state ctx w
  let capValue := (cczRootJobIndices jobs).length*cczDistillationNodes depth*cczDistillationNodeRounds
  let record := verifierReplayRecord ctx r raw
  have h0 : outer w = record := ho ![record,state]
  have hT (j : Fin 3) : field j (outer w) = (![ctx,unary r,raw] : Fin 3 → Str) j :=
    (congrArg (field j) h0).trans (hF j ![ctx,unary r,raw])
  have hI : index w = unary (if r < capValue then 1 else 0) := by
    change select (tup [field 1 (outer w),horizon (field 0 (outer w))]) = _
    rw [show field 1 (outer w) = unary r from hT 1,show field 0 (outer w) = ctx from hT 0,
      show horizon ctx = unary capValue from hh depth v jobs roster perm orders]
    exact hs ![r,capValue]
  have hN : no w = [false] := by simp [no,StringTransducers.rewriteBits]
  change lookup (tup [index w,tup [no w,reply w]]) = _
  rw [hI,hN]
  change lookup (tup [unary (if r < capValue then 1 else 0),tup [[false],reply w]]) =
    if r < capValue then reply w else [false]
  split <;> exact hl _ _ (by simp)

/-- Repack a literal completed verifier round for the native global reply
machine without changing either the clipped raw reply or private state. -/
theorem nativeCCZClockReplyOnRecord_polytime {reply : Str → Str} (hReply : PolyTimeComputable reply) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {v : ℕ} (depth : ℕ) (jobs : List PreparationTreeKind) (roster : List Str) (π : Equiv.Perm (Positions v))
      (orders : List Bool) (r : ℕ) (raw : Str) (s : NativeCCZVerifierState),
      let order := tup (orders.map fun b => [b])
      let ctx := cczClockReplayContext depth v jobs roster (wireList (List.ofFn (flatTrapPermutation π))) order
      f (tup [verifierReplayRecord ctx r raw,s.code]) =
        reply (tup [cczGlobalClockRequest depth (3*7^v) r jobs s roster,cczStaticReplyContext π raw,order]) := by
  obtain ⟨setup,hSetup,hA⟩ := nativeCCZClockSetup_polytime
  choose pair hPair hp using (fun j : Fin 2 => tupField_polytime j)
  choose field hField hF using (fun j : Fin 3 => tupField_polytime j)
  choose pos hPos hP using (fun j : Fin 8 => tupField_polytime j)
  let record (j : Fin 3) := field j ∘ pair 0
  have hRecord (j : Fin 3) : PolyTimeComputable (record j) := (hField j).comp (hPair 0)
  let context (j : Fin 8) := pos j ∘ record 0
  have hContext (j : Fin 8) : PolyTimeComputable (context j) := (hPos j).comp (hRecord 0)
  let clock (w : Str) := setup (tup [record 0 w,record 1 w,pair 1 w])
  have hClock : PolyTimeComputable clock := by
    apply hSetup.comp
    apply tuple_polytime [record 0,record 1,pair 1]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hRecord 0
    · exact hRecord 1
    · exact hPair 1
  let staticCtx (w : Str) := tup [context 2 w,context 5 w,context 6 w,record 2 w]
  have hStatic : PolyTimeComputable staticCtx := by
    apply tuple_polytime [context 2,context 5,context 6,record 2]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> first | exact hContext _ | exact hRecord _
  refine ⟨fun w => reply (tup [clock w,staticCtx w,context 7 w]),hReply.comp (tuple_polytime [clock,staticCtx,context 7] ?_),?_⟩
  · intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hClock
    · exact hStatic
    · exact hContext 7
  intro v depth jobs roster π orders r raw s order ctx
  let perm := wireList (List.ofFn (flatTrapPermutation π))
  let row := verifierReplayRecord ctx r raw
  let w := tup [row,s.code]
  let a : Fin 3 → Str := ![ctx,unary r,raw]
  let b : Fin 8 → Str := ![unary (4^depth),unary (14^depth),unary (3*7^v),preparationJobsCode jobs,tup roster,unary (7^v),perm,order]
  have hR (j : Fin 3) : record j w = a j := (congrArg (field j) (hp 0 ![row,s.code])).trans (hF j a)
  have hC (j : Fin 8) : context j w = b j := (congrArg (pos j) (hR 0)).trans (hP j b)
  have hClock' : clock w = cczGlobalClockRequest depth (3*7^v) r jobs s roster := by
    change setup (tup [record 0 w,record 1 w,pair 1 w]) = _
    rw [hR,hR,show pair 1 w = s.code from hp 1 ![row,s.code]]
    exact hA depth v jobs roster perm order r s
  have hStatic' : staticCtx w = cczStaticReplyContext π raw := by
    change tup [context 2 w,context 5 w,context 6 w,record 2 w] = _
    rw [hC,hC,hC,hR]
    rfl
  change reply (tup [clock w,staticCtx w,context 7 w]) = _
  rw [hClock',hStatic',show context 7 w = order from hC 7]

end QSampVerif.TriorthogonalCCZ

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolCCZGlobalReply


set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms.Complexity HonestSourceEval TrapCode UnaryTupleArithmetic

/-- Feed the same state request used by the literal command to the private
reply machine, adding only the original clipped report and order table. -/
theorem nativeCCZReplyFromStateRequest_polytime (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ {v depth ambient : ℕ} {before after : List PreparationTreeKind}
        (P : CCZGlobalPreparationLayout v depth ambient before after) (node : CCZTreeNode depth) (first : ℕ)
        (k : Fin cczDistillationNodeRounds) (π : Equiv.Perm (Positions v)) (orders : List Bool)
        (hDigits : ∀ d ∈ P.keys,d.length ≤ 2) (raw : Str) (s : NativeCCZKeyState v),
        s.pads.length = ambient → 42*(first+cczDistillationNodes depth) ≤ s.controls.length →
        (∀ c ∈ s.controls,c.length ≤ 2) → orders.length = P.roster.length →
        f (tup [tup [unary k.val,unary (4^depth),unary (cczDistillationNodes depth),unary (cczTreeNodeOrdinal node).val,
          unary before.length,unary (3*7^v),unary first,s.verifierState.code,tup P.roster],
          cczStaticReplyContext π raw,tup (orders.map fun b => [b])]) =
          encOpt ((P.roundAdvance split tracks node first π orders hDigits k raw s).map
            (NativeCCZVerifierState.code ∘ NativeCCZKeyState.verifierState)) := by
  obtain ⟨placed,hPlaced,hp⟩ := cczRoundPlacedContextFromState_polytime split tracks
  obtain ⟨advance,hAdvance,ha⟩ := nativeCCZTypedNodeReplay_polytime split tracks
  obtain ⟨baseAt,hBase,hb⟩ := cczNodeRosterBase_polytime
  choose top hTop ht using (fun j : Fin 3 => tupField_polytime j)
  choose field hField hF using (fun j : Fin 9 => tupField_polytime j)
  let fieldAt (j : Fin 9) := field j ∘ top 0
  have hFieldAt (j : Fin 9) : PolyTimeComputable (fieldAt j) := (hField j).comp (hTop 0)
  let chart := placed ∘ top 0
  have hChart : PolyTimeComputable chart := hPlaced.comp (hTop 0)
  let absolute (w : Str) := fieldAt 6 w ++ fieldAt 3 w
  have hAbsolute : PolyTimeComputable absolute := (hFieldAt 6).append (hFieldAt 3)
  let shift := StringTransducers.rewriteBits (unary cczEvaluationJobs.length) [] (fun b => [b])
  have hShift : PolyTimeComputable shift := StringTransducers.rewriteBits_polytime ..
  let base (w : Str) := baseAt (tup [shift (fieldAt 4 w),fieldAt 3 w])
  have hBase' : PolyTimeComputable base := hBase.comp ((hShift.comp (hFieldAt 4)).tup2 (hFieldAt 3))
  let entries := [fieldAt 5,fieldAt 8,chart,top 1,fieldAt 7,absolute,base,top 2]
  let context (w : Str) := tup (entries.map fun f => f w)
  have hContext : PolyTimeComputable context := by
    apply tuple_polytime entries
    intro f hf
    simp only [entries,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hFieldAt 5
    · exact hFieldAt 8
    · exact hChart
    · exact hTop 1
    · exact hFieldAt 7
    · exact hAbsolute
    · exact hBase'
    · exact hTop 2
  refine ⟨fun w => advance (tup [fieldAt 0 w,context w]),hAdvance.comp ((hFieldAt 0).tup2 hContext),?_⟩
  intro v depth ambient before after P node first k π orders hDigits raw s hLen hCapacity hControls hOrders
  let a : Fin 9 → Str := ![unary k.val,unary (4^depth),unary (cczDistillationNodes depth),unary (cczTreeNodeOrdinal node).val,
    unary before.length,unary (3*7^v),unary first,s.verifierState.code,tup P.roster]
  let request := tup (List.ofFn a)
  let static := cczStaticReplyContext π raw
  let order := tup (orders.map fun b => [b])
  let w := tup [request,static,order]
  have hA (j : Fin 9) : fieldAt j w = a j := (congrArg (field j) (ht 0 ![request,static,order])).trans (hF j a)
  have hp' : chart w = P.roundPacketContext split tracks node (cczStateMembers first s.verifierState) k :=
    (congrArg placed (ht 0 ![request,static,order])).trans (hp P node k first s.verifierState hCapacity hControls)
  have hAbsolute' : absolute w = unary (first+(cczTreeNodeOrdinal node).val) := by
    change fieldAt 6 w ++ fieldAt 3 w = _
    rw [show fieldAt 6 w = unary first from hA 6,
      show fieldAt 3 w = unary (cczTreeNodeOrdinal node).val from hA 3]
    exact (List.replicate_add _ _ true).symm
  have hBaseAt : base w = unary (CCZGlobalPreparationLayout.firstNodeJob before node) := by
    change baseAt (tup [shift (fieldAt 4 w),fieldAt 3 w]) = _
    rw [show fieldAt 4 w = unary before.length from hA 4,
      show fieldAt 3 w = unary (cczTreeNodeOrdinal node).val from hA 3]
    have hShift' : shift (unary before.length) = unary (before.length+cczEvaluationJobs.length) := by
      simp only [shift,StringTransducers.rewriteBits,List.flatMap_singleton',List.append_nil]
      rw [Nat.add_comm before.length cczEvaluationJobs.length]
      exact (List.replicate_add _ _ true).symm
    rw [hShift']
    exact hb (before.length+cczEvaluationJobs.length) (cczTreeNodeOrdinal node).val
  have hContext' : context w = cczNodeReplyContext π raw P.roster
      (P.roundPacketContext split tracks node (cczStateMembers first s.verifierState) k) s.verifierState
      (first+(cczTreeNodeOrdinal node).val) (CCZGlobalPreparationLayout.firstNodeJob before node) orders := by
    change tup [fieldAt 5 w,fieldAt 8 w,chart w,top 1 w,fieldAt 7 w,absolute w,base w,top 2 w] = _
    rw [hA,hA,hp',show top 1 w = static from ht 1 ![request,static,order],hA,hAbsolute',hBaseAt,
      show top 2 w = order from ht 2 ![request,static,order]]
    rfl
  change advance (tup [fieldAt 0 w,context w]) = _
  rw [show fieldAt 0 w = unary k.val from hA 0,hContext']
  exact ha P node first π orders hDigits k raw s hLen hCapacity hControls hOrders

/-- Select the original absolute node and local round directly from the
global CCZ clock. This is the reply counterpart of `cczGlobalClockCommand_polytime`. -/
theorem nativeCCZGlobalClockReply_polytime (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {v depth ambient : ℕ} {before after : List PreparationTreeKind}
      (P : CCZGlobalPreparationLayout v depth ambient before after) (node : CCZTreeNode depth)
      (π : Equiv.Perm (Positions v)) (orders : List Bool) (hDigits : ∀ d ∈ P.keys,d.length ≤ 2)
      (round : ℕ) (raw : Str) (s : NativeCCZKeyState v),
      let jobs := cczGlobalJobs depth before after
      let a := cczDistillationRoundAddress depth round
      ∀ (hRoot : a.1 < (cczRootJobIndices jobs).length) (k : Fin cczDistillationNodeRounds),
        (cczRootJobIndices jobs)[a.1]'hRoot = before.length → a.2.1 = (cczTreeNodeOrdinal node).val → a.2.2 = k.val →
        s.pads.length = ambient → 42*(a.1+1)*cczDistillationNodes depth ≤ s.controls.length →
        (∀ c ∈ s.controls,c.length ≤ 2) → orders.length = P.roster.length →
        f (tup [cczGlobalClockRequest depth (3*7^v) round jobs s.verifierState P.roster,
          cczStaticReplyContext π raw,tup (orders.map fun b => [b])]) =
          encOpt ((P.roundAdvance split tracks node (a.1*cczDistillationNodes depth) π orders hDigits k raw s).map
            (NativeCCZVerifierState.code ∘ NativeCCZKeyState.verifierState)) := by
  obtain ⟨request,hRequest,hr⟩ := cczRoundStateRequestFromClock_polytime
  obtain ⟨reply,hReply,h⟩ := nativeCCZReplyFromStateRequest_polytime split tracks
  choose field hField hF using (fun j : Fin 3 => tupField_polytime j)
  let ready := request ∘ field 0
  have hReady : PolyTimeComputable ready := hRequest.comp (hField 0)
  refine ⟨fun w => reply (tup [ready w,field 1 w,field 2 w]),hReply.comp (tuple_polytime [ready,field 1,field 2] ?_),?_⟩
  · intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hReady
    · exact hField 1
    · exact hField 2
  intro v depth ambient before after P node π orders hDigits round raw s jobs a hRoot k hJob hNode hRound hLen hCapacity hControls hOrders
  let arg := cczGlobalClockRequest depth (3*7^v) round jobs s.verifierState P.roster
  let ctx := cczStaticReplyContext π raw
  let order := tup (orders.map fun b => [b])
  let w := tup [arg,ctx,order]
  have h0 : field 0 w = arg := hF 0 ![arg,ctx,order]
  have h1 : field 1 w = ctx := hF 1 ![arg,ctx,order]
  have h2 : field 2 w = order := hF 2 ![arg,ctx,order]
  have hReady' : ready w = tup [unary k.val,unary (4^depth),unary (cczDistillationNodes depth),unary (cczTreeNodeOrdinal node).val,
      unary before.length,unary (3*7^v),unary (a.1*cczDistillationNodes depth),s.verifierState.code,tup P.roster] := by
    change request (field 0 w) = _
    rw [h0,hr depth (3*7^v) round jobs s.verifierState P.roster hRoot,hJob,hNode,hRound]
  have hCap : 42*(a.1*cczDistillationNodes depth+cczDistillationNodes depth) ≤ s.controls.length := by
    simpa only [Nat.add_mul,one_mul,Nat.mul_add,Nat.mul_assoc] using hCapacity
  change reply (tup [ready w,field 1 w,field 2 w]) = _
  rw [hReady',h1,h2]
  exact h P node (a.1*cczDistillationNodes depth) k π orders hDigits raw s hLen hCap hControls hOrders

end QSampVerif.TriorthogonalCCZ

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolCCZRun


set_option autoImplicit false
set_option maxHeartbeats 1900000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms.Complexity TrapCode HonestSourceEval UnaryTupleArithmetic

theorem CCZGlobalPreparationLayout.roundAdvance_valid {v depth ambient nodes : ℕ} {before after : List PreparationTreeKind}
    (P : CCZGlobalPreparationLayout v depth ambient before after) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tracks : Fin 4 ≃ Bool × Fin 2) (node : CCZTreeNode depth) (first : ℕ) (π : Equiv.Perm (Positions v))
    (orders : List Bool) (hDigits : ∀ k ∈ P.keys,k.length ≤ 2) (k : Fin cczDistillationNodeRounds) (raw : Str)
    {s q : NativeCCZKeyState v} (h : s.Valid ambient nodes)
    (hq : q ∈ P.roundAdvance split tracks node first π orders hDigits k raw s) : q.Valid ambient nodes := by
  unfold CCZGlobalPreparationLayout.roundAdvance at hq
  split at hq
  · exact NativeCCZPlacedUse.applyPatch_valid _ h _ hq
  · exact nativeCCZUseAdvance_valid split tracks _ _ π h raw _ _ _ hq
  · exact NativeCCZPlacedUse.applyPatch_valid _ h _ hq
  · exact NativeCCZPlacedUse.applyPatch_valid _ h _ hq
  · exact NativeCCZPlacedUse.applyPatch_valid _ h _ hq

/-- All original preparation records needed by the CCZ suffix. At each
root ordinal, its typed node bank occupies the original gate block of
this common roster and uses its original terminal Pauli records. -/
structure NativeCCZRun (v depth ambient : ℕ) where
  jobs : List PreparationTreeKind
  roster : List Str
  π : Equiv.Perm (Positions v)
  orders : List Bool
  orderLength : orders.length = roster.length
  rootLayout : ∀ j : Fin (cczRootJobIndices jobs).length,
    ∃ (before after : List PreparationTreeKind) (P : CCZGlobalPreparationLayout v depth ambient before after),
      jobs = cczGlobalJobs depth before after ∧ before.length = (cczRootJobIndices jobs)[j] ∧ P.roster = roster ∧
        ∀ d ∈ P.keys,d.length ≤ 2

namespace NativeCCZRun

variable {v depth ambient : ℕ} (R : NativeCCZRun v depth ambient)

def nodes : ℕ := (cczRootJobIndices R.jobs).length*cczDistillationNodes depth

def horizon : ℕ := R.nodes*cczDistillationNodeRounds

def context : Str := cczClockReplayContext depth v R.jobs R.roster (wireList (List.ofFn (flatTrapPermutation R.π)))
  (tup (R.orders.map fun b => [b]))

structure Root (j : Fin (cczRootJobIndices R.jobs).length) where
  before : List PreparationTreeKind
  after : List PreparationTreeKind
  layout : CCZGlobalPreparationLayout v depth ambient before after
  jobsEq : R.jobs = cczGlobalJobs depth before after
  prefixLength : before.length = (cczRootJobIndices R.jobs)[j]
  rosterEq : layout.roster = R.roster
  keyDigits : ∀ d ∈ layout.keys,d.length ≤ 2

noncomputable def rootAt (j : Fin (cczRootJobIndices R.jobs).length) : R.Root j :=
  let layout := R.rootLayout j
  let before := layout.choose
  let tail := layout.choose_spec
  let after := tail.choose
  let data := tail.choose_spec
  let properties := data.choose_spec
  ⟨before,after,data.choose,properties.1,properties.2.1,properties.2.2.1,properties.2.2.2⟩

/-- Use the same original public ledger on a different private code
and order tape. The typed root charts remain the chosen original charts. -/
def withSecrets (π : Equiv.Perm (Positions v)) (orders : List Bool) (hLength : orders.length = R.roster.length) :
    NativeCCZRun v depth ambient :=
  { R with π := π, orders := orders, orderLength := hLength }

theorem withSecrets_rootLayout (π : Equiv.Perm (Positions v)) (orders : List Bool)
    (hLength : orders.length = R.roster.length) (j : Fin (cczRootJobIndices R.jobs).length) :
    ((R.withSecrets π orders hLength).rootAt j).layout = (R.rootAt j).layout := rfl

theorem address_bounds (round : ℕ) (h : round < R.horizon) :
    let a := cczDistillationRoundAddress depth round
    a.1 < (cczRootJobIndices R.jobs).length ∧ a.2.1 < cczDistillationNodes depth ∧ a.2.2 < cczDistillationNodeRounds := by
  let n := cczDistillationNodes depth
  have hn : 0 < n := by
    by_contra hh
    have hz : n = 0 := by omega
    simp [horizon,nodes,show cczDistillationNodes depth = 0 from hz] at h
  have hr : 0 < cczDistillationNodeRounds := by decide
  have hNode : round/cczDistillationNodeRounds < (cczRootJobIndices R.jobs).length*n := (Nat.div_lt_iff_lt_mul hr).2 h
  change (round/cczDistillationNodeRounds)/n < (cczRootJobIndices R.jobs).length ∧
    (round/cczDistillationNodeRounds)%n < n ∧ round%cczDistillationNodeRounds < cczDistillationNodeRounds
  exact ⟨(Nat.div_lt_iff_lt_mul hn).2 hNode,Nat.mod_lt _ hn,Nat.mod_lt _ hr⟩

noncomputable def nodeAt (round : ℕ) (h : round < R.horizon) : CCZTreeNode depth :=
  (cczTreeNodeOrder depth)[(cczDistillationRoundAddress depth round).2.1]'(by
    rw [cczTreeNodeOrder_length]
    exact (R.address_bounds round h).2.1)

theorem nodeAt_ordinal (round : ℕ) (h : round < R.horizon) :
    (cczTreeNodeOrdinal (R.nodeAt round h)).val = (cczDistillationRoundAddress depth round).2.1 := by
  unfold nodeAt cczTreeNodeOrdinal
  exact (cczTreeNodeOrder_nodup depth).idxOf_getElem _ _

def localRound (round : ℕ) (h : round < R.horizon) : Fin cczDistillationNodeRounds :=
  ⟨(cczDistillationRoundAddress depth round).2.2,(R.address_bounds round h).2.2⟩

theorem rootCapacity (round : ℕ) (h : round < R.horizon) (s : NativeCCZKeyState v) (hValid : s.Valid ambient R.nodes) :
    42*((cczDistillationRoundAddress depth round).1+1)*cczDistillationNodes depth ≤ s.controls.length := by
  have hRoot := (R.address_bounds round h).1
  rw [hValid.2.1,NativeCCZRun.nodes,Nat.mul_assoc]
  exact Nat.mul_le_mul_left 42 (Nat.mul_le_mul_right _ hRoot)

noncomputable def advance (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (r : ℕ) (raw : Str) (s : NativeCCZKeyState v) : Option (NativeCCZKeyState v) :=
  if h : r < R.horizon then
    let a := cczDistillationRoundAddress depth r
    let root := R.rootAt ⟨a.1,(R.address_bounds r h).1⟩
    root.layout.roundAdvance split tracks (R.nodeAt r h) (a.1*cczDistillationNodes depth)
      R.π R.orders root.keyDigits (R.localRound r h) raw s
  else none

theorem advance_valid (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (r : ℕ) (raw : Str) {s q : NativeCCZKeyState v} (h : s.Valid ambient R.nodes)
    (hq : q ∈ R.advance split tracks r raw s) : q.Valid ambient R.nodes := by
  unfold advance at hq
  split at hq
  · exact CCZGlobalPreparationLayout.roundAdvance_valid _ split tracks _ _ _ _ _ _ _ h hq
  · cases hq

theorem rootJob_matches {j : Fin (cczRootJobIndices R.jobs).length} (p : R.Root j)
    (hj : j.val < (cczRootJobIndices (cczGlobalJobs depth p.before p.after)).length) :
    (cczRootJobIndices (cczGlobalJobs depth p.before p.after))[j.val]'hj = p.before.length := by
  have h := p.prefixLength.symm
  have hAt : (cczRootJobIndices R.jobs)[j.val]? = some p.before.length := by
    rw [List.getElem?_eq_getElem j.isLt]
    exact congrArg some h
  have hJobs := congrArg (fun jobs : List PreparationTreeKind => (cczRootJobIndices jobs)[j.val]?) p.jobsEq
  have hActual := hJobs.symm.trans hAt
  rw [List.getElem?_eq_getElem hj,Option.some.injEq] at hActual
  exact hActual

end NativeCCZRun

/-- On every original CCZ suffix round the compiled feedback check updates
the exact typed key state represented by its current transcript bytes. -/
theorem nativeCCZRunReplyOnRecord_polytime (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ {v depth ambient : ℕ} (R : NativeCCZRun v depth ambient) (r : ℕ) (raw : Str) (s : NativeCCZKeyState v),
        r < R.horizon → s.Valid ambient R.nodes →
        f (tup [verifierReplayRecord R.context r raw,s.verifierState.code]) =
          encOpt ((R.advance split tracks r raw s).map (NativeCCZVerifierState.code ∘ NativeCCZKeyState.verifierState)) := by
  obtain ⟨reply,hReply,hr⟩ := nativeCCZGlobalClockReply_polytime split tracks
  obtain ⟨f,hf,hf'⟩ := nativeCCZClockReplyOnRecord_polytime hReply
  refine ⟨f,hf,?_⟩
  intro v depth ambient R r raw s hRound hValid
  let a := cczDistillationRoundAddress depth r
  let j : Fin (cczRootJobIndices R.jobs).length := ⟨a.1,(R.address_bounds r hRound).1⟩
  let p := R.rootAt j
  let P := p.layout
  let node := R.nodeAt r hRound
  let k := R.localRound r hRound
  have hj : a.1 < (cczRootJobIndices (cczGlobalJobs depth p.before p.after)).length := by
    rw [← p.jobsEq]
    exact j.isLt
  have hOrders : R.orders.length = P.roster.length := by rw [show P.roster = R.roster from p.rosterEq,R.orderLength]
  have hExact := hr P node R.π R.orders p.keyDigits r raw s hj k (R.rootJob_matches p hj)
    (R.nodeAt_ordinal r hRound).symm rfl hValid.1 (R.rootCapacity r hRound s hValid) hValid.2.2 hOrders
  have hCompile := hf' depth R.jobs R.roster R.π R.orders r raw s.verifierState
  change f (tup [verifierReplayRecord R.context r raw,s.verifierState.code]) = _ at hCompile
  rw [hCompile,p.jobsEq,← p.rosterEq,hExact]
  unfold NativeCCZRun.advance
  rw [dif_pos hRound]

end QSampVerif.TriorthogonalCCZ

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolCCZRunReplay


set_option autoImplicit false
set_option maxHeartbeats 1450000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms.Complexity HonestSourceEval TrapCode

/-- The whole original CCZ suffix replays the actual clipped replies in
chronological order, starting at the unchanged preparation handoff. -/
theorem nativeCCZRunReplay_polytime (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ {v depth ambient : ℕ} (R : NativeCCZRun v depth ambient) (start lengthCap : ℕ) (tr : List (Str × Str)),
        let capacity := nativeCCZReplayCapacity ambient R.nodes (3*7^v)
        let raw (r : ℕ) := ((((tr[start+r]?).map Prod.snd).getD []).take lengthCap)
        let completed := List.range (min (tr.length-start) R.horizon)
        let state := completed.foldl (fun s r => s.bind (R.advance split tracks r (raw r)))
          (some (NativeCCZKeyState.initial ambient R.nodes))
        f (tup (verifierReplayTranscript start R.horizon (cczReplaySeed capacity ambient R.nodes)
          (cczReplayContext capacity false R.context) lengthCap tr)) =
          encOpt (state.map (NativeCCZVerifierState.code ∘ NativeCCZKeyState.verifierState)) := by
  obtain ⟨one,hOne,hOneAt⟩ := nativeCCZRunReplyOnRecord_polytime split tracks
  obtain ⟨checked,hChecked,hCheckedAt⟩ := nativeCCZGuardedRecordReply_polytime hOne
  obtain ⟨f,hf,h⟩ := nativeCCZSeededMappedChronologicalReplay_polytime hChecked
  refine ⟨f,hf,?_⟩
  intro v depth ambient R start lengthCap tr capacity raw completed state
  let initial : NativeCCZKeyState v := NativeCCZKeyState.initial ambient R.nodes
  have hInitial : initial.Valid ambient R.nodes := NativeCCZKeyState.initial_valid _ _
  have hStep (r : ℕ) (raw : Str) (s : NativeCCZKeyState v) (_ : s.verifierState.Fits ambient R.nodes (3*7^v))
      (hs : s.Valid ambient R.nodes) :
      checked (tup [verifierReplayRecord R.context r raw,s.verifierState.code]) =
        encOpt ((R.advance split tracks r raw s).map (NativeCCZVerifierState.code ∘ NativeCCZKeyState.verifierState)) := by
    have hRead := hCheckedAt depth v R.jobs R.roster (wireList (List.ofFn (flatTrapPermutation R.π)))
      (tup (R.orders.map fun b => [b])) r raw s.verifierState.code
    change checked (tup [verifierReplayRecord R.context r raw,s.verifierState.code]) =
      (if r < R.horizon then one (tup [verifierReplayRecord R.context r raw,s.verifierState.code]) else [false]) at hRead
    rw [hRead]
    by_cases ht : r < R.horizon
    · rw [if_pos ht]
      exact hOneAt R r raw s ht hs
    · rw [if_neg ht,NativeCCZRun.advance,dif_neg ht]
      rfl
  have hKeep (r : ℕ) (raw : Str) (s : NativeCCZKeyState v) (_ : s.verifierState.Fits ambient R.nodes (3*7^v))
      (hs : s.Valid ambient R.nodes) (q : NativeCCZKeyState v) (hq : q ∈ R.advance split tracks r raw s) :
      q.verifierState.Fits ambient R.nodes (3*7^v) ∧ q.Valid ambient R.nodes := by
    have hNext := R.advance_valid split tracks r raw hs hq
    exact ⟨NativeCCZKeyState.valid_fits hNext,hNext⟩
  have hReplay := h (context := R.context) (advance := R.advance split tracks)
    NativeCCZKeyState.verifierState (fun s => s.Valid ambient R.nodes) initial
    (NativeCCZKeyState.valid_fits hInitial) hInitial hKeep hStep start R.horizon lengthCap tr
  have hSeed : initial.verifierState = NativeCCZVerifierState.initial ambient R.nodes := NativeCCZKeyState.initial_verifierState _ _
  simpa only [hSeed,cczReplaySeed] using hReplay

end QSampVerif.TriorthogonalCCZ

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolCCZViewContext


set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 3500

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic

attribute [local irreducible] protocolScale protocolPreparationJobs

/-- Read the CCZ runtime context from the same accepted preparation
view, retaining the actual private permutation, ordering bits and roster. -/
theorem nativeCCZViewContext_polytime {frontContext : Str → Str} (hFront : PolyTimeComputable frontContext) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (V : ClassicalVerifier) lam C tape (tr : List (Str × Str)) (roster : List Str) (perm order : Str),
        let x := commonInput lam C
        let μ := protocolScale lam C.encode.length
        let v := Nat.clog 3 (μ^3)
        let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
        let jobs := protocolPreparationJobs lam C
        let w := V.view x tape tr
        frontContext w = tup [preparationJobsCode jobs,unary (4^depth),unary (7^v),tup roster,perm,order] →
        f w = cczClockReplayContext depth v jobs roster perm order := by
  obtain ⟨header,hHeader,hh⟩ := protocolPreparationTapeHeader_polytime
  obtain ⟨common,hCommon,hc⟩ := tupField_polytime (0 : Fin 3)
  obtain ⟨leaves,hLeaves,hl⟩ := tupField_polytime (3 : Fin 4)
  obtain ⟨width,hWidth,hw⟩ := mul (constant 3) (argument (0 : Fin 1))
  choose field hField hF using (fun j : Fin 6 => tupField_polytime j)
  let prior (j : Fin 6) := field j ∘ frontContext
  have hPrior (j : Fin 6) : PolyTimeComputable (prior j) := (hField j).comp hFront
  let fourteen := leaves ∘ header ∘ common
  have hFourteen : PolyTimeComputable fourteen := hLeaves.comp (hHeader.comp hCommon)
  let physical := width ∘ selfDelim ∘ prior 2
  have hPhysical : PolyTimeComputable physical := hWidth.comp (StringTransducers.selfDelim_polytime.comp (hPrior 2))
  let fs := [prior 1,fourteen,physical,prior 0,prior 3,prior 2,prior 4,prior 5]
  refine ⟨fun w => tup (fs.map fun f => f w),tuple_polytime fs ?_,?_⟩
  · intro f hf
    simp only [fs,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact hPrior _ | exact hFourteen | exact hPhysical
  intro V lam C tape tr roster perm order x μ v depth jobs w hFrontAt
  let a : Fin 6 → Str := ![preparationJobsCode jobs,unary (4^depth),unary (7^v),tup roster,perm,order]
  let log := tup (tr.flatMap fun a => [a.1.take (V.msgBound x),a.2.take (V.msgBound x)])
  let bits := HNTest.NativeMeasurement.protocolCoinPrecision μ
  have hA (j : Fin 6) : prior j w = a j := (congrArg (field j) hFrontAt).trans (hF j a)
  have hX : common w = x := hc ![x,tape,log]
  have h14 : fourteen w = unary (14^depth) := by
    change leaves (header (common w)) = _
    rw [hX,show header x = preparationTapeHeader μ from hh lam C]
    exact hl ![unary (7^v),unary bits,unary (4^depth),unary (14^depth)]
  have hW : physical w = unary (3*7^v) := by
    change width (selfDelim (prior 2 w)) = _
    rw [show prior 2 w = unary (7^v) from hA 2]
    have hIn : selfDelim (unary (7^v)) = input (![7^v] : Fin 1 → ℕ) := by simp [input,tup]
    rw [hIn]
    exact hw ![7^v]
  change tup [prior 1 w,fourteen w,physical w,prior 0 w,prior 3 w,prior 2 w,prior 4 w,prior 5 w] = _
  rw [hA,h14,hW,hA,hA,hA,hA,hA]
  rfl

/-- Build the seed and fixed replay capacity from the original public
width and number of scheduled native nodes. -/
theorem nativeCCZViewReplaySeed_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ depth v ambient (jobs : List PreparationTreeKind) (roster : List Str) (perm order : Str),
      let total := (cczRootJobIndices jobs).length*cczDistillationNodes depth
      let room := nativeCCZReplayCapacity ambient total (3*7^v)
      let ctx := cczClockReplayContext depth v jobs roster perm order
      f (tup [unary ambient,ctx]) = tup [cczReplaySeed room ambient total,cczReplayContext room false ctx] := by
  obtain ⟨horizon,hHorizon,hh⟩ := nativeCCZClockHorizon_polytime
  obtain ⟨nodes,hNodes,hn⟩ := UnaryVariableDivision.div (argument (0 : Fin 1)) (constant cczDistillationNodeRounds)
  obtain ⟨initial,hInitial,hi⟩ := nativeCCZInitialState_polytime
  obtain ⟨capacity,hCapacity,hc⟩ := nativeCCZReplayCapacity_polytime
  choose pair hPair hP using (fun j : Fin 2 => tupField_polytime j)
  obtain ⟨width,hWidth,hw⟩ := tupField_polytime (2 : Fin 8)
  let total := nodes ∘ selfDelim ∘ horizon ∘ pair 1
  have hTotal : PolyTimeComputable total := hNodes.comp (StringTransducers.selfDelim_polytime.comp (hHorizon.comp (hPair 1)))
  let room (w : Str) := capacity (tup [pair 0 w,total w,width (pair 1 w)])
  have hRoom : PolyTimeComputable room := by
    apply hCapacity.comp
    apply tuple_polytime [pair 0,total,width ∘ pair 1]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hPair 0
    · exact hTotal
    · exact hWidth.comp (hPair 1)
  let start (w : Str) := initial (tup [pair 0 w,total w])
  have hStart : PolyTimeComputable start := hInitial.comp ((hPair 0).tup2 hTotal)
  let zero := StringTransducers.rewriteBits [] [] (fun _ => [])
  let one := StringTransducers.rewriteBits [true] [] (fun _ => [])
  have hZero : PolyTimeComputable zero := StringTransducers.rewriteBits_polytime ..
  have hOne : PolyTimeComputable one := StringTransducers.rewriteBits_polytime ..
  let seedContext (w : Str) := tup [one w,start w,room w]
  let liveContext (w : Str) := tup [zero w,pair 1 w,room w]
  have hSeedContext : PolyTimeComputable seedContext := by
    apply tuple_polytime [one,start,room]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hOne
    · exact hStart
    · exact hRoom
  have hLiveContext : PolyTimeComputable liveContext := by
    apply tuple_polytime [zero,pair 1,room]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hZero
    · exact hPair 1
    · exact hRoom
  let seed (w : Str) := tup [seedContext w,zero w,zero w]
  have hSeed : PolyTimeComputable seed := by
    apply tuple_polytime [seedContext,zero,zero]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hSeedContext
    · exact hZero
    · exact hZero
  refine ⟨fun w => tup [seed w,liveContext w],hSeed.tup2 hLiveContext,?_⟩
  intro depth v ambient jobs roster perm order n cap ctx
  let w := tup [unary ambient,ctx]
  have h0 : pair 0 w = unary ambient := hP 0 ![unary ambient,ctx]
  have h1 : pair 1 w = ctx := hP 1 ![unary ambient,ctx]
  have hW : width (pair 1 w) = unary (3*7^v) := by
    rw [h1]
    exact hw ![unary (4^depth),unary (14^depth),unary (3*7^v),preparationJobsCode jobs,tup roster,unary (7^v),perm,order]
  have hN : total w = unary n := by
    change nodes (selfDelim (horizon (pair 1 w))) = _
    have hH : horizon (pair 1 w) = unary (n*cczDistillationNodeRounds) := h1 ▸ hh depth v jobs roster perm order
    rw [hH]
    have hIn : selfDelim (unary (n*cczDistillationNodeRounds)) = input (![n*cczDistillationNodeRounds] : Fin 1 → ℕ) := by simp [input,tup]
    rw [hIn,hn]
    change unary (n*cczDistillationNodeRounds/cczDistillationNodeRounds) = unary n
    rw [Nat.mul_div_cancel _ (by decide)]
  have hRoom' : room w = unary cap := by
    change capacity (tup [pair 0 w,total w,width (pair 1 w)]) = _
    rw [h0,hN,hW]
    exact hc ambient n (3*7^v)
  have hStart' : start w = (NativeCCZVerifierState.initial ambient n).code := by
    change initial (tup [pair 0 w,total w]) = _
    rw [h0,hN]
    exact hi ambient n
  have hZ : zero w = [] := by simp [zero,StringTransducers.rewriteBits]
  have hO : one w = [true] := by simp [one,StringTransducers.rewriteBits]
  change tup [tup [tup [one w,start w,room w],zero w,zero w],tup [zero w,pair 1 w,room w]] = _
  rw [hZ,hO,hStart',hRoom',h1]
  rfl

end QSampVerif.TriorthogonalCCZ

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolCCZRunSend


set_option autoImplicit false
set_option maxHeartbeats 1750000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms.Complexity HonestSourceEval TrapCode UnaryTupleArithmetic NativeEvalProgram

def cczRunSendContext (context : Str) (round ambient gates reports : ℕ) : Str :=
  tup [context,unary round,unary ambient,unary gates,unary reports]

private theorem cvqcPrivate8_nativeCCZClockSendOnState_polytime {send : Str → Str} (hSend : PolyTimeComputable send) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ depth v ambient gates reports round (jobs : List PreparationTreeKind) (roster : List Str) (perm order : Str)
        (s : NativeCCZVerifierState),
        let ctx := cczClockReplayContext depth v jobs roster perm order
        f (tup [cczRunSendContext ctx round ambient gates reports,s.code]) =
          send (tup [unary ambient,unary gates,unary reports,cczGlobalClockRequest depth (3*7^v) round jobs s roster]) := by
  obtain ⟨setup,hSetup,hAt⟩ := nativeCCZClockSetup_polytime
  choose pair hPair hP using (fun j : Fin 2 => tupField_polytime j)
  choose field hField hF using (fun j : Fin 5 => tupField_polytime j)
  let param (j : Fin 5) := field j ∘ pair 0
  have hMeta (j : Fin 5) : PolyTimeComputable (param j) := (hField j).comp (hPair 0)
  let req (w : Str) := setup (tup [param 0 w,param 1 w,pair 1 w])
  have hReq : PolyTimeComputable req := by
    apply hSetup.comp
    apply tuple_polytime [param 0,param 1,pair 1]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hMeta 0
    · exact hMeta 1
    · exact hPair 1
  refine ⟨fun w => send (tup [param 2 w,param 3 w,param 4 w,req w]),hSend.comp (tuple_polytime [param 2,param 3,param 4,req] ?_),?_⟩
  · intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact hMeta 2
    · exact hMeta 3
    · exact hMeta 4
    · exact hReq
  intro depth v ambient gates reports round jobs roster perm order s ctx
  let a : Fin 5 → Str := ![ctx,unary round,unary ambient,unary gates,unary reports]
  let b := tup (List.ofFn a)
  let w := tup [b,s.code]
  have h0 : pair 0 w = b := hP 0 ![b,s.code]
  have h1 : pair 1 w = s.code := hP 1 ![b,s.code]
  have hA (j : Fin 5) : param j w = a j := (congrArg (field j) h0).trans (hF j a)
  have hReq' : req w = cczGlobalClockRequest depth (3*7^v) round jobs s roster := by
    change setup (tup [param 0 w,param 1 w,pair 1 w]) = _
    rw [show param 0 w = ctx from hA 0,show param 1 w = unary round from hA 1,h1]
    exact hAt depth v jobs roster perm order round s
  change send (tup [param 2 w,param 3 w,param 4 w,req w]) = _
  rw [hA,hA,hA,hReq']
  rfl

namespace NativeCCZRun

variable {v depth ambient : ℕ}

/-- The next original command at the same current live native state. -/
noncomputable def command (R : NativeCCZRun v depth ambient) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tracks : Fin 4 ≃ Bool × Fin 2) (r gates reports : ℕ) (h : r < R.horizon) (s : NativeCCZKeyState v) : Str :=
  let a := cczDistillationRoundAddress depth r
  let root := R.rootAt ⟨a.1,(R.address_bounds r h).1⟩
  let node := R.nodeAt r h
  let k := R.localRound r h
  let member : CCZPublicMembers depth := cczStateMembers (a.1*cczDistillationNodes depth) s.verifierState
  NativeProgramEncoding.evalProgram ambient gates reports (root.layout.roundEval split tracks node member k)
    (root.layout.roundEval_wires split tracks node member k).le

/-- The exact requested circuit is within the public compiler capacity
and leaves only the original report padding to the shared interpreter. -/
theorem command_hasNativeCircuit (R : NativeCCZRun v depth ambient) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tracks : Fin 4 ≃ Bool × Fin 2) (r gates reports : ℕ) (h : r < R.horizon) (s : NativeCCZKeyState v)
    (hGates : 195*(3*7^v) ≤ gates) (hReports : 36*(3*7^v) ≤ reports) :
    ∃ cmd : SharedEvalCommand ambient gates, cmd.circuit.outW.length ≤ reports ∧
      R.command split tracks r gates reports h s = NativeProgramEncoding.evalProgram ambient gates reports cmd.circuit cmd.dataFits := by
  let a := cczDistillationRoundAddress depth r
  let root := R.rootAt ⟨a.1,(R.address_bounds r h).1⟩
  let node := R.nodeAt r h
  let k := R.localRound r h
  let member : CCZPublicMembers depth := cczStateMembers (a.1*cczDistillationNodes depth) s.verifierState
  let E := root.layout.roundEval split tracks node member k
  have hCap := root.layout.roundEval_capacity split tracks node member k
  exact ⟨⟨E,(root.layout.roundEval_wires split tracks node member k).le,hCap.1.trans hGates⟩,hCap.2.trans hReports,rfl⟩

end NativeCCZRun

/-- Send a literal verifier command on the original clock after a
successful replay. Rejection emits the ordinary empty message. -/
theorem nativeCCZRunSend_polytime (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ {v depth ambient : ℕ} (R : NativeCCZRun v depth ambient) (r gates reports : ℕ) (h : r < R.horizon)
        (s : Option (NativeCCZKeyState v)), (∀ q ∈ s,q.Valid ambient R.nodes) →
        195*(3*7^v) ≤ gates → 36*(3*7^v) ≤ reports →
        f (tup [cczRunSendContext R.context r ambient gates reports,
          encOpt (s.map (NativeCCZVerifierState.code ∘ NativeCCZKeyState.verifierState))]) =
          (s.map (R.command split tracks r gates reports h)).getD [] := by
  obtain ⟨command,hCommand,hc⟩ := cczGlobalClockCommand_polytime split tracks
  obtain ⟨send,hSend,hs⟩ := cvqcPrivate8_nativeCCZClockSendOnState_polytime hCommand
  obtain ⟨f,hf,hf'⟩ := nativeVerifierStateOutput_polytime hSend
  refine ⟨f,hf,?_⟩
  intro v depth ambient R r gates reports h s hValid hGates hReports
  let ctx := cczRunSendContext R.context r ambient gates reports
  change f (tup [ctx,encOpt (s.map (NativeCCZVerifierState.code ∘ NativeCCZKeyState.verifierState))]) = _
  rw [hf']
  cases s with
  | none => rfl
  | some q =>
    let a := cczDistillationRoundAddress depth r
    let j : Fin (cczRootJobIndices R.jobs).length := ⟨a.1,(R.address_bounds r h).1⟩
    let p := R.rootAt j
    let node := R.nodeAt r h
    let k := R.localRound r h
    have hj : a.1 < (cczRootJobIndices (cczGlobalJobs depth p.before p.after)).length := by rw [← p.jobsEq]; exact j.isLt
    have hq : q.Valid ambient R.nodes := hValid q rfl
    have hDo := hc p.layout node q.verifierState r gates reports hj k (R.rootJob_matches p hj)
      (R.nodeAt_ordinal r h).symm rfl (R.rootCapacity r h q hq) hq.2.2 hGates hReports
    have hSend' := hs depth v ambient gates reports r R.jobs R.roster (wireList (List.ofFn (flatTrapPermutation R.π)))
      (tup (R.orders.map fun b => [b])) q.verifierState
    change send (tup [ctx,q.verifierState.code]) = R.command split tracks r gates reports h q
    rw [show send (tup [ctx,q.verifierState.code]) = _ from hSend',p.jobsEq,← p.rosterEq,hDo]
    rfl

end QSampVerif.TriorthogonalCCZ

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolCCZViewReplay


set_option autoImplicit false
set_option maxHeartbeats 1650000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms.Complexity HonestSourceEval TrapCode UnaryTupleArithmetic

/-- The verifier can recover the typed native CCZ state from its original
full view, with exactly the original clipping and chronological boundaries. -/
theorem nativeCCZViewReplay_polytime (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    {start horizon : Str → ℕ} {viewContext ambientSize : Str → Str}
    (hStart : PolyTimeComputable (fun x => unary (start x)))
    (hHorizon : PolyTimeComputable (fun x => unary (horizon x)))
    (hContext : PolyTimeComputable viewContext) (hAmbient : PolyTimeComputable ambientSize) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ {v depth ambient : ℕ} (R : NativeCCZRun v depth ambient) (V : ClassicalVerifier)
        (x tape : Str) (tr : List (Str × Str)),
        let view := V.view x tape tr
        horizon x = R.horizon → ambientSize x = unary ambient → viewContext view = R.context →
        let first := start x
        let completed := List.range (min (tr.length-first) R.horizon)
        let raw (i : ℕ) := ((((tr[first+i]?).map Prod.snd).getD []).take (V.msgBound x))
        let stage := completed.foldl (fun s r => s.bind (R.advance split tracks r (raw r)))
          (some (NativeCCZKeyState.initial ambient R.nodes))
        f view = encOpt (stage.map (NativeCCZVerifierState.code ∘ NativeCCZKeyState.verifierState)) := by
  obtain ⟨seed,hSeed,hs⟩ := nativeCCZViewReplaySeed_polytime
  obtain ⟨replay,hReplay,hr⟩ := nativeCCZRunReplay_polytime split tracks
  obtain ⟨common,hCommon,hc⟩ := tupField_polytime (0 : Fin 3)
  choose pair hPair hP using (fun j : Fin 2 => tupField_polytime j)
  let manifest (w : Str) := seed (tup [ambientSize (common w),viewContext w])
  have hManifest : PolyTimeComputable manifest := hSeed.comp ((hAmbient.comp hCommon).tup2 hContext)
  let initial := pair 0 ∘ manifest
  let configuration := pair 1 ∘ manifest
  have hInitial : PolyTimeComputable initial := (hPair 0).comp hManifest
  have hConfiguration : PolyTimeComputable configuration := (hPair 1).comp hManifest
  obtain ⟨records,hRecords,hRec⟩ := verifierReplayTranscript_polytime hStart hHorizon hInitial hConfiguration
  refine ⟨replay ∘ records,hReplay.comp hRecords,?_⟩
  intro v depth ambient R V x tape tr view hTotal hSize hCtx first completed raw stage
  let log := tup (tr.flatMap fun row => [row.1.take (V.msgBound x),row.2.take (V.msgBound x)])
  let room := nativeCCZReplayCapacity ambient R.nodes (3*7^v)
  let q := cczReplaySeed room ambient R.nodes
  let conf := cczReplayContext room false R.context
  have hx : common view = x := hc ![x,tape,log]
  have hManifest' : manifest view = tup [q,conf] := by
    change seed (tup [ambientSize (common view),viewContext view]) = _
    rw [hx,hSize,hCtx]
    exact hs depth v ambient R.jobs R.roster (wireList (List.ofFn (flatTrapPermutation R.π))) (tup (R.orders.map fun b => [b]))
  have hi : initial view = q := (congrArg (pair 0) hManifest').trans (hP 0 ![q,conf])
  have hConf : configuration view = conf := (congrArg (pair 1) hManifest').trans (hP 1 ![q,conf])
  change replay (records view) = _
  rw [hRec V x tape tr,hi,hConf,hTotal]
  exact hr R first (V.msgBound x) tr

end QSampVerif.TriorthogonalCCZ

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolCCZViewCallbacks


set_option autoImplicit false
set_option maxHeartbeats 1900000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic NativeEvalProgram

namespace NativeCCZRun

variable {v depth ambient : ℕ}

noncomputable def stateAt (R : NativeCCZRun v depth ambient) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (first lengthCap : ℕ) (tr : List (Str × Str)) : Option (NativeCCZKeyState v) :=
  let raw (r : ℕ) := ((((tr[first+r]?).map Prod.snd).getD []).take lengthCap)
  let completed := List.range (min (tr.length-first) R.horizon)
  completed.foldl (fun s r => s.bind (R.advance split tracks r (raw r))) (some (NativeCCZKeyState.initial ambient R.nodes))

theorem stateAt_valid (R : NativeCCZRun v depth ambient) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (first lengthCap : ℕ) (tr : List (Str × Str)) (q : NativeCCZKeyState v) (h : q ∈ R.stateAt split tracks first lengthCap tr) :
    q.Valid ambient R.nodes := by
  let raw (r : ℕ) := ((((tr[first+r]?).map Prod.snd).getD []).take lengthCap)
  let run (s : Option (NativeCCZKeyState v)) (r : ℕ) := s.bind (R.advance split tracks r (raw r))
  have hFold (rounds : List ℕ) (s : Option (NativeCCZKeyState v)) (hS : ∀ p ∈ s,p.Valid ambient R.nodes) :
      ∀ p ∈ rounds.foldl run s,p.Valid ambient R.nodes := by
    induction rounds generalizing s with
    | nil => exact hS
    | cons r tail ih =>
      apply ih
      intro p hp
      cases s with
      | none => cases hp
      | some t => exact R.advance_valid split tracks r (raw r) (hS t rfl) hp
  exact hFold _ _ (fun p hp => by cases hp; exact NativeCCZKeyState.initial_valid _ _) q h

/-- A later accepting trace cannot have passed through a rejected
prefix. The shorter replay reads exactly the same original report cells. -/
theorem stateAt_prefix_isSome (R : NativeCCZRun v depth ambient) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tracks : Fin 4 ≃ Bool × Fin 2) (first cap k : ℕ) (tr : List (Str × Str))
    (hFull : (R.stateAt split tracks first cap tr).isSome = true) :
    (R.stateAt split tracks first cap (tr.take k)).isSome = true := by
  let raw (xs : List (Str × Str)) (r : ℕ) := ((((xs[first+r]?).map Prod.snd).getD []).take cap)
  let step (xs : List (Str × Str)) (s : Option (NativeCCZKeyState v)) (r : ℕ) := s.bind (R.advance split tracks r (raw xs r))
  let finish := min (tr.length-first) R.horizon
  let done := min ((tr.take k).length-first) R.horizon
  let seed : Option (NativeCCZKeyState v) := some (NativeCCZKeyState.initial ambient R.nodes)
  have hLen : (tr.take k).length = min k tr.length := List.length_take
  have hDone : done ≤ finish := by
    dsimp only [done,finish]
    rw [hLen]
    omega
  have hSplit : List.range finish = List.range done ++ (List.range finish).drop done := by
    have h := List.take_append_drop done (List.range finish)
    rw [List.take_range,Nat.min_eq_left hDone] at h
    exact h.symm
  have hRaw (i : ℕ) (hi : i < done) : raw (tr.take k) i = raw tr i := by
    have hn : done ≤ (tr.take k).length-first := Nat.min_le_left ..
    have hk : first+i < k := by omega
    change ((((tr.take k)[first+i]?).map Prod.snd).getD []).take cap = _
    rw [List.getElem?_take_of_lt hk]
  have hFold (rs : List ℕ) (h : ∀ r ∈ rs,r < done) (s : Option (NativeCCZKeyState v)) :
      rs.foldl (step (tr.take k)) s = rs.foldl (step tr) s := by
    induction rs generalizing s with
    | nil => rfl
    | cons i rest ih =>
      simp only [List.foldl_cons]
      have he : step (tr.take k) s i = step tr s i := by
        unfold step
        rw [hRaw i (h i List.mem_cons_self)]
      rw [he]
      exact ih (fun j hj => h j (List.mem_cons_of_mem _ hj)) _
  have hReject (rs : List ℕ) : rs.foldl (step tr) none = none := by
    induction rs with
    | nil => rfl
    | cons i rest ih => exact ih
  change ((List.range done).foldl (step (tr.take k)) seed).isSome = true
  change ((List.range finish).foldl (step tr) seed).isSome = true at hFull
  rw [hFold _ (fun _ hi => List.mem_range.mp hi)]
  rw [hSplit,List.foldl_append] at hFull
  cases h : (List.range done).foldl (step tr) seed with
  | none => simp [h,hReject] at hFull
  | some q => rfl

/-- On an accepting CCZ trajectory each earlier literal send names a
valid Eval circuit, read from the same typed state and report cells. -/
theorem acceptedPrefix_hasNativeCircuit (R : NativeCCZRun v depth ambient) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tracks : Fin 4 ≃ Bool × Fin 2) (first cap k gates reports : ℕ) (tr : List (Str × Str))
    (hFull : (R.stateAt split tracks first cap tr).isSome = true)
    (hRound : (tr.take k).length-first < R.horizon)
    (hGates : 195*(3*7^v) ≤ gates) (hReports : 36*(3*7^v) ≤ reports) :
    ∃ cmd : SharedEvalCommand ambient gates, cmd.circuit.outW.length ≤ reports ∧
      ((R.stateAt split tracks first cap (tr.take k)).map
        (R.command split tracks ((tr.take k).length-first) gates reports hRound)).getD [] =
      NativeProgramEncoding.evalProgram ambient gates reports cmd.circuit cmd.dataFits := by
  have h := R.stateAt_prefix_isSome split tracks first cap k tr hFull
  cases he : R.stateAt split tracks first cap (tr.take k) with
  | none => simp [he] at h
  | some q =>
    rw [Option.map_some,Option.getD_some]
    exact R.command_hasNativeCircuit split tracks _ gates reports hRound q hGates hReports

end NativeCCZRun

/-- The verifier's next and finish functions use only the native state
replayed from the same clipped view. They share the original stage clock
and expose the state encoder for the subsequent target circuit. -/
theorem nativeCCZViewCallbacks_polytime (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    {start horizon : Str → ℕ} {viewContext bounds : Str → Str}
    (hStart : PolyTimeComputable (fun x => unary (start x)))
    (hHorizon : PolyTimeComputable (fun x => unary (horizon x)))
    (hContext : PolyTimeComputable viewContext) (hBounds : PolyTimeComputable bounds) :
    ∃ (state next : Str → Str) (finish : Str → Option Str),
      PolyTimeComputable state ∧ PolyTimeComputable next ∧ PolyTimeComputable (fun w => encOpt (finish w)) ∧
      ∀ {v depth ambient : ℕ} (R : NativeCCZRun v depth ambient) (V : ClassicalVerifier) (x tape : Str)
        (tr : List (Str × Str)) (gates reports : ℕ),
        let view := V.view x tape tr
        horizon x = R.horizon → bounds x = tup [unary ambient,unary gates,unary reports] → viewContext view = R.context →
        let current := R.stateAt split tracks (start x) (V.msgBound x) tr
        state view = encOpt (current.map (NativeCCZVerifierState.code ∘ NativeCCZKeyState.verifierState)) ∧
        finish view = current.map (fun _ => []) ∧
        ∀ (h : tr.length-start x < R.horizon), 195*(3*7^v) ≤ gates → 36*(3*7^v) ≤ reports →
          next view = (current.map (R.command split tracks (tr.length-start x) gates reports h)).getD [] := by
  choose size hSize hs using (fun j : Fin 3 => tupField_polytime j)
  let ambientSize := size 0 ∘ bounds
  have hAmbientSize : PolyTimeComputable ambientSize := (hSize 0).comp hBounds
  obtain ⟨state,hState,hStateAt⟩ := nativeCCZViewReplay_polytime split tracks hStart hHorizon hContext hAmbientSize
  obtain ⟨send,hSend,hSendAt⟩ := nativeCCZRunSend_polytime split tracks
  obtain ⟨count,hCount,hc⟩ := verifierTranscriptLength_polytime
  obtain ⟨common,hCommon,hm⟩ := tupField_polytime (0 : Fin 3)
  obtain ⟨subtract,hSubtract,hd⟩ := sub (argument (0 : Fin 2)) (argument 1)
  let first (w : Str) := unary (start (common w))
  have hFirst : PolyTimeComputable first := hStart.comp hCommon
  let lap (w : Str) := subtract (tup [count w,first w])
  have hLap : PolyTimeComputable lap := hSubtract.comp (hCount.tup2 hFirst)
  let limit (j : Fin 3) := size j ∘ bounds ∘ common
  have hLimit (j : Fin 3) : PolyTimeComputable (limit j) := (hSize j).comp (hBounds.comp hCommon)
  let fs := [viewContext,lap,limit 0,limit 1,limit 2]
  let play (w : Str) := tup (fs.map fun f => f w)
  have hPlay : PolyTimeComputable play := by
    apply tuple_polytime fs
    intro f hf
    simp only [fs,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact hContext
    · exact hLap
    · exact hLimit 0
    · exact hLimit 1
    · exact hLimit 2
  let next (w : Str) := send (tup [play w,state w])
  have hNext : PolyTimeComputable next := hSend.comp (hPlay.tup2 hState)
  let finish := nativeVerifierStateVerdict ∘ state
  have hFinish : PolyTimeComputable (fun w => encOpt (finish w)) := nativeVerifierStateVerdict_polytime.comp hState
  refine ⟨state,next,finish,hState,hNext,hFinish,?_⟩
  intro v depth ambient R V x tape tr gates reports view hHorizon' hBounds' hContext' current
  let clipped := tup (tr.flatMap fun a => [a.1.take (V.msgBound x),a.2.take (V.msgBound x)])
  let b : Fin 3 → Str := ![unary ambient,unary gates,unary reports]
  have hx : common view = x := hm ![x,tape,clipped]
  have hSize' : ambientSize x = unary ambient := (congrArg (size 0) hBounds').trans (hs 0 b)
  have hR : state view = encOpt (current.map (NativeCCZVerifierState.code ∘ NativeCCZKeyState.verifierState)) :=
    hStateAt R V x tape tr hHorizon' hSize' hContext'
  refine ⟨hR,?_,?_⟩
  · change nativeVerifierStateVerdict (state view) = _
    rw [hR,nativeVerifierStateVerdict_at,Option.map_map]
    rfl
  · intro hRound hGate hReport
    have hFirst' : first view = unary (start x) := congrArg (fun x => unary (start x)) hx
    have hLap' : lap view = unary (tr.length-start x) := by
      change subtract (tup [count view,first view]) = _
      rw [show count view = unary tr.length from hc V x tape tr,hFirst']
      exact hd ![tr.length,start x]
    have hB (j : Fin 3) : limit j view = b j :=
      (congrArg (size j ∘ bounds) hx).trans ((congrArg (size j) hBounds').trans (hs j b))
    have hPlay' : play view = cczRunSendContext R.context (tr.length-start x) ambient gates reports := by
      change tup [viewContext view,lap view,limit 0 view,limit 1 view,limit 2 view] = _
      rw [hContext',hLap',hB,hB,hB]
      rfl
    change send (tup [play view,state view]) = _
    rw [hPlay',hR]
    exact hSendAt R (tr.length-start x) gates reports hRound current
      (R.stateAt_valid split tracks (start x) (V.msgBound x) tr) hGate hReport

end QSampVerif.TriorthogonalCCZ

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolCCZLiteralPrefix


set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 8500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.TriorthogonalCCZ.NativeCCZRun

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript

variable {v depth ambient : ℕ}

private theorem cvqcPrivate11_stateAt_take_eq_fold (R : NativeCCZRun v depth ambient) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tracks : Fin 4 ≃ Bool × Fin 2) (first cap k : ℕ) (tr : Transcript)
    (hTime : first+k ≤ tr.length) (hHorizon : k ≤ R.horizon) :
    R.stateAt split tracks first cap (tr.take (first+k)) =
      (List.range k).foldl (fun s r => s.bind (R.advance split tracks r ((((tr[first+r]?).map Prod.snd).getD []).take cap)))
        (some (NativeCCZKeyState.initial ambient R.nodes)) := by
  unfold NativeCCZRun.stateAt
  rw [List.length_take,Nat.min_eq_left hTime,Nat.add_sub_cancel_left,Nat.min_eq_left hHorizon]
  let raw (q : Transcript) (r : ℕ) := ((((q[first+r]?).map Prod.snd).getD []).take cap)
  let step (q : Transcript) (s : Option (NativeCCZKeyState v)) (r : ℕ) := s.bind (R.advance split tracks r (raw q r))
  have hFold (rows : List ℕ) (hRows : ∀ r ∈ rows, r < k) (s : Option (NativeCCZKeyState v)) :
      rows.foldl (step (tr.take (first+k))) s = rows.foldl (step tr) s := by
    induction rows generalizing s with
    | nil => rfl
    | cons r tail ih =>
      have hRaw : raw (tr.take (first+k)) r = raw tr r := by
        have hr := hRows r (by simp)
        unfold raw
        rw [List.getElem?_take_of_lt (Nat.add_lt_add_left hr first)]
      simp only [List.foldl_cons,step,hRaw]
      exact ih (fun i hi => hRows i (List.mem_cons_of_mem _ hi)) _
  exact hFold _ (fun r hr => List.mem_range.mp hr) _

/-- Appending one original reply to a completed CCZ prefix updates the
retained verifier state with precisely that chronological raw word. -/
theorem stateAt_literal_next (R : NativeCCZRun v depth ambient) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tracks : Fin 4 ≃ Bool × Fin 2) (first cap k : ℕ) (tr : Transcript)
    (hTime : first+k+1 ≤ tr.length) (hHorizon : k < R.horizon) :
    R.stateAt split tracks first cap (tr.take (first+k+1)) =
      (R.stateAt split tracks first cap (tr.take (first+k))).bind
        (R.advance split tracks k ((((tr[first+k]?).map Prod.snd).getD []).take cap)) := by
  rw [Nat.add_assoc,R.cvqcPrivate11_stateAt_take_eq_fold split tracks first cap (k+1) tr (by omega) hHorizon,
    R.cvqcPrivate11_stateAt_take_eq_fold split tracks first cap k tr (by omega) hHorizon.le,
    List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil]

/-- A complete typed path of strict padded replies determines the
original retained controller at every prefix of the same transcript. -/
theorem stateAt_literal_path (R : NativeCCZRun v depth ambient) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tracks : Fin 4 ≃ Bool × Fin 2) (first cap reports count : ℕ) (tr : Transcript)
    (raw : Fin count → Qubits reports) (trace : ℕ → NativeCCZKeyState v)
    (hTime : first+count ≤ tr.length) (hHorizon : count ≤ R.horizon) (hCap : reports ≤ cap)
    (hInit : trace 0 = NativeCCZKeyState.initial ambient R.nodes)
    (hWords : ∀ j : Fin count, (tr[first+j.val]?).map Prod.snd = some (List.ofFn (raw j)))
    (hNext : ∀ j : Fin count, R.advance split tracks j.val (List.ofFn (raw j)) (trace j.val) = some (trace (j.val+1))) :
    ∀ k ≤ count, R.stateAt split tracks first cap (tr.take (first+k)) = some (trace k) := by
  intro k hk
  induction k with
  | zero =>
    rw [R.cvqcPrivate11_stateAt_take_eq_fold split tracks first cap 0 tr (by omega) (Nat.zero_le _),List.range_zero,List.foldl_nil,hInit]
  | succ k ih =>
    let j : Fin count := ⟨k,hk⟩
    rw [← Nat.add_assoc]
    rw [R.stateAt_literal_next split tracks first cap k tr (by omega) (j.isLt.trans_le hHorizon),ih (Nat.le_of_succ_le hk),
      Option.bind_some,show (tr[first+k]?).map Prod.snd = some (List.ofFn (raw j)) from hWords j,Option.getD_some,
      List.take_of_length_le (by rw [List.length_ofFn]; exact hCap)]
    exact hNext j

end QSampVerif.TriorthogonalCCZ.NativeCCZRun

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolCCZLiteralAcceptedTrajectory


set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript CCZInjection
open scoped Classical

/-- The number of reply bits actually inspected at each original
distillation round. The encoder and outer decoder have no measured
feedback, and unused raw reply bits remain in the original transcript. -/
def cczDistillationVerifiedWidth (v : ℕ) (k : Fin cczDistillationNodeRounds) : ℕ :=
  match cczDistillationRoundAt k with
  | .outerEncoder => 0
  | .use _ stage => nativeCCZUseFeedbackPackets stage*(3*7^v)
  | .syndrome => 36*(3*7^v)
  | .outerDecoder => 0
  | .decoderH _ => 2*(3*7^v)

namespace CCZGlobalPreparationLayout

theorem roundAdvance_width_of_some {v depth ambient : ℕ} {before after : List PreparationTreeKind}
    (P : CCZGlobalPreparationLayout v depth ambient before after)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (node : CCZTreeNode depth) (first : ℕ) (π : Equiv.Perm (TrapCode.Positions v)) (orders : List Bool)
    (hDigits : ∀ k ∈ P.keys,k.length ≤ 2) (k : Fin cczDistillationNodeRounds) (raw : Str)
    (s t : NativeCCZKeyState v) (h : P.roundAdvance split tracks node first π orders hDigits k raw s = some t) :
    cczDistillationVerifiedWidth v k ≤ raw.length := by
  unfold cczDistillationVerifiedWidth
  unfold CCZGlobalPreparationLayout.roundAdvance at h
  cases hRound : cczDistillationRoundAt k <;> rw [hRound] at h
  · exact Nat.zero_le _
  · exact nativeCCZUseAdvance_width_of_some split tracks π s _ _ _ _ _ raw t h
  · by_contra hShort
    simp [NativeCCZPlacedUse.applyPatch,nativeCCZAuthenticatedSyndromeKeys,hShort] at h
  · exact Nat.zero_le _
  · by_contra hShort
    simp [NativeCCZPlacedUse.applyPatch,nativeCCZAuthenticatedHKeys,hShort] at h

end CCZGlobalPreparationLayout

namespace NativeCCZRun

theorem advance_width_of_some {v depth ambient : ℕ} (R : NativeCCZRun v depth ambient)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (j : ℕ) (hJ : j < R.horizon) (raw : Str) (s t : NativeCCZKeyState v)
    (h : R.advance split tracks j raw s = some t) :
    cczDistillationVerifiedWidth v (R.localRound j hJ) ≤ raw.length := by
  unfold NativeCCZRun.advance at h
  rw [dif_pos hJ] at h
  exact CCZGlobalPreparationLayout.roundAdvance_width_of_some _ split tracks _ _ R.π R.orders _ _ raw s t h

/-- Invert an accepted original CCZ transcript into its complete
chronological typed trajectory. Each step uses the clipped literal
reply, wide enough for its authenticated fields. -/
theorem stateAt_literal_acceptedTrajectory {v depth ambient : ℕ} (R : NativeCCZRun v depth ambient)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (start cap count : ℕ) (tr : Transcript) (hTime : start+count ≤ tr.length) (hCount : count ≤ R.horizon)
    (last : NativeCCZKeyState v)
    (hLast : R.stateAt split tracks start cap (tr.take (start+count)) = some last) :
    let raw (r : ℕ) := ((((tr[start+r]?).map Prod.snd).getD []).take cap)
    ∃ trace : ℕ → NativeCCZKeyState v,
      trace 0 = NativeCCZKeyState.initial ambient R.nodes ∧ trace count = last ∧
      (∀ k ≤ count, R.stateAt split tracks start cap (tr.take (start+k)) = some (trace k)) ∧
      (∀ k (hk : k < count),
        R.advance split tracks k (raw k) (trace k) = some (trace (k+1)) ∧
          cczDistillationVerifiedWidth v (R.localRound k (hk.trans_le hCount)) ≤ (raw k).length) := by
  intro raw
  let state (k : ℕ) := R.stateAt split tracks start cap (tr.take (start+k))
  have hSome : ∀ k ≤ count, (state k).isSome = true := by
    apply Nat.decreasingInduction (motive := fun k (_ : k ≤ count) => (state k).isSome = true)
    · intro j hj hNext
      have h := R.stateAt_literal_next split tracks start cap j tr (by omega) (hj.trans_le hCount)
      change state (j+1) = (state j).bind (R.advance split tracks j (raw j)) at h
      cases e : state j with
      | none =>
        rw [e,Option.bind_none] at h
        rw [h] at hNext
        contradiction
      | some _ => rfl
    · rw [show state count = some last from hLast]
      rfl
  let trace (k : ℕ) := (state k).getD (NativeCCZKeyState.initial ambient R.nodes)
  have hState (k : ℕ) (hk : k ≤ count) : state k = some (trace k) := by
    cases h : state k with
    | none =>
      have hh := hSome k hk
      rw [h] at hh
      contradiction
    | some x =>
      simp only [trace,h,Option.getD_some]
  have hBase : state 0 = some (NativeCCZKeyState.initial ambient R.nodes) := by
    have hCut := show start ≤ tr.length by omega
    simp only [state,NativeCCZRun.stateAt,Nat.add_zero,List.length_take,min_eq_left hCut,Nat.sub_self,Nat.zero_min,
      List.range_zero,List.foldl_nil]
  refine ⟨trace,Option.some.inj ((hState 0 (Nat.zero_le _)).symm.trans hBase),
    Option.some.inj ((hState count le_rfl).symm.trans hLast),hState,?_⟩
  intro k hk
  have hStep := R.stateAt_literal_next split tracks start cap k tr (by omega) (hk.trans_le hCount)
  change state (k+1) = (state k).bind (R.advance split tracks k (raw k)) at hStep
  rw [hState k hk.le,hState (k+1) hk,Option.bind_some] at hStep
  exact ⟨hStep.symm,R.advance_width_of_some split tracks k (hk.trans_le hCount) (raw k) _ _ hStep.symm⟩

end NativeCCZRun

end QSampVerif.TriorthogonalCCZ

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolCCZStaticNodeCommands


set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic

/-- All the public inputs for placing one literal node command on the
original protocol core. The member table contains only masked selectors. -/
def cczNodeCommandInput (ambient gates reports base width : ℕ) (member : Fin 14 → Fin 3 → Bool)
    (roster : List Str) : Str :=
  tup [unary ambient,unary gates,unary reports,unary base,unary width,cczPublicMemberWord member,tup roster]

private theorem cvqcPrivate13_cczNodePlacedProgram_polytime {roles : ℕ}
    (q : ∀ {depth : ℕ}, CCZTreeNode depth → CCZPublicMembers depth → Fin roles ↪ CCZTreePacket depth)
    (G R : ℕ) (eval : ∀ {width ambient : ℕ}, (Fin roles × Fin width ↪ Fin ambient) → EvalCircuit)
    (fit : ∀ {width ambient : ℕ} (p : Fin roles × Fin width ↪ Fin ambient), (eval p).N ≤ ambient)
    (hRows : ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ {depth width ambient base : ℕ} {roster : List Str}
        (L : CCZAcceptedNodeRoster width ambient roster base) (node : CCZTreeNode depth)
        (member : CCZPublicMembers depth) (place : CCZTreePacket depth × Fin width ↪ Fin ambient),
        (∀ p j, L.wire p j = place (.inr (node,p),j)) →
        f (tup [unary base,unary width,cczPublicMemberWord (member node),tup roster]) =
          packetRows (CCZTreeNode.placePackets (q node member) place))
    (hProgram : ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ {width ambient : ℕ} (place : Fin roles × Fin width ↪ Fin ambient) (gates reports : ℕ),
        G*width ≤ gates → R*width ≤ reports →
        f (tup [unary ambient,unary gates,unary reports,packetRows place,unary width]) =
          NativeProgramEncoding.evalProgram ambient gates reports (eval place) (fit place)) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ {depth width ambient base : ℕ} {roster : List Str}
        (L : CCZAcceptedNodeRoster width ambient roster base) (node : CCZTreeNode depth)
        (member : CCZPublicMembers depth) (place : CCZTreePacket depth × Fin width ↪ Fin ambient)
        (gates reports : ℕ),
        (∀ p j, L.wire p j = place (.inr (node,p),j)) → G*width ≤ gates → R*width ≤ reports →
        let p := CCZTreeNode.placePackets (q node member) place
        f (cczNodeCommandInput ambient gates reports base width (member node) roster) =
          NativeProgramEncoding.evalProgram ambient gates reports (eval p) (fit p) := by
  obtain ⟨rows,hRows,hR⟩ := hRows
  obtain ⟨program,hProgram,hP⟩ := hProgram
  choose field hField hF using (fun j : Fin 7 => tupField_polytime j)
  let plan (w : Str) := tup [field 3 w,field 4 w,field 5 w,field 6 w]
  have hPlan : PolyTimeComputable plan := by
    apply tuple_polytime [field 3,field 4,field 5,field 6]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> exact hField _
  let fs := [field 0,field 1,field 2,rows ∘ plan,field 4]
  refine ⟨fun w => program (tup (fs.map fun f => f w)),hProgram.comp (tuple_polytime fs ?_),?_⟩
  · intro f hf
    simp only [fs,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact hField 0
    · exact hField 1
    · exact hField 2
    · exact hRows.comp hPlan
    · exact hField 4
  intro depth width ambient base roster L node member place gates reports hPlace hGate hReport p
  let members := cczPublicMemberWord (member node)
  let a : Fin 7 → Str := ![unary ambient,unary gates,unary reports,unary base,unary width,members,tup roster]
  let w := tup (List.ofFn a)
  have hA (j : Fin 7) : field j w = a j := hF j a
  have hPlan' : plan w = tup [unary base,unary width,members,tup roster] := by
    change tup [field 3 w,field 4 w,field 5 w,field 6 w] = _
    rw [hA,hA,hA,hA]
    rfl
  have hAt : rows (plan w) = packetRows p :=
    (congrArg rows hPlan').trans (hR L node member place hPlace)
  change program (tup [field 0 w,field 1 w,field 2 w,rows (plan w),field 4 w]) = _
  rw [hA,hA,hA,hA,hAt]
  exact hP p gates reports hGate hReport

theorem cczRosterOuterEncoderCommand_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {depth width ambient base : ℕ} {roster : List Str}
      (L : CCZAcceptedNodeRoster width ambient roster base) (node : CCZTreeNode depth)
      (member : CCZPublicMembers depth) (place : CCZTreePacket depth × Fin width ↪ Fin ambient)
      (gates reports : ℕ),
      (∀ p j, L.wire p j = place (.inr (node,p),j)) → 177*width ≤ gates →
      let p := CCZTreeNode.placePackets (cczEncoderPacket node) place
      f (cczNodeCommandInput ambient gates reports base width (member node) roster) =
        NativeProgramEncoding.evalProgram ambient gates reports (nativeOuterEncoderEval p) le_rfl := by
  have hEncode : ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ {width ambient : ℕ} (p : Fin 42 × Fin width ↪ Fin ambient) (gates reports : ℕ),
        177*width ≤ gates → 0*width ≤ reports →
        f (tup [unary ambient,unary gates,unary reports,packetRows p,unary width]) =
          NativeProgramEncoding.evalProgram ambient gates reports (nativeOuterEncoderEval p) le_rfl := by
    obtain ⟨f,hf,h⟩ := nativeOuterEncoderProgram_polytime
    exact ⟨f,hf,fun p gates reports hg _ => h p gates reports hg⟩
  obtain ⟨f,hf,h⟩ := cvqcPrivate13_cczNodePlacedProgram_polytime (fun node _ => cczEncoderPacket node) 177 0
    (fun p => nativeOuterEncoderEval p) (fun _ => le_rfl) cczEncoderRosterRows_polytime hEncode
  exact ⟨f,hf,fun L node member place gates reports hPlace hGate => h L node member place gates reports hPlace hGate (by simp)⟩

theorem cczRosterSyndromeCommand_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {depth width ambient base : ℕ} {roster : List Str}
      (L : CCZAcceptedNodeRoster width ambient roster base) (node : CCZTreeNode depth)
      (member : CCZPublicMembers depth) (place : CCZTreePacket depth × Fin width ↪ Fin ambient)
      (gates reports : ℕ),
      (∀ p j, L.wire p j = place (.inr (node,p),j)) → 195*width ≤ gates → 36*width ≤ reports →
      let p := CCZTreeNode.placePackets (node.syndromePacket member) place
      f (cczNodeCommandInput ambient gates reports base width (member node) roster) =
        NativeProgramEncoding.evalProgram ambient gates reports (nativeSyndromeEval p) le_rfl := by
  apply cvqcPrivate13_cczNodePlacedProgram_polytime CCZTreeNode.syndromePacket 195 36
    (fun p => nativeSyndromeEval p) (fun _ => le_rfl) cczSyndromeRosterRows_polytime
  simpa only [nativeSyndromeGateWord_length] using nativeSyndromeProgram_polytime

theorem cczRosterOuterDecoderCommand_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {depth width ambient base : ℕ} {roster : List Str}
      (L : CCZAcceptedNodeRoster width ambient roster base) (node : CCZTreeNode depth)
      (member : CCZPublicMembers depth) (place : CCZTreePacket depth × Fin width ↪ Fin ambient)
      (gates reports : ℕ),
      (∀ p j, L.wire p j = place (.inr (node,p),j)) → 177*width ≤ gates →
      let p := CCZTreeNode.placePackets (node.decoderInputPacket member) place
      f (cczNodeCommandInput ambient gates reports base width (member node) roster) =
        NativeProgramEncoding.evalProgram ambient gates reports (nativeOuterDecoderEval p) le_rfl := by
  have hDecode : ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ {width ambient : ℕ} (p : Fin 42 × Fin width ↪ Fin ambient) (gates reports : ℕ),
        177*width ≤ gates → 0*width ≤ reports →
        f (tup [unary ambient,unary gates,unary reports,packetRows p,unary width]) =
          NativeProgramEncoding.evalProgram ambient gates reports (nativeOuterDecoderEval p) le_rfl := by
    obtain ⟨f,hf,h⟩ := nativeOuterDecoderProgram_polytime
    exact ⟨f,hf,fun p gates reports hg _ => h p gates reports (by simpa only [outerDecoderWord_length] using hg)⟩
  obtain ⟨f,hf,h⟩ := cvqcPrivate13_cczNodePlacedProgram_polytime CCZTreeNode.decoderInputPacket 177 0
    (fun p => nativeOuterDecoderEval p) (fun _ => le_rfl) cczDecoderRosterRows_polytime hDecode
  exact ⟨f,hf,fun L node member place gates reports hPlace hGate => h L node member place gates reports hPlace hGate (by simp)⟩

theorem cczRosterDecoderBellCommand_polytime (i : Fin 11) : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {depth width ambient base : ℕ} {roster : List Str}
      (L : CCZAcceptedNodeRoster width ambient roster base) (node : CCZTreeNode depth)
      (member : CCZPublicMembers depth) (place : CCZTreePacket depth × Fin width ↪ Fin ambient)
      (gates reports : ℕ),
      (∀ p j, L.wire p j = place (.inr (node,p),j)) → 2*width ≤ gates → 2*width ≤ reports →
      let p := CCZTreeNode.placePackets (cczDecoderBellPacket node member i) place
      f (cczNodeCommandInput ambient gates reports base width (member node) roster) =
        NativeProgramEncoding.evalProgram ambient gates reports (nativeBellReadEval (pairs := 1) p) le_rfl := by
  exact cvqcPrivate13_cczNodePlacedProgram_polytime (fun node member => cczDecoderBellPacket node member i) 2 2
    (fun p => nativeBellReadEval (pairs := 1) p) (fun _ => le_rfl) (cczDecoderBellRosterRows_polytime i)
    (nativeBellReadProgram_polytime 1)

/-- The shared interpreter capacity covers every syndrome packet and the
largest gate word of these native CCZ node commands. -/
theorem protocolCCZStaticSlots_fit (lam : ℕ) (C : TargetCircuit) :
    let v := Nat.clog 3 ((protocolScale lam C.encode.length)^3)
    195*(3*7^v) ≤ protocolFourGateSlots lam C ∧ 36*(3*7^v) ≤ protocolFourReportSlots lam C := by
  intro v
  exact ⟨le_rfl,Nat.mul_le_mul_right _ (by decide)⟩

end QSampVerif.TriorthogonalCCZ

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolCCZOriginalNodeClipping


set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 8000
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms.Complexity TrapCode CCZInjection Distillation

private theorem cvqcPrivate14_reportPrefix_length {width : ℕ} {raw padded : Str}
    (h : raw.take width = padded.take width) : width ≤ raw.length ↔ width ≤ padded.length := by
  have hLen := congrArg List.length h
  simp only [List.length_take] at hLen
  omega

private theorem cvqcPrivate14_reportPrefix_bits {width : ℕ} {raw padded : Str}
    (h : raw.take width = padded.take width) :
    (fun j : Fin width => raw.getD j.val false) = fun j => padded.getD j.val false := by
  funext j
  have he := congrArg (fun a : Str => a.getD j.val false) h
  simpa only [List.getD_eq_getElem?_getD,List.getElem?_take_of_lt j.isLt] using he

/-- A Section 10 original round sees precisely the accepted report prefix.
Its width comparison also agrees for short replies. -/
theorem CCZGlobalPreparationLayout.roundAdvance_prefix_congr {v depth ambient : ℕ} {before after : List PreparationTreeKind}
    (P : CCZGlobalPreparationLayout v depth ambient before after)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (node : CCZTreeNode depth) (first : ℕ) (π : Equiv.Perm (Positions v)) (orders : List Bool)
    (hDigits : ∀ d ∈ P.keys,d.length ≤ 2) (k : Fin cczDistillationNodeRounds)
    (raw padded : Str) (state : NativeCCZKeyState v)
    (h : raw.take (cczDistillationVerifiedWidth v k) = padded.take (cczDistillationVerifiedWidth v k)) :
    P.roundAdvance split tracks node first π orders hDigits k raw state =
      P.roundAdvance split tracks node first π orders hDigits k padded state := by
  classical
  unfold CCZGlobalPreparationLayout.roundAdvance
  unfold cczDistillationVerifiedWidth at h
  cases hr : cczDistillationRoundAt k <;> rw [hr] at h <;> dsimp only at h <;> try rfl
  · exact nativeCCZUseAdvance_prefix_congr _ _ _ _ _ _ _ _ _ _ _ h
  · dsimp only
    unfold nativeCCZAuthenticatedSyndromeKeys
    have hWidth := cvqcPrivate14_reportPrefix_length h
    rw [cvqcPrivate14_reportPrefix_bits h]
    by_cases hr : 36*(3*7^v) ≤ raw.length
    · simp only [hr,hWidth.mp hr,true_and]
    · have hp : ¬36*(3*7^v) ≤ padded.length := fun hp => hr (hWidth.mpr hp)
      simp only [hr,hp,false_and,if_false]
  · dsimp only
    unfold nativeCCZAuthenticatedHKeys
    have hWidth := cvqcPrivate14_reportPrefix_length h
    rw [cvqcPrivate14_reportPrefix_bits h]
    by_cases hr : 2*(3*7^v) ≤ raw.length
    · simp only [if_pos hr,if_pos (hWidth.mp hr)]
    · have hp : ¬2*(3*7^v) ≤ padded.length := fun hp => hr (hWidth.mpr hp)
      simp only [if_neg hr,if_neg hp]

/-- Replace the report words of a complete typed node trajectory by other raw
words with the same inspected prefixes. The initial and final actual states are preserved. -/
theorem CCZGlobalPreparationLayout.nodeTrajectory_prefix_congr {v depth ambient : ℕ} {before after : List PreparationTreeKind}
    (P : CCZGlobalPreparationLayout v depth ambient before after)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (node : CCZTreeNode depth) (first : ℕ) (π : Equiv.Perm (Positions v)) (orders : List Bool)
    (hDigits : ∀ d ∈ P.keys,d.length ≤ 2) (raw padded : Fin cczDistillationNodeRounds → Str)
    (state : Fin (cczDistillationNodeRounds+1) → NativeCCZKeyState v)
    (h : ∀ k, (raw k).take (cczDistillationVerifiedWidth v k) = (padded k).take (cczDistillationVerifiedWidth v k))
    (steps : ∀ k, P.roundAdvance split tracks node first π orders hDigits k (padded k) (state k.castSucc) = some (state k.succ)) :
    ∀ k, P.roundAdvance split tracks node first π orders hDigits k (raw k) (state k.castSucc) = some (state k.succ) :=
  fun k => (P.roundAdvance_prefix_congr split tracks node first π orders hDigits k (raw k) (padded k) (state k.castSucc) (h k)).trans (steps k)

end QSampVerif.TriorthogonalCCZ

end


