-- Prove2me | Definitions.hex_4c.hex_ce.Def_CVQC_FourState_60c1695536
-- name    : CVQC_FourState_60c1695536
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T16:52:14.592434+00:00
-- url     : https://prove2.me/theorems/4cce2803-975c-501c-ac2a-394cf2827e3d
-- title:
--   Four Distillation Horizon
-- statement:
--   - **Four Distillation Horizon.** Every four-ary resource tree is complete before it can be consumed by the fourteen-ary CCZ stage. The count uses the public job roster.
--   - **Four Distillation Dispatch.** The four-ary stage processes the applicable jobs in their original roster order. Each selected job keeps its global preparation index.
--   - **Four Distillation Command.** On a scheduled round, select the original preparation job, build the public commands for its disclosed wires, and send the command of its current internal node. Only the command reaches the prover.
--   - **Four Distillation Roster Command.** The command selector acts on the literal accepted preparation roster. Its resource kind, public addresses and physical register come from that same job's original real-copy disclosure.
--
--   The corresponding formal source files are [Lem_QSampVerif_ProtocolFourDistillationHorizon](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolFourDistillationHorizon.lean), [Lem_QSampVerif_ProtocolFourDistillationDispatch](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolFourDistillationDispatch.lean), [Lem_QSampVerif_ProtocolFourDistillationCommand](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolFourDistillationCommand.lean), [Lem_QSampVerif_ProtocolFourDistillationRosterCommand](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolFourDistillationRosterCommand.lean), [Lem_QSampVerif_ProtocolFourDistillationContext](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolFourDistillationContext.lean), [Lem_QSampVerif_ProtocolFourDistillationVerdict](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolFourDistillationVerdict.lean), [Lem_QSampVerif_ProtocolFourDistillationReply](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolFourDistillationReply.lean), [Lem_QSampVerif_ProtocolFourDistillationCallbacks](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolFourDistillationCallbacks.lean), [Lem_QSampVerif_ProtocolFourDistillationSizes](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolFourDistillationSizes.lean), [Lem_QSampVerif_ProtocolFourRosterFactor](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolFourRosterFactor.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolFourDistillationHorizon.lean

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
import Definitions.hex_fd.hex_eb.Def_CVQC_QuantumCircuits_949a55f791
import Definitions.hex_60.hex_31.Def_CVQC_QuantumCircuits_0d10a08110
import Definitions.hex_f6.hex_74.Def_CVQC_QuantumCircuits_f53b2eb1b3
import Definitions.hex_1b.hex_e3.Def_CVQC_Protocol_442e379f74
import Definitions.hex_05.hex_e0.Def_CVQC_Protocol_d53fdb115b
import Definitions.hex_d8.hex_a0.Def_CVQC_Protocol_8de5c8fc2b
import Definitions.hex_ba.hex_ea.Def_CVQC_Protocol_c597aab93d
import Definitions.hex_98.hex_5b.Def_CVQC_StatePreparation_30f8d8805c
import Definitions.hex_00.hex_b5.Def_CVQC_GraphState_db19dbc7b5
import Definitions.hex_2d.hex_51.Def_CVQC_QuantumCircuits_58b8138759


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolFourDistillationHorizon


set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace QSampVerif

open QAlgorithms.Complexity Distillation HonestSourceEval UnaryTupleArithmetic

/-- Every four-ary resource tree is complete before it can be consumed
by the fourteen-ary CCZ stage. The count uses the public job roster. -/
def protocolFourDistillationRounds (lam : ℕ) (C : TargetCircuit) : ℕ :=
  let μ := protocolScale lam C.encode.length
  let ell := Nat.clog 2 (μ^3+2*(8*μ)+1)
  ((protocolPreparationJobs lam C).filter fun k => decide (k ≠ .ccz)).length * distillationRounds ell

private theorem cvqcPrivate1_fourJobCount_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ jobs : List PreparationTreeKind,
      f (preparationJobsCode jobs) = unary ((jobs.filter fun k => decide (k ≠ .ccz)).length) := by
  let emit (w : Str) := unary ((!w.getD 0 false).toNat)
  obtain ⟨f,hf,h⟩ := FiniteStateReadout.bounded_polytime 3 emit
  obtain ⟨count,hCount,hc⟩ := StackMachineComposition.TupleMap.map_polytime hf
  have hAt (k : PreparationTreeKind) : f k.code = if k ≠ .ccz then [true] else [] := by
    rw [h _ (by cases k <;> decide)]
    cases k <;> rfl
  refine ⟨count,hCount,?_⟩
  intro jobs
  rw [preparationJobsCode,hc,List.flatMap_map]
  induction jobs with
  | nil => rfl
  | cons k ks ih =>
    have h : f k.code = if k ≠ .ccz then [true] else [] := hAt k
    change f k.code ++ ks.flatMap (fun a => f a.code) = _
    rw [h,ih]
    by_cases hk : k = .ccz
    · subst k
      simp
    · simp [hk,unary,List.replicate_succ]

attribute [local irreducible] protocolScale protocolPreparationJobs

/-- The fixed chronological horizon for all four-ary internal nodes has
a uniform polynomial-time program on the original common input. -/
theorem protocolFourDistillationRounds_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ lam C, f (commonInput lam C) = unary (protocolFourDistillationRounds lam C) := by
  obtain ⟨jobs,hJobs,hj⟩ := protocolPreparationJobs_polytime
  obtain ⟨header,hHeader,hh⟩ := protocolPreparationTapeHeader_polytime
  obtain ⟨count,hCount,hc⟩ := cvqcPrivate1_fourJobCount_polytime
  obtain ⟨tree,hTree,ht⟩ := distillationRounds_polytime
  obtain ⟨leaves,hLeaves,hl⟩ := tupField_polytime (2 : Fin 4)
  obtain ⟨prod,hProd,hp⟩ := mul (argument (0 : Fin 2)) (argument 1)
  let size := tree ∘ leaves ∘ header
  have hSize : PolyTimeComputable size := hTree.comp (hLeaves.comp hHeader)
  refine ⟨fun w => prod (tup [count (jobs w),size w]),hProd.comp ((hCount.comp hJobs).tup2 hSize),?_⟩
  intro lam C
  let x := commonInput lam C
  let μ := protocolScale lam C.encode.length
  let v := Nat.clog 3 (μ^3)
  let ell := Nat.clog 2 (μ^3+2*(8*μ)+1)
  let bits := HNTest.NativeMeasurement.protocolCoinPrecision μ
  let J := ((protocolPreparationJobs lam C).filter fun k => decide (k ≠ .ccz)).length
  have hLeaf : leaves (preparationTapeHeader μ) = unary (4^ell) :=
    hl ![unary (7^v),unary bits,unary (4^ell),unary (14^ell)]
  have hSize' : size x = unary (distillationRounds ell) := by
    change tree (leaves (header x)) = _
    have he : header x = preparationTapeHeader μ := hh lam C
    rw [he,hLeaf,ht]
  have hJ : count (jobs x) = unary J := by
    rw [show jobs x = preparationJobsCode (protocolPreparationJobs lam C) from hj lam C,hc]
  change prod (tup [count (jobs x),size x]) = unary (J*distillationRounds ell)
  rw [hJ,hSize']
  exact hp ![J,distillationRounds ell]

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolFourDistillationDispatch


set_option autoImplicit false
set_option maxHeartbeats 2300000

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic Distillation

/-- The four-ary stage processes the applicable jobs in their original
roster order. Each selected job keeps its global preparation index. -/
def fourPreparationJobIndices (jobs : List PreparationTreeKind) : List ℕ :=
  (List.range jobs.length).filter (fun j => decide (jobs.getD j .ccz ≠ .ccz))

private theorem cvqcPrivate2_fourPreparationJobIndices_map (jobs : List PreparationTreeKind) :
    (fourPreparationJobIndices jobs).map (fun j => jobs.getD j .ccz) =
      jobs.filter (fun k => decide (k ≠ .ccz)) := by
  have hBase : (List.range jobs.length).map (fun j => jobs.getD j .ccz) = jobs := by
    apply List.ext_getElem
    · simp
    · intro j hj hJ
      rw [List.getElem_map,List.getElem_range,List.getD_eq_getElem _ _ hJ]
  conv_rhs => rw [← hBase]
  simp only [fourPreparationJobIndices,List.filter_map,Function.comp_def]

theorem fourPreparationJobIndices_length (jobs : List PreparationTreeKind) :
    (fourPreparationJobIndices jobs).length = (jobs.filter (fun k => decide (k ≠ .ccz))).length := by
  have h := congrArg List.length (cvqcPrivate2_fourPreparationJobIndices_map jobs)
  rwa [List.length_map] at h

theorem fourPreparationJobIndices_valid (jobs : List PreparationTreeKind) (j : ℕ)
    (h : j ∈ fourPreparationJobIndices jobs) :
    j < jobs.length ∧ jobs.getD j .ccz ≠ .ccz := by
  obtain ⟨hAt,hKind⟩ := List.mem_filter.mp h
  exact ⟨List.mem_range.mp hAt,of_decide_eq_true hKind⟩

/-- Select original unary roster indices satisfying any fixed predicate on
the five public preparation kinds. -/
theorem preparationJobIndices_polytime (keep : PreparationTreeKind → Bool) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ jobs : List PreparationTreeKind,
      f (preparationJobsCode jobs) =
        tup (((List.range jobs.length).filter fun j => keep (jobs.getD j .ccz)).map unary) := by
  obtain ⟨lookup,hLookup,hl⟩ := unaryTupleLookup_polytime
  obtain ⟨length,hLength,hc⟩ := NativeProgramEncoding.count_rows_polytime
  let only (w : Str) := unary ((if w = PreparationTreeKind.zero.code then keep .zero
    else if w = PreparationTreeKind.plus.code then keep .plus
    else if w = PreparationTreeKind.hadamard.code then keep .hadamard
    else if w = PreparationTreeKind.cnotPair.code then keep .cnotPair
    else keep .ccz).toNat)
  obtain ⟨flag,hFlag,hf⟩ := FiniteStateReadout.bounded_polytime 3 only
  choose pair hPair hP using (fun j : Fin 2 => tupField_polytime j)
  let code (w : Str) := lookup (tup [pair 1 w,pair 0 w])
  have hCode : PolyTimeComputable code := hLookup.comp ((hPair 1).tup2 (hPair 0))
  let empty := StringTransducers.rewriteBits [] [] (fun _ => [])
  have hEmpty : PolyTimeComputable empty := StringTransducers.rewriteBits_polytime ..
  let choices (w : Str) := tup [empty w,selfDelim (pair 1 w)]
  have hChoices : PolyTimeComputable choices := hEmpty.tup2 (StringTransducers.selfDelim_polytime.comp (hPair 1))
  let emit (w : Str) := lookup (tup [flag (code w),choices w])
  have hEmit : PolyTimeComputable emit := hLookup.comp ((hFlag.comp hCode).tup2 hChoices)
  obtain ⟨loop,hLoop,hs⟩ := NativeTemplateStream.indexedRows_polytime hEmit
  let same := StringTransducers.rewriteBits [] [] (fun b => [b])
  have hSame : PolyTimeComputable same := StringTransducers.rewriteBits_polytime ..
  refine ⟨fun w => loop (tup [same w,length w]),hLoop.comp (hSame.tup2 hLength),?_⟩
  intro jobs
  let codes := jobs.map PreparationTreeKind.code
  let hdr := tup codes
  have hSame' : same hdr = hdr := by simp [same,StringTransducers.rewriteBits]
  have hLen : length hdr = unary jobs.length := (hc codes).trans (congrArg unary (List.length_map ..))
  have hDigit (k : PreparationTreeKind) : flag k.code = unary (keep k).toNat := by
    rw [hf _ (by cases k <;> decide)]
    cases k <;> rfl
  have hAt (j : ℕ) (hj : j < jobs.length) :
      emit (tup [hdr,unary j]) = if keep (jobs.getD j .ccz) then selfDelim (unary j) else [] := by
    let w := tup [hdr,unary j]
    have h0 : pair 0 w = hdr := hP 0 ![hdr,unary j]
    have h1 : pair 1 w = unary j := hP 1 ![hdr,unary j]
    have he : code w = (jobs.getD j .ccz).code := by
      change lookup (tup [pair 1 w,pair 0 w]) = _
      rw [h0,h1,show hdr = tup codes from rfl,hl _ _ (by simpa only [codes,List.length_map] using hj)]
      simp only [codes,List.getElem_map,List.getD_eq_getElem _ _ hj]
    have hChoices' : choices w = tup [[],selfDelim (unary j)] := by
      change tup [empty w,selfDelim (pair 1 w)] = _
      have hz : empty w = [] := by
        have h : w.flatMap (fun _ => ([] : Str)) = [] := List.flatMap_eq_nil_iff.mpr (fun _ _ => rfl)
        simp only [empty,StringTransducers.rewriteBits,h,List.append_nil]
      rw [h1,hz]
    change lookup (tup [flag (code w),choices w]) = _
    rw [he,hDigit,hChoices']
    cases h : keep (jobs.getD j .ccz)
    · exact hl _ 0 (by simp)
    · exact hl _ 1 (by simp)
  change loop (tup [same hdr,length hdr]) = _
  rw [hSame',hLen,hs,List.flatMap_congr (fun j hj => hAt j (List.mem_range.mp hj))]
  have hFilter (ls : List ℕ) :
      ls.flatMap (fun j => if keep (jobs.getD j .ccz) then selfDelim (unary j) else []) =
        (ls.filter (fun j => keep (jobs.getD j .ccz))).flatMap (selfDelim ∘ unary) := by
    induction ls with
    | nil => rfl
    | cons j ls ih =>
      rw [List.flatMap_cons,ih,List.filter_cons]
      cases keep (jobs.getD j .ccz) <;> simp [Function.comp_def]
  rw [hFilter]
  simp only [tup,List.flatMap_map,Function.comp_def]

/-- List the selected four-ary jobs as original unary roster indices. -/
theorem fourPreparationJobIndices_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ jobs : List PreparationTreeKind, f (preparationJobsCode jobs) =
      tup ((fourPreparationJobIndices jobs).map unary) :=
  preparationJobIndices_polytime (fun k => decide (k ≠ .ccz))

/-- The global round number selects a preparation job and its local
bottom-up node number. The reply history does not affect either index. -/
def fourDistillationRoundAddress (jobs : List PreparationTreeKind) (depth round : ℕ) : ℕ × ℕ :=
  let t := distillationRounds depth
  ((fourPreparationJobIndices jobs).getD (round/t) 0,round%t)

theorem fourDistillationRoundAddress_valid (jobs : List PreparationTreeKind) (depth round : ℕ)
    (h : round < ((fourPreparationJobIndices jobs).length)*distillationRounds depth) :
    let addr := fourDistillationRoundAddress jobs depth round
    addr.1 < jobs.length ∧ jobs.getD addr.1 .ccz ≠ .ccz ∧ addr.2 < (fourTreeNodeOrder depth).length := by
  intro addr
  let t := distillationRounds depth
  have ht : 0 < t := by
    by_contra he
    have hZero : t = 0 := by omega
    rw [show distillationRounds depth = t from rfl,hZero,Nat.mul_zero] at h
    exact Nat.not_lt_zero _ h
  have hi : round/t < (fourPreparationJobIndices jobs).length := (Nat.div_lt_iff_lt_mul ht).mpr h
  have ha : addr.1 ∈ fourPreparationJobIndices jobs := by
    change (fourPreparationJobIndices jobs).getD (round/t) 0 ∈ _
    rw [List.getD_eq_getElem _ _ hi]
    exact List.getElem_mem hi
  have hv := fourPreparationJobIndices_valid jobs _ ha
  exact ⟨hv.1,hv.2,by change round%t < _; rw [fourTreeNodeOrder_length]; exact Nat.mod_lt _ ht⟩

/-- Uniformly select the current original roster index and its internal
node, using only the public horizon and the verifier's round counter. -/
theorem fourDistillationRoundAddress_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ jobs depth round,
      round < (fourPreparationJobIndices jobs).length*distillationRounds depth →
      let addr := fourDistillationRoundAddress jobs depth round
      f (tup [preparationJobsCode jobs,unary (4^depth),unary round]) = tup [unary addr.1,unary addr.2] := by
  obtain ⟨jobs,hJobs,hj⟩ := fourPreparationJobIndices_polytime
  obtain ⟨rounds,hRounds,hr⟩ := distillationRounds_polytime
  obtain ⟨lookup,hLookup,hl⟩ := unaryTupleLookup_polytime
  let division := UnaryVariableDivision.div (argument (0 : Fin 2)) (argument 1)
  have hRest := sub (argument (0 : Fin 2)) (mul (argument 1) division)
  obtain ⟨quotient,hQuotient,hq⟩ := division
  obtain ⟨remainder,hRemainder,hm⟩ := hRest
  choose field hField hF using (fun j : Fin 3 => tupField_polytime j)
  let args (w : Str) := tup [field 2 w,rounds (field 1 w)]
  have hArgs : PolyTimeComputable args := (hField 2).tup2 (hRounds.comp (hField 1))
  let select (w : Str) := lookup (tup [quotient (args w),jobs (field 0 w)])
  have hSelect : PolyTimeComputable select := hLookup.comp ((hQuotient.comp hArgs).tup2 (hJobs.comp (hField 0)))
  refine ⟨fun w => tup [select w,remainder (args w)],hSelect.tup2 (hRemainder.comp hArgs),?_⟩
  intro js depth round hRange addr
  let code := preparationJobsCode js
  let w := tup [code,unary (4^depth),unary round]
  let t := distillationRounds depth
  have ht : 0 < t := by
    by_contra he
    have hZero : t = 0 := by omega
    rw [show distillationRounds depth = t from rfl,hZero,Nat.mul_zero] at hRange
    exact Nat.not_lt_zero _ hRange
  have h0 : field 0 w = code := hF 0 ![code,unary (4^depth),unary round]
  have h1 : field 1 w = unary (4^depth) := hF 1 ![code,unary (4^depth),unary round]
  have h2 : field 2 w = unary round := hF 2 ![code,unary (4^depth),unary round]
  have hArg : args w = input (![round,t] : Fin 2 → ℕ) := by
    change tup [field 2 w,rounds (field 1 w)] = _
    rw [h2,h1,hr]
    rfl
  have hQ : quotient (args w) = unary (round/t) := by
    rw [hArg]
    exact hq ![round,t]
  have hM : remainder (args w) = unary (round%t) := by
    rw [hArg,hm]
    apply congrArg unary
    change round-t*(round/t) = round%t
    have h := Nat.mod_add_div round t
    omega
  let is := fourPreparationJobIndices js
  have hBound : round/t < is.length := (Nat.div_lt_iff_lt_mul ht).mpr hRange
  have hJob : select w = unary addr.1 := by
    change lookup (tup [quotient (args w),jobs (field 0 w)]) = _
    rw [hQ,h0,show code = preparationJobsCode js from rfl,hj,
      hl _ _ (by simpa only [List.length_map] using hBound),List.getElem_map]
    change unary is[round/t] = unary (is.getD (round/t) 0)
    rw [List.getD_eq_getElem _ _ hBound]
  change tup [select w,remainder (args w)] = _
  rw [hJob,hM]
  rfl

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolFourDistillationCommand


set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace QSampVerif

open QAlgorithms.Complexity Distillation HonestSourceEval UnaryTupleArithmetic

/-- On a scheduled round, select the original preparation job, build the
public commands for its disclosed wires, and send the command of its
current internal node. Only the command reaches the prover. -/
theorem fourDistillationCommand_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (jobs : List PreparationTreeKind) (roster : List Str) (depth v base ambient sourceRounds gates reports round : ℕ)
      (plans : List MBQCCopyPlan) (keys : List Str) (job : Fin jobs.length)
      (L : PreparationLeafPlacement jobs[job] v base ambient sourceRounds plans)
      (nodeIndex : Fin (fourTreeNodeOrder depth).length) (hLeaves : L.selected.length = 4^depth),
      round < (fourPreparationJobIndices jobs).length*distillationRounds depth →
      fourDistillationRoundAddress jobs depth round = (job.val,nodeIndex.val) →
      roster.length = jobs.length →
      roster[job.val]? = some (tup (preparationSelectedRunBank jobs[job] v base L.first
        (mbqcVerifierCopies 0 0 sourceRounds plans) keys L.selected)) →
      6*jobs[job].resourceRows v ≤ gates → 3*jobs[job].resourceRows v ≤ reports →
      f (tup [preparationJobsCode jobs,unary (4^depth),unary round,unary (7^v),unary ambient,
        unary gates,unary reports,tup roster]) =
        ((fourTreeNodeOrder depth)[nodeIndex]).program (jobs[job].distillationOrientation v)
          (L.fourPlacement hLeaves) gates reports := by
  obtain ⟨select,hSelect,hs⟩ := fourDistillationRoundAddress_polytime
  obtain ⟨compile,hCompile,hc⟩ := PreparationLeafPlacement.distillationTreePrograms_polytime
  obtain ⟨lookup,hLookup,hl⟩ := unaryTupleLookup_polytime
  choose field hField hF using (fun j : Fin 8 => tupField_polytime j)
  choose pair hPair hP using (fun j : Fin 2 => tupField_polytime j)
  let args (w : Str) := tup [field 0 w,field 1 w,field 2 w]
  have hArgs : PolyTimeComputable args := by
    apply tuple_polytime [field 0,field 1,field 2]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl <;> exact hField _
  let address := select ∘ args
  let job := pair 0 ∘ address
  let node := pair 1 ∘ address
  have hJob : PolyTimeComputable job := (hPair 0).comp (hSelect.comp hArgs)
  have hNode : PolyTimeComputable node := (hPair 1).comp (hSelect.comp hArgs)
  let kind (w : Str) := lookup (tup [job w,field 0 w])
  have hKind : PolyTimeComputable kind := hLookup.comp (hJob.tup2 (hField 0))
  let bank (w : Str) := lookup (tup [job w,field 7 w])
  have hBank : PolyTimeComputable bank := hLookup.comp (hJob.tup2 (hField 7))
  let prep (w : Str) := tup [field 4 w,tup [field 3 w,kind w],bank w]
  have hPrep : PolyTimeComputable prep := by
    apply tuple_polytime [field 4,fun w => tup [field 3 w,kind w],bank]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hField 4
    · exact (hField 3).tup2 hKind
    · exact hBank
  let programs (w : Str) := compile (tup [field 5 w,field 6 w,prep w])
  have hPrograms : PolyTimeComputable programs := by
    apply hCompile.comp
    apply tuple_polytime [field 5,field 6,prep]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hField 5
    · exact hField 6
    · exact hPrep
  refine ⟨fun w => lookup (tup [node w,programs w]),hLookup.comp (hNode.tup2 hPrograms),?_⟩
  intro jobs roster depth v base ambient sourceRounds gates reports round plans keys j L i hLeaves
    hRange hAddress hSize hAt hGates hReports
  let a : Fin 8 → Str := ![preparationJobsCode jobs,unary (4^depth),unary round,unary (7^v),unary ambient,
    unary gates,unary reports,tup roster]
  let w := tup (List.ofFn a)
  let k := jobs[j]
  let resource := tup (preparationSelectedRunBank k v base L.first (mbqcVerifierCopies 0 0 sourceRounds plans) keys L.selected)
  let choices := (fourTreeNodeOrder depth).map fun node =>
    node.program (k.distillationOrientation v) (L.fourPlacement hLeaves) gates reports
  have hA (b : Fin 8) : field b w = a b := hF b a
  have hPos : address w = tup [unary j.val,unary i.val] := by
    change select (tup [field 0 w,field 1 w,field 2 w]) = _
    rw [hA 0,hA 1,hA 2]
    have h := hs jobs depth round hRange
    change select (tup [preparationJobsCode jobs,unary (4^depth),unary round]) =
      tup [unary (fourDistillationRoundAddress jobs depth round).1,unary (fourDistillationRoundAddress jobs depth round).2] at h
    rw [hAddress] at h
    exact h
  have hJob' : job w = unary j.val :=
    (congrArg (pair 0) hPos).trans (hP 0 ![unary j.val,unary i.val])
  have hNode' : node w = unary i.val :=
    (congrArg (pair 1) hPos).trans (hP 1 ![unary j.val,unary i.val])
  have hKind' : kind w = k.code := by
    change lookup (tup [job w,field 0 w]) = _
    rw [hJob',hA 0]
    change lookup (tup [unary j.val,tup (jobs.map PreparationTreeKind.code)]) = _
    rw [hl _ _ (by simpa only [List.length_map] using j.isLt),List.getElem_map]
    rfl
  have hBank' : bank w = resource := by
    have hIn : j.val < roster.length := hSize.symm ▸ j.isLt
    have hVal : roster[j.val] = resource := Option.some.inj ((List.getElem?_eq_getElem hIn).symm.trans hAt)
    change lookup (tup [job w,field 7 w]) = _
    rw [hJob',show field 7 w = tup roster from hA 7,hl roster j.val hIn,hVal]
  have hPrep' : prep w = tup [unary ambient,tup [unary (7^v),k.code],resource] := by
    change tup [field 4 w,tup [field 3 w,kind w],bank w] = _
    rw [show field 4 w = unary ambient from hA 4,show field 3 w = unary (7^v) from hA 3,hKind',hBank']
  have hPrograms' : programs w = tup choices := by
    change compile (tup [field 5 w,field 6 w,prep w]) = _
    rw [show field 5 w = unary gates from hA 5,show field 6 w = unary reports from hA 6,hPrep']
    exact hc L keys hLeaves gates reports hGates hReports
  change lookup (tup [node w,programs w]) = _
  rw [hNode',hPrograms',hl _ _ (by simpa only [choices,List.length_map] using i.isLt)]
  simp only [choices,List.getElem_map]
  rfl

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolFourDistillationRosterCommand


set_option autoImplicit false
set_option maxHeartbeats 2200000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity Distillation

def FourRosterCommandSpec (f : Str → Str) : Prop :=
  ∀ (v depth bits base ambient sourceRounds gates reports round : ℕ)
  (π : Equiv.Perm (Fin (3*7^v))) (jobs : List PreparationTreeKind) (tapes : List Str) (keys : List Str)
  (hLen : jobs.length = tapes.length)
  (hData : base+mbqcPlanVertices (preparationRosterPlans v depth bits π jobs tapes) ≤ ambient)
  (hKeys : ((mbqcVerifierCopies 0 0 sourceRounds (preparationRosterPlans v depth bits π jobs tapes)).map
    MBQCVerifierCopy.terminalRounds).sum ≤ keys.length)
  (j : Fin jobs.length) (i : Fin (fourTreeNodeOrder depth).length)
  (hRange : round < (fourPreparationJobIndices jobs).length*distillationRounds depth)
  (hAddr : fourDistillationRoundAddress jobs depth round = (j.val,i.val)),
  let k := jobs[j]
  let L := preparationRosterLeafPlacement v depth bits base ambient sourceRounds π jobs tapes keys hLen hData hKeys j
  let copies := mbqcVerifierCopies 0 0 sourceRounds (preparationRosterPlans v depth bits π jobs tapes)
  let reveals := preparationRosterRevealRows v depth bits π jobs tapes
  let roster := preparationSelectedRosterBank v base jobs reveals copies keys
  let hKind : k ≠ .ccz := by
    have h := (fourDistillationRoundAddress_valid jobs depth round hRange).2.1
    rw [hAddr,List.getD_eq_getElem _ _ j.isLt] at h
    exact h
  let hLeaves : L.selected.length = 4^depth :=
    (preparationRosterLeafPlacement_count v depth bits base ambient sourceRounds π jobs tapes keys hLen hData hKeys j).trans
      (k.realCopies_of_four depth hKind)
  6*k.resourceRows v ≤ gates → 3*k.resourceRows v ≤ reports →
  f (tup [preparationJobsCode jobs,unary (4^depth),unary round,unary (7^v),unary ambient,
    unary gates,unary reports,tup roster]) =
    ((fourTreeNodeOrder depth)[i]).program (k.distillationOrientation v) (L.fourPlacement hLeaves) gates reports

/-- The command selector acts on the literal accepted preparation roster.
Its resource kind, public addresses and physical register come from
that same job's original real-copy disclosure. -/
theorem fourDistillationRosterCommand_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
      FourRosterCommandSpec f := by
  obtain ⟨f,hf,h⟩ := fourDistillationCommand_polytime
  refine ⟨f,hf,?_⟩
  intro v depth bits base ambient sourceRounds gates reports round π jobs tapes keys hLen hData hKeys j i hRange hAddr
    k L copies reveals roster hKind hLeaves hGates hReports
  have hRoster : roster.length = jobs.length := by
    simp only [roster,preparationSelectedRosterBank,List.length_map,List.length_range]
  have hR := preparationRosterLeafPlacement_at v depth bits base ambient sourceRounds π jobs tapes keys hLen hData hKeys j
  exact h jobs roster depth v base ambient sourceRounds gates reports round
    (preparationRosterPlans v depth bits π jobs tapes) keys j L i hLeaves hRange hAddr hRoster hR hGates hReports

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolFourDistillationContext


set_option autoImplicit false
set_option maxHeartbeats 2200000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic

attribute [local irreducible] protocolScale protocolPreparationJobs protocolPreparationRunTapes

/-- Compile the public dimensions and private row tables from the original
preparation input. The last two fields of the output are used only by
the verifier. -/
theorem protocolFourDistillationContext_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ lam C first (tape perm : Str) (roster : List Str),
      let μ := protocolScale lam C.encode.length
      let v := Nat.clog 3 (μ^3)
      let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
      f (tup [tup [commonInput lam C,unary first,tape],tup [perm,tup roster]]) =
        tup [preparationJobsCode (protocolPreparationJobs lam C),unary (4^depth),unary (7^v),tup roster,
          perm,tup ((protocolDistillationOrderTable lam C first tape).map fun b => [b])] := by
  obtain ⟨jobs,hJobs,hj⟩ := protocolPreparationJobs_polytime
  obtain ⟨header,hHeader,hh⟩ := protocolPreparationTapeHeader_polytime
  obtain ⟨order,hOrder,ho⟩ := protocolDistillationOrderTable_polytime
  choose pair hPair hP using (fun j : Fin 2 => tupField_polytime j)
  obtain ⟨common,hCommon,hc⟩ := tupField_polytime (0 : Fin 3)
  choose dim hDim hD using (fun j : Fin 4 => tupField_polytime j)
  let input := common ∘ pair 0
  have hInput : PolyTimeComputable input := hCommon.comp (hPair 0)
  let fields := [jobs ∘ input,dim 2 ∘ header ∘ input,dim 0 ∘ header ∘ input,
    pair 1 ∘ pair 1,pair 0 ∘ pair 1,order ∘ pair 0]
  refine ⟨fun w => tup (fields.map fun f => f w),tuple_polytime fields ?_,?_⟩
  · intro f hf
    simp only [fields,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hJobs.comp hInput
    · exact (hDim 2).comp (hHeader.comp hInput)
    · exact (hDim 0).comp (hHeader.comp hInput)
    · exact (hPair 1).comp (hPair 1)
    · exact (hPair 0).comp (hPair 1)
    · exact hOrder.comp (hPair 0)
  intro lam C first tape perm roster μ v depth
  let x := commonInput lam C
  let c := tup [x,unary first,tape]
  let privateBank := tup [perm,tup roster]
  let w := tup [c,privateBank]
  have h0 : pair 0 w = c := hP 0 ![c,privateBank]
  have h1 : pair 1 w = privateBank := hP 1 ![c,privateBank]
  have hX : input w = x := (congrArg common h0).trans (hc ![x,unary first,tape])
  have hJobs' : jobs (input w) = preparationJobsCode (protocolPreparationJobs lam C) :=
    (congrArg jobs hX).trans (hj lam C)
  have hHeader' : header (input w) = preparationTapeHeader μ :=
    (congrArg header hX).trans (hh lam C)
  let bits := HNTest.NativeMeasurement.protocolCoinPrecision μ
  have hDepth : dim 2 (preparationTapeHeader μ) = unary (4^depth) :=
    hD 2 ![unary (7^v),unary bits,unary (4^depth),unary (14^depth)]
  have hV : dim 0 (preparationTapeHeader μ) = unary (7^v) :=
    hD 0 ![unary (7^v),unary bits,unary (4^depth),unary (14^depth)]
  have hOrd : order c = tup ((protocolDistillationOrderTable lam C first tape).map fun b => [b]) :=
    ho lam C first tape
  change tup [jobs (input w),dim 2 (header (input w)),dim 0 (header (input w)),pair 1 (pair 1 w),
    pair 0 (pair 1 w),order (pair 0 w)] = _
  rw [hJobs',hHeader',hDepth,hV,h0,h1,show pair 1 privateBank = tup roster from hP 1 ![perm,tup roster],
    show pair 0 privateBank = perm from hP 0 ![perm,tup roster],hOrd]

/-- Obtain the four-ary verifier context directly from the original
clipped view and the already accepted preparation handoff. -/
theorem protocolFourDistillationContextFromView_polytime {offset bank : Str → Str}
    (hOffset : PolyTimeComputable offset) (hBank : PolyTimeComputable bank) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (V : ClassicalVerifier) lam C (tape perm : Str) (tr : List (Str × Str)) (roster : List Str),
        let x := commonInput lam C
        let μ := protocolScale lam C.encode.length
        let v := Nat.clog 3 (μ^3)
        let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
        let first := (offset x).length
        let w := V.view x tape tr
        offset x = unary first →
        bank w = tup [perm,tup roster] →
        f w = tup [preparationJobsCode (protocolPreparationJobs lam C),unary (4^depth),unary (7^v),
          tup roster,perm,tup ((protocolDistillationOrderTable lam C first tape).map fun b => [b])] := by
  obtain ⟨context,hContext,hc⟩ := protocolFourDistillationContext_polytime
  choose field hField hF using (fun j : Fin 3 => tupField_polytime j)
  let original (w : Str) := tup [field 0 w,offset (field 0 w),field 1 w]
  have hOriginal : PolyTimeComputable original := by
    apply tuple_polytime [field 0,offset ∘ field 0,field 1]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hField 0
    · exact hOffset.comp (hField 0)
    · exact hField 1
  refine ⟨fun w => context (tup [original w,bank w]),hContext.comp (hOriginal.tup2 hBank),?_⟩
  intro V lam C tape perm tr roster x μ v depth first w hFirst hBank'
  let log := tup (tr.flatMap fun row => [row.1.take (V.msgBound x),row.2.take (V.msgBound x)])
  have h0 : field 0 w = x := hF 0 ![x,tape,log]
  have h1 : field 1 w = tape := hF 1 ![x,tape,log]
  change context (tup [tup [field 0 w,offset (field 0 w),field 1 w],bank w]) = _
  rw [h0,h1,hFirst,hBank']
  exact hc lam C first tape perm roster

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolFourDistillationVerdict


set_option autoImplicit false
set_option maxHeartbeats 2500000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity Distillation TrapCode HonestSourceEval UnaryTupleArithmetic

def FourRosterVerdictSpec (f : Str → Str) : Prop :=
  ∀ (jobs : List PreparationTreeKind) (roster : List Str) (secrets : List Bool)
  (depth v base ambient sourceRounds round : ℕ) (plans : List MBQCCopyPlan) (keys : List Str)
  (j : Fin jobs.length) (L : PreparationLeafPlacement jobs[j] v base ambient sourceRounds plans)
  (i : Fin (fourTreeNodeOrder depth).length) (_hLeaves : L.selected.length = 4^depth)
  (π : Equiv.Perm (Positions v)) (raw : Qubits (3*(jobs[j].resourceRows v))) (secret : Bool),
  round < (fourPreparationJobIndices jobs).length*distillationRounds depth →
  fourDistillationRoundAddress jobs depth round = (j.val,i.val) →
  roster.length = jobs.length →
  roster[j.val]? = some (tup (preparationSelectedRunBank jobs[j] v base L.first
    (mbqcVerifierCopies 0 0 sourceRounds plans) keys L.selected)) →
  secrets[j.val]? = some secret →
  (∀ p : Fin L.selected.length,
    mbqcTerminalKeyIndex (mbqcVerifierCopies 0 0 sourceRounds plans) (L.copyIndex p).val 0+
      jobs[j].resourceRows v ≤ keys.length) →
  (∀ w ∈ keys, w.length ≤ 2) →
  let k := jobs[j]
  let node := (fourTreeNodeOrder depth)[i]
  let key := node.replayedKeys (k.distillationOrientation v) (terminalDistillationLeaves (L.distillationBank keys))
  let updated := mixedDistillationPadUpdate (k.distillationOrientation v)
    ((fun j => (key j).1),(fun j => (key j).2))
  f (tup [preparationJobsCode jobs,unary (4^depth),unary round,
    tup [unary (7^v),wireList (List.ofFn (flatTrapPermutation π)),List.ofFn raw],
    tup [tup roster,tup (secrets.map fun b => [b])]]) =
    [((k.distillationChecks secret).map (PreparationTreeKind.distillationCheckAccept π
      k.distillationBlockOrientation raw updated.1 updated.2)).all id]

/-- Select the job, node, private endpoint order and Pauli tape at the
same indices used by the public command. Verify the raw physical reply
against the original authenticated leaf records. -/
theorem fourDistillationVerdict_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
      FourRosterVerdictSpec f := by
  obtain ⟨select,hSelect,hs⟩ := fourDistillationRoundAddress_polytime
  obtain ⟨lookup,hLookup,hl⟩ := unaryTupleLookup_polytime
  obtain ⟨nodeOrder,hNodeOrder,hn⟩ := fourTreeNodeOrder_polytime
  obtain ⟨kindData,hKindData,hk⟩ := preparationKindData_polytime
  obtain ⟨width,hWidth,hw⟩ := preparationResourceRows_polytime
  obtain ⟨orientation,hOrientation,ho⟩ := distillationOrientation_polytime
  obtain ⟨verify,hVerify,hv⟩ := PreparationTreeKind.nativeDistillationNodeFeedback_polytime
  choose field hField hF using (fun j : Fin 5 => tupField_polytime j)
  choose pair hPair hP using (fun j : Fin 2 => tupField_polytime j)
  choose common hCommon hC using (fun j : Fin 3 => tupField_polytime j)
  let selectInput (w : Str) := tup [field 0 w,field 1 w,field 2 w]
  have hSelectInput : PolyTimeComputable selectInput := by
    apply tuple_polytime [field 0,field 1,field 2]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl <;> exact hField _
  let address := select ∘ selectInput
  let job := pair 0 ∘ address
  let node := pair 1 ∘ address
  have hJob : PolyTimeComputable job := (hPair 0).comp (hSelect.comp hSelectInput)
  have hNode : PolyTimeComputable node := (hPair 1).comp (hSelect.comp hSelectInput)
  let index (w : Str) := lookup (tup [node w,nodeOrder (field 1 w)])
  have hIndex : PolyTimeComputable index := hLookup.comp (hNode.tup2 (hNodeOrder.comp (hField 1)))
  let kind (w : Str) := lookup (tup [job w,field 0 w])
  have hKind : PolyTimeComputable kind := hLookup.comp (hJob.tup2 (hField 0))
  let payload (j : Fin 2) := pair j ∘ field 4
  have hPayload (j : Fin 2) : PolyTimeComputable (payload j) := (hPair j).comp (hField 4)
  let chooseField (j : Fin 2) (w : Str) := lookup (tup [job w,payload j w])
  have hChoose (j : Fin 2) : PolyTimeComputable (chooseField j) := hLookup.comp (hJob.tup2 (hPayload j))
  let mode (w : Str) := kind w ++ chooseField 1 w
  have hMode : PolyTimeComputable mode := hKind.append (hChoose 1)
  let b (j : Fin 3) := common j ∘ field 3
  have hB (j : Fin 3) : PolyTimeComputable (b j) := (hCommon j).comp (hField 3)
  let blocks := common 0 ∘ kindData ∘ kind
  have hBlocks : PolyTimeComputable blocks := (hCommon 0).comp (hKindData.comp hKind)
  let geometry (w : Str) := tup [b 0 w,kind w]
  have hGeometry : PolyTimeComputable geometry := (hB 0).tup2 hKind
  let reply (w : Str) := tup [b 0 w,blocks w,b 1 w,b 2 w]
  have hReply : PolyTimeComputable reply := by
    apply tuple_polytime [b 0,blocks,b 1,b 2]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact hB 0
    · exact hBlocks
    · exact hB 1
    · exact hB 2
  let padInput (w : Str) := tup [width (geometry w),orientation (geometry w),index w,chooseField 0 w]
  have hPadInput : PolyTimeComputable padInput := by
    apply tuple_polytime [width ∘ geometry,orientation ∘ geometry,index,chooseField 0]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact hWidth.comp hGeometry
    · exact hOrientation.comp hGeometry
    · exact hIndex
    · exact hChoose 0
  let args (w : Str) := tup [mode w,reply w,padInput w]
  have hArgs : PolyTimeComputable args := by
    apply tuple_polytime [mode,reply,padInput]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hMode
    · exact hReply
    · exact hPadInput
  refine ⟨verify ∘ args,hVerify.comp hArgs,?_⟩
  intro jobs roster secrets depth v base ambient sourceRounds round plans keys j L i hLeaves π raw secret
    hRange hAt hSize hBank hSecret hKeys hSmall k n key updated
  let rosterCode := preparationJobsCode jobs
  let perm := wireList (List.ofFn (flatTrapPermutation π))
  let snapshot := tup [unary (7^v),perm,List.ofFn raw]
  let choices := tup [tup roster,tup (secrets.map fun b => [b])]
  let a : Fin 5 → Str := ![rosterCode,unary (4^depth),unary round,snapshot,choices]
  let w := tup (List.ofFn a)
  have hA (p : Fin 5) : field p w = a p := hF p a
  have hAddr : address w = tup [unary j.val,unary i.val] := by
    change select (tup [field 0 w,field 1 w,field 2 w]) = _
    rw [hA 0,hA 1,hA 2]
    have h := hs jobs depth round hRange
    change select (tup [preparationJobsCode jobs,unary (4^depth),unary round]) =
      tup [unary (fourDistillationRoundAddress jobs depth round).1,unary (fourDistillationRoundAddress jobs depth round).2] at h
    rw [hAt] at h
    exact h
  have hJob' : job w = unary j.val := (congrArg (pair 0) hAddr).trans (hP 0 ![unary j.val,unary i.val])
  have hNode' : node w = unary i.val := (congrArg (pair 1) hAddr).trans (hP 1 ![unary j.val,unary i.val])
  have hKind' : kind w = k.code := by
    change lookup (tup [job w,field 0 w]) = _
    rw [hJob',hA 0]
    change lookup (tup [unary j.val,tup (jobs.map PreparationTreeKind.code)]) = _
    rw [hl _ _ (by simpa only [List.length_map] using j.isLt),List.getElem_map]
    rfl
  have hPayload' (p : Fin 2) : payload p w = (![tup roster,tup (secrets.map fun b => [b])] : Fin 2 → Str) p :=
    (congrArg (pair p) (hA 4)).trans (hP p ![tup roster,tup (secrets.map fun b => [b])])
  have hBank' : chooseField 0 w = distillationKeyRecords (L.distillationBank keys) := by
    have hI : j.val < roster.length := hSize.symm ▸ j.isLt
    have he : roster[j.val] = distillationKeyRecords (L.distillationBank keys) :=
      (Option.some.inj ((List.getElem?_eq_getElem hI).symm.trans hBank)).trans (L.distillationBank_encode keys).symm
    change lookup (tup [job w,payload 0 w]) = _
    rw [hJob',show payload 0 w = tup roster from hPayload' 0,hl _ _ hI]
    exact he
  have hSecret' : chooseField 1 w = [secret] := by
    obtain ⟨hI,he⟩ := List.getElem?_eq_some_iff.mp hSecret
    change lookup (tup [job w,payload 1 w]) = _
    rw [hJob',show payload 1 w = tup (secrets.map fun b => [b]) from hPayload' 1,
      hl _ _ (by simpa only [List.length_map] using hI),List.getElem_map,he]
  have hMode' : mode w = k.code ++ [secret] := by
    change kind w ++ chooseField 1 w = _
    rw [hKind',hSecret']
  have hB' (p : Fin 3) : b p w = (![unary (7^v),perm,List.ofFn raw] : Fin 3 → Str) p :=
    (congrArg (common p) (hA 3)).trans (hC p ![unary (7^v),perm,List.ofFn raw])
  have hBlocks' : blocks w = unary k.logicalWires := by
    change common 0 (kindData (kind w)) = _
    rw [hKind',hk]
    exact hC 0 (fun p => unary (preparationKindData k p))
  have hReply' : reply w = tup [unary (7^v),unary k.logicalWires,perm,List.ofFn raw] := by
    change tup [b 0 w,blocks w,b 1 w,b 2 w] = _
    rw [hB' 0,hBlocks',hB' 1,hB' 2]
    rfl
  have hGeometry' : geometry w = tup [unary (7^v),k.code] := by
    change tup [b 0 w,kind w] = _
    rw [show b 0 w = unary (7^v) from hB' 0,hKind']
  have hIndex' : index w = input (fun q : Fin 4 => (n.childLeaf q).val) := by
    change lookup (tup [node w,nodeOrder (field 1 w)]) = _
    rw [hNode',hA 1,show a 1 = unary (4^depth) from rfl,hn,
      hl _ _ (by simpa only [List.length_map] using i.isLt),List.getElem_map]
    rfl
  have hPadInput' : padInput w = tup [unary (k.resourceRows v),tup (List.ofFn fun q => [k.distillationOrientation v q]),
      input (fun q : Fin 4 => (n.childLeaf q).val),distillationKeyRecords (L.distillationBank keys)] := by
    change tup [width (geometry w),orientation (geometry w),index w,chooseField 0 w] = _
    rw [hGeometry',hw,ho,hIndex',hBank']
  change verify (tup [mode w,reply w,padInput w]) = _
  rw [hMode',hReply',hPadInput']
  exact hv k n secret π raw (L.distillationBank keys)
    (by rw [L.distillationBank_length,hLeaves]) (L.distillationBank_enough keys hKeys) (L.distillationBank_digits keys hSmall)

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolFourDistillationReply


set_option autoImplicit false
set_option maxHeartbeats 2500000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity Distillation HonestSourceEval UnaryTupleArithmetic

def FourRosterReplySpec (verdict f : Str → Str) : Prop :=
  ∀ (jobs : List PreparationTreeKind) depth v round (roster : List Str) (perm : Str) (secrets : List Bool)
    (raw : Str) (j : Fin jobs.length),
    round < (fourPreparationJobIndices jobs).length*distillationRounds depth →
    (fourDistillationRoundAddress jobs depth round).1 = j.val →
    let context := tup [preparationJobsCode jobs,unary (4^depth),unary (7^v),tup roster,
      perm,tup (secrets.map fun b => [b])]
    let width := 3*jobs[j].resourceRows v
    f (tup [context,unary round,raw]) =
      if width ≤ raw.length then
        verdict (tup [preparationJobsCode jobs,unary (4^depth),unary round,
          tup [unary (7^v),perm,raw.take width],tup [tup roster,tup (secrets.map fun b => [b])]])
      else [false]

/-- Evaluate the checked physical record at one scheduled node. The
report prefix has the actual width of that node's measurement, even if
the shared honest interpreter uses more report slots. -/
theorem fourDistillationReply_polytime {verdict : Str → Str} (hVerdict : PolyTimeComputable verdict) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      FourRosterReplySpec verdict f := by
  obtain ⟨select,hSelect,hs⟩ := fourDistillationRoundAddress_polytime
  obtain ⟨lookup,hLookup,hl⟩ := unaryTupleLookup_polytime
  obtain ⟨resource,hResource,hr⟩ := preparationResourceRows_polytime
  obtain ⟨triple,hTriple,ht⟩ := mul (constant 3) (argument (0 : Fin 1))
  obtain ⟨slice,hSlice,hc⟩ := rawBitSlice_polytime
  obtain ⟨enough,hEnough,he⟩ := ifLt (argument (0 : Fin 2)) (argument 1) (constant 0) (constant 1)
  choose field hField hF using (fun i : Fin 3 => tupField_polytime i)
  choose ctx hCtx hC using (fun i : Fin 6 => tupField_polytime i)
  obtain ⟨first,hFirst,hf⟩ := tupField_polytime (0 : Fin 2)
  let col (i : Fin 6) := ctx i ∘ field 0
  have hCol (i : Fin 6) : PolyTimeComputable (col i) := (hCtx i).comp (hField 0)
  let selectInput (w : Str) := tup [col 0 w,col 1 w,field 1 w]
  have hSI : PolyTimeComputable selectInput := by
    apply tuple_polytime [col 0,col 1,field 1]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hCol 0
    · exact hCol 1
    · exact hField 1
  let job := first ∘ select ∘ selectInput
  have hJob : PolyTimeComputable job := hFirst.comp (hSelect.comp hSI)
  let kind (w : Str) := lookup (tup [job w,col 0 w])
  have hKind : PolyTimeComputable kind := hLookup.comp (hJob.tup2 (hCol 0))
  let size (w : Str) := triple (selfDelim (resource (tup [col 2 w,kind w])))
  have hSize : PolyTimeComputable size := hTriple.comp (StringTransducers.selfDelim_polytime.comp
    (hResource.comp ((hCol 2).tup2 hKind)))
  let zero := StringTransducers.rewriteBits [] [] (fun _ => [])
  have hZero : PolyTimeComputable zero := StringTransducers.rewriteBits_polytime ..
  let reject := StringTransducers.rewriteBits [false] [] (fun _ => [])
  have hReject : PolyTimeComputable reject := StringTransducers.rewriteBits_polytime ..
  let trim (w : Str) := slice (tup [field 2 w,zero w,size w])
  have hTrim : PolyTimeComputable trim := by
    apply hSlice.comp
    apply tuple_polytime [field 2,zero,size]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hField 2
    · exact hZero
    · exact hSize
  let header (w : Str) := tup [col 2 w,col 4 w,trim w]
  have hHeader : PolyTimeComputable header := by
    apply tuple_polytime [col 2,col 4,trim]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hCol 2
    · exact hCol 4
    · exact hTrim
  let data (w : Str) := tup [col 3 w,col 5 w]
  have hData : PolyTimeComputable data := (hCol 3).tup2 (hCol 5)
  let args (w : Str) := tup [col 0 w,col 1 w,field 1 w,header w,data w]
  have hArgs : PolyTimeComputable args := by
    apply tuple_polytime [col 0,col 1,field 1,header,data]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact hCol 0
    · exact hCol 1
    · exact hField 1
    · exact hHeader
    · exact hData
  let allow (w : Str) := enough (tup [unary (field 2 w).length,size w])
  have hAllow : PolyTimeComputable allow := hEnough.comp ((unaryLength_polytime.comp (hField 2)).tup2 hSize)
  refine ⟨fun w => lookup (tup [allow w,tup [reject w,verdict (args w)]]),
    hLookup.comp (hAllow.tup2 (hReject.tup2 (hVerdict.comp hArgs))),?_⟩
  intro jobs depth v round roster perm secrets raw j hRange hAddr context width
  let c : Fin 6 → Str := ![preparationJobsCode jobs,unary (4^depth),unary (7^v),tup roster,
    perm,tup (secrets.map fun b => [b])]
  let a : Fin 3 → Str := ![context,unary round,raw]
  let w := tup (List.ofFn a)
  let k := jobs[j]
  have h0 : field 0 w = context := hF 0 a
  have h1 : field 1 w = unary round := hF 1 a
  have h2 : field 2 w = raw := hF 2 a
  have hAt (i : Fin 6) : col i w = c i := (congrArg (ctx i) h0).trans (hC i c)
  have hJob' : job w = unary j.val := by
    change first (select (tup [col 0 w,col 1 w,field 1 w])) = _
    rw [show col 0 w = preparationJobsCode jobs from hAt 0,show col 1 w = unary (4^depth) from hAt 1,h1]
    have h := hs jobs depth round hRange
    rw [h]
    let a := fourDistillationRoundAddress jobs depth round
    exact (hf ![unary a.1,unary a.2]).trans (congrArg unary hAddr)
  have hKind' : kind w = k.code := by
    change lookup (tup [job w,col 0 w]) = _
    rw [hJob',hAt 0]
    change lookup (tup [unary j.val,tup (jobs.map PreparationTreeKind.code)]) = _
    rw [hl _ _ (by simpa only [List.length_map] using j.isLt),List.getElem_map]
    rfl
  have hSize' : size w = unary width := by
    change triple (selfDelim (resource (tup [col 2 w,kind w]))) = _
    rw [show col 2 w = unary (7^v) from hAt 2,hKind',hr]
    have hIn : input (![k.resourceRows v] : Fin 1 → ℕ) = selfDelim (unary (k.resourceRows v)) := by simp [input,tup]
    rw [← hIn]
    exact ht ![k.resourceRows v]
  have he1 : allow w = unary (if raw.length < width then 0 else 1) := by
    change enough (tup [unary (field 2 w).length,size w]) = _
    rw [h2,hSize']
    exact he ![raw.length,width]
  have hByte : w.flatMap (fun _ => ([] : Str)) = [] := List.flatMap_eq_nil_iff.mpr (fun _ _ => rfl)
  have hReject' : reject w = [false] := by
    simp only [reject,StringTransducers.rewriteBits,hByte,List.append_nil]
  change lookup (tup [allow w,tup [reject w,verdict (args w)]]) = _
  rw [he1,hReject']
  by_cases hEnough : width ≤ raw.length
  · rw [if_pos hEnough,if_neg (Nat.not_lt_of_ge hEnough),hl _ _ (by simp)]
    have hTrim' : trim w = raw.take width := by
      change slice (tup [field 2 w,zero w,size w]) = _
      have hz : zero w = unary 0 := by
        simp only [zero,StringTransducers.rewriteBits,hByte,List.append_nil,unary,List.replicate_zero]
      rw [h2,hz,hSize',hc _ _ _ (by omega),List.drop_zero]
    change verdict (tup [col 0 w,col 1 w,field 1 w,tup [col 2 w,col 4 w,trim w],tup [col 3 w,col 5 w]]) = _
    rw [hAt 0,hAt 1,h1,hAt 2,hAt 4,hTrim',hAt 3,hAt 5]
    rfl
  · rw [if_neg hEnough,if_pos (Nat.lt_of_not_ge hEnough),hl _ _ (by simp)]
    rfl

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolFourDistillationCallbacks


set_option autoImplicit false
set_option maxHeartbeats 2600000

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic

def FourRosterSendSpec (context bounds command f : Str → Str) : Prop :=
  ∀ (V : ClassicalVerifier) (x tape : Str) (tr : List (Str × Str)) (round depth v ambient gates reports : ℕ)
    (jobs : List PreparationTreeKind) (roster : List Str) (perm order : Str),
    let view := V.view x tape tr
    context view = tup [preparationJobsCode jobs,unary (4^depth),unary (7^v),tup roster,perm,order] →
    bounds x = tup [unary ambient,unary gates,unary reports] →
    f (tup [view,unary round]) =
      command (tup [preparationJobsCode jobs,unary (4^depth),unary round,unary (7^v),unary ambient,
        unary gates,unary reports,tup roster])

/-- Dispatch a command from the original clipped view and the current
local round. The private permutation and endpoint order remain in the
controller's context, and the public compiler gets the selected wires. -/
theorem fourDistillationSendFromView_polytime {context bounds command : Str → Str}
    (hContext : PolyTimeComputable context) (hBounds : PolyTimeComputable bounds)
    (hCommand : PolyTimeComputable command) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      FourRosterSendSpec context bounds command f := by
  choose pair hPair hP using (fun j : Fin 2 => tupField_polytime j)
  choose field hField hF using (fun j : Fin 6 => tupField_polytime j)
  choose number hNumber hN using (fun j : Fin 3 => tupField_polytime j)
  let data (j : Fin 6) := field j ∘ context ∘ pair 0
  have hData (j : Fin 6) : PolyTimeComputable (data j) := (hField j).comp (hContext.comp (hPair 0))
  let limits := bounds ∘ number 0 ∘ pair 0
  have hLimits : PolyTimeComputable limits := hBounds.comp ((hNumber 0).comp (hPair 0))
  let bound (j : Fin 3) := number j ∘ limits
  have hBound (j : Fin 3) : PolyTimeComputable (bound j) := (hNumber j).comp hLimits
  let fs := [data 0,data 1,pair 1,data 2,bound 0,bound 1,bound 2,data 3]
  refine ⟨fun w => command (tup (fs.map fun f => f w)),hCommand.comp (tuple_polytime fs ?_),?_⟩
  · intro f hf
    simp only [fs,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hData 0
    · exact hData 1
    · exact hPair 1
    · exact hData 2
    · exact hBound 0
    · exact hBound 1
    · exact hBound 2
    · exact hData 3
  intro V x tape tr r depth v ambient gates reports jobs roster perm order view hCtx hLimits'
  let w := tup [view,unary r]
  let a : Fin 6 → Str := ![preparationJobsCode jobs,unary (4^depth),unary (7^v),tup roster,perm,order]
  let lim : Fin 3 → Str := ![unary ambient,unary gates,unary reports]
  let trans := tup (tr.flatMap fun row => [row.1.take (V.msgBound x),row.2.take (V.msgBound x)])
  have h0 : pair 0 w = view := hP 0 ![view,unary r]
  have h1 : pair 1 w = unary r := hP 1 ![view,unary r]
  have hD (j : Fin 6) : data j w = a j := by
    change field j (context (pair 0 w)) = _
    rw [h0,hCtx]
    exact hF j a
  have hCap : limits w = tup (List.ofFn lim) := by
    change bounds (number 0 (pair 0 w)) = _
    rw [h0,show number 0 view = x from hN 0 ![x,tape,trans]]
    exact hLimits'
  have hB (j : Fin 3) : bound j w = lim j := (congrArg (number j) hCap).trans (hN j lim)
  change command (tup [data 0 w,data 1 w,pair 1 w,data 2 w,bound 0 w,bound 1 w,bound 2 w,data 3 w]) = _
  rw [hD 0,hD 1,h1,hD 2,hB 0,hB 1,hB 2,hD 3]
  rfl

def FourRosterCheckSpec (context reply f : Str → Str) (start : Str → ℕ) : Prop :=
  ∀ (V : ClassicalVerifier) (x tape : Str) (tr : List (Str × Str)) (round : ℕ)
    (hIndex : start x+round < tr.length),
    let view := V.view x tape tr
    f (tup [view,unary round]) =
      reply (tup [context view,unary round,(tr[start x+round]'hIndex).2.take (V.msgBound x)])

/-- The verifier reads the original clipped reply at the absolute suffix
round and passes it to the native authenticated report check. -/
theorem fourDistillationCheckFromView_polytime {context reply : Str → Str} {start : Str → ℕ}
    (hContext : PolyTimeComputable context) (hReply : PolyTimeComputable reply)
    (hStart : PolyTimeComputable (fun x => unary (start x))) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      FourRosterCheckSpec context reply f start := by
  obtain ⟨raw,hRaw,hr⟩ := verifierClippedReply_polytime
  choose pair hPair hP using (fun j : Fin 2 => tupField_polytime j)
  obtain ⟨common,hCommon,hc⟩ := tupField_polytime (0 : Fin 3)
  let first (w : Str) := unary (start (common (pair 0 w)))
  have hFirst : PolyTimeComputable first := hStart.comp (hCommon.comp (hPair 0))
  let absolute (w : Str) := first w ++ pair 1 w
  have hAbsolute : PolyTimeComputable absolute := hFirst.append (hPair 1)
  let answer (w : Str) := raw (tup [pair 0 w,absolute w])
  have hAnswer : PolyTimeComputable answer := hRaw.comp ((hPair 0).tup2 hAbsolute)
  let fs := [context ∘ pair 0,pair 1,answer]
  refine ⟨fun w => reply (tup (fs.map fun f => f w)),hReply.comp (tuple_polytime fs ?_),?_⟩
  · intro f hf
    simp only [fs,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hContext.comp (hPair 0)
    · exact hPair 1
    · exact hAnswer
  intro V x tape tr round hIndex view
  let w := tup [view,unary round]
  let trans := tup (tr.flatMap fun row => [row.1.take (V.msgBound x),row.2.take (V.msgBound x)])
  have h0 : pair 0 w = view := hP 0 ![view,unary round]
  have h1 : pair 1 w = unary round := hP 1 ![view,unary round]
  have hAbsolute' : absolute w = unary (start x+round) := by
    change unary (start (common (pair 0 w))) ++ pair 1 w = _
    rw [h0,h1,show common view = x from hc ![x,tape,trans]]
    exact (List.replicate_add (start x) round true).symm
  have hAnswer' : answer w = tr[start x+round].2.take (V.msgBound x) := by
    change raw (tup [pair 0 w,absolute w]) = _
    rw [h0,hAbsolute']
    exact hr V x tape tr ⟨start x+round,hIndex⟩
  change reply (tup [context (pair 0 w),pair 1 w,answer w]) = _
  rw [h0,h1,hAnswer']

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolFourDistillationSizes


set_option autoImplicit false
set_option maxHeartbeats 2100000

namespace QSampVerif

open QAlgorithms.Complexity NativeEvalProgram HonestSourceEval UnaryTupleArithmetic

def protocolFourGateSlots (lam : ℕ) (C : TargetCircuit) : ℕ :=
  195*(3*7^Nat.clog 3 ((protocolScale lam C.encode.length)^3))

def protocolFourReportSlots (lam : ℕ) (C : TargetCircuit) : ℕ :=
  3*32*(3*7^Nat.clog 3 ((protocolScale lam C.encode.length)^3))

/-- The widest four-ary bundle is the 32-endpoint gadget. The shared
capacity also covers the 195 gate groups of the CCZ syndrome round. -/
theorem protocolFourSlots_fit (lam : ℕ) (C : TargetCircuit) (k : PreparationTreeKind) :
    let v := Nat.clog 3 ((protocolScale lam C.encode.length)^3)
    6*k.resourceRows v ≤ protocolFourGateSlots lam C ∧ 3*k.resourceRows v ≤ protocolFourReportSlots lam C := by
  intro v
  have h : k.logicalWires ≤ 32 := by cases k <;> decide
  have hw : k.resourceRows v ≤ 32*(3*7^v) := Nat.mul_le_mul_right _ h
  constructor
  · change 6*k.resourceRows v ≤ 195*(3*7^v)
    calc
      6*k.resourceRows v ≤ 6*(32*(3*7^v)) := Nat.mul_le_mul_left _ hw
      _ = (6*32)*(3*7^v) := (Nat.mul_assoc ..).symm
      _ ≤ _ := Nat.mul_le_mul_right _ (by decide)
  · change 3*k.resourceRows v ≤ 3*32*(3*7^v)
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ hw

attribute [local irreducible] protocolScale

/-- Serialize the public core, gate slots, report slots and number of
rounds in the input format of the shared Eval bounds compiler. -/
theorem protocolFourDistillationSizes_polytime (core : ℕ → TargetCircuit → ℕ)
    {width : Str → Str} (hWidth : PolyTimeComputable width)
    (hCore : ∀ lam C, width (commonInput lam C) = unary (core lam C)) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ lam C, f (commonInput lam C) = input (![core lam C,protocolFourGateSlots lam C,
        protocolFourReportSlots lam C,protocolFourDistillationRounds lam C] : Fin 4 → ℕ) := by
  obtain ⟨header,hHeader,hb⟩ := protocolPreparationTapeHeader_polytime
  obtain ⟨block,hBlock,hc⟩ := tupField_polytime (0 : Fin 4)
  obtain ⟨rounds,hRounds,hr⟩ := protocolFourDistillationRounds_polytime
  obtain ⟨gates,hGates,hg⟩ := mul (constant 195) (mul (constant 3) (argument (0 : Fin 1)))
  obtain ⟨reports,hReports,hs⟩ := mul (constant (3*32)) (mul (constant 3) (argument (0 : Fin 1)))
  let b := selfDelim ∘ block ∘ header
  have hB : PolyTimeComputable b := StringTransducers.selfDelim_polytime.comp (hBlock.comp hHeader)
  let fs := [width,gates ∘ b,reports ∘ b,rounds]
  refine ⟨fun w => tup (fs.map fun f => f w),tuple_polytime fs ?_,?_⟩
  · intro f hf
    simp only [fs,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact hWidth
    · exact hGates.comp hB
    · exact hReports.comp hB
    · exact hRounds
  intro lam C
  let x := commonInput lam C
  let μ := protocolScale lam C.encode.length
  let v := Nat.clog 3 (μ^3)
  let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
  let bits := HNTest.NativeMeasurement.protocolCoinPrecision μ
  have hBlock' : block (preparationTapeHeader μ) = unary (7^v) :=
    hc ![unary (7^v),unary bits,unary (4^depth),unary (14^depth)]
  have hIn : input (![7^v] : Fin 1 → ℕ) = selfDelim (unary (7^v)) := by simp [input,tup]
  have hB' : b x = input (![7^v] : Fin 1 → ℕ) := by
    change selfDelim (block (header x)) = _
    have he : header x = preparationTapeHeader μ := hb lam C
    rw [he,hBlock',hIn]
  change tup [width x,gates (b x),reports (b x),rounds x] = _
  rw [hCore,hB',hg,hs,hr]
  rfl

/-- The verifier's extra message capacity covers the real-copy reveal,
the literal framed Eval command and the full padded reply word. -/
theorem protocolFourDistillationSuffixCap_polytime (core : ℕ → TargetCircuit → ℕ)
    {width : Str → Str} (hWidth : PolyTimeComputable width)
    (hCore : ∀ lam C, width (commonInput lam C) = unary (core lam C)) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ lam C, f (commonInput lam C) =
        unary (protocolPreparationRevealCap lam C+
          sharedEvalInputSize (core lam C) (protocolFourGateSlots lam C) (protocolFourReportSlots lam C)+
          protocolFourReportSlots lam C) := by
  obtain ⟨sizes,hSizes,hs⟩ := protocolFourDistillationSizes_polytime core hWidth hCore
  obtain ⟨reveal,hReveal,hr⟩ := protocolPreparationRevealCap_polytime
  let n := argument (0 : Fin 4)
  let gates := argument (1 : Fin 4)
  let reports := argument (2 : Fin 4)
  let bank := add (mul gates (add (constant 5) (add n n))) (mul reports n)
  obtain ⟨suffix,hSuffix,hf⟩ := add (add (mul (constant 2) bank) (constant 2)) reports
  refine ⟨fun w => reveal w ++ suffix (sizes w),hReveal.append (hSuffix.comp hSizes),?_⟩
  intro lam C
  change reveal (commonInput lam C) ++ suffix (sizes (commonInput lam C)) = _
  rw [hr,hs,hf]
  change unary (protocolPreparationRevealCap lam C) ++
    unary (sharedEvalInputSize (core lam C) (protocolFourGateSlots lam C) (protocolFourReportSlots lam C)+
      protocolFourReportSlots lam C) = _
  let a := protocolPreparationRevealCap lam C
  let b := sharedEvalInputSize (core lam C) (protocolFourGateSlots lam C) (protocolFourReportSlots lam C)
  let c := protocolFourReportSlots lam C
  have hSum : unary a ++ unary (b+c) = unary (a+(b+c)) := (List.replicate_add a (b+c) true).symm
  change unary a ++ unary (b+c) = unary (a+b+c)
  rw [hSum,Nat.add_assoc]

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolFourRosterFactor


set_option autoImplicit false
set_option maxHeartbeats 1950000
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity PauliBinary Distillation MBQCCopyOutputMarginal
open scoped Classical Matrix

noncomputable section

/-- An ordered, pure resource marginal gives the exact physical forest
input on the original addressed jobs, with an arbitrary factor on all
other wires. The only reindexing is the verified order of the same
selected leaves and within-leaf coordinates. -/
theorem resourceRoster_factor_of_marginal {J : Type} [Fintype J] {copies width : J → ℕ}
    {K active ambient : ℕ} (leaf : Fin K ≃ (j : J) × Fin (copies j))
    (suborder : Fin active ≃ (l : Fin K) × Fin (width (leaf l).1))
    (out : Fin active ↪ Fin ambient) (place : (Σ j, Fin (copies j) × Fin (width j)) ↪ Fin ambient)
    (hPlace : ∀ l q, out (suborder.symm ⟨l,q⟩) = place ⟨(leaf l).1,((leaf l).2,q)⟩)
    (columns : ∀ j, Fin (copies j) → (Fin (width j) → ZMod 2) → ℂ)
    (hColumns : ∀ j l, vectorWeight (columns j l) = 1)
    (ψ : QState ambient) (w : ℂ) :
    let cipher (l : Fin K) : QState (width (leaf l).1) :=
      columns (leaf l).1 (leaf l).2 ∘ (bitsEquiv _).symm
    let ket := outputProduct suborder cipher
    referenceMarginal out (Matrix.vecMulVec ψ (star ψ)) = w • Matrix.vecMulVec ket (star ket) →
    ∃ ref : ({i : Fin ambient // i ∉ Set.range place} → Bool) → ℂ,
      ∀ x : Qubits ambient,
        ψ x = (∏ j, ∏ l, columns j l ((bitsEquiv (width j)).symm (fun q => x (place ⟨j,(l,q)⟩)))) *
          ref (fun i => x i.val) := by
  intro cipher ket hMarginal
  have hNorm (l : Fin K) : bornWeight (cipher l) = 1 :=
    (Equiv.sum_comp (bitsEquiv (width (leaf l).1)).symm (fun u => ‖columns (leaf l).1 (leaf l).2 u‖ ^ 2)).trans
      (hColumns (leaf l).1 (leaf l).2)
  have hKetNorm : bornWeight ket = 1 := outputProduct_normalized suborder cipher hNorm
  have hKet : ∃ u, ket u ≠ 0 := by
    by_contra! h
    simp [bornWeight,h] at hKetNorm
  obtain ⟨ref,hFactor⟩ := referenceMarginal_rankOne_factor out ψ ket w hKet hMarginal
  have hRange : Set.range out = Set.range place := by
    ext i
    constructor
    · rintro ⟨u,rfl⟩
      obtain ⟨⟨l,q⟩,rfl⟩ := suborder.symm.surjective u
      exact ⟨⟨(leaf l).1,((leaf l).2,q)⟩,(hPlace l q).symm⟩
    · rintro ⟨⟨j,l,q⟩,rfl⟩
      have h (u : (j : J) × Fin (copies j)) (lift : Fin (width u.1)) :
          place ⟨u.1,(u.2,lift)⟩ ∈ Set.range out := by
        obtain ⟨a,rfl⟩ := leaf.surjective u
        exact ⟨suborder.symm ⟨a,lift⟩,hPlace a lift⟩
      exact h ⟨j,l⟩ q
  let C := wireSubsetBasisEquiv out
  let ref' (s : {i : Fin ambient // i ∉ Set.range place} → Bool) :=
    ref (fun q => s ⟨q.val,hRange ▸ q.property⟩)
  refine ⟨ref',fun x => ?_⟩
  have hC (l : Fin K) : outputBasis suborder (C x).1 l = fun q => x (place ⟨(leaf l).1,((leaf l).2,q)⟩) := by
    funext q
    change x (out (suborder.symm ⟨l,q⟩)) = _
    rw [hPlace]
  have hProduct : ket (C x).1 =
      ∏ j, ∏ l, columns j l ((bitsEquiv (width j)).symm (fun q => x (place ⟨j,(l,q)⟩))) := by
    unfold ket outputProduct
    simp only [hC,cipher,Function.comp_apply]
    rw [Equiv.prod_comp leaf (fun a : (j : J) × Fin (copies j) =>
      columns a.1 a.2 ((bitsEquiv (width a.1)).symm (fun q => x (place ⟨a.1,(a.2,q)⟩))))]
    rw [Fintype.prod_sigma]
  exact (hFactor x).trans (congrArg (fun z : ℂ => z * ref (C x).2) hProduct)

end

end QSampVerif.HNTest.NativeMeasurement

end


