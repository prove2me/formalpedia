-- Prove2me | Definitions.hex_2a.hex_73.Def_CVQC_QuantumCircuits_adf97e4abc
-- name    : CVQC_QuantumCircuits_adf97e4abc
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T16:36:35.811461+00:00
-- url     : https://prove2.me/theorems/2a73a6e7-5ec6-51b6-87b6-9e9723a1ec2b
-- title:
--   Distillation Feedback
-- statement:
--   - **Distillation Feedback.** An authenticated measured register, retaining the physical raw report, the basis and the shifted key tracked by the verifier.
--   - **Distillation Node Pads.** The two first child addresses differ by the common subtree width.
--   - **Distillation Report Assembly.** Assemble the strict trap request for one consumed physical block. The report interval is copy-major and the updated pad interval uses the same logical block of that measured copy's original aligned columns.
--   - **Distillation Physical Report.** A logical block has one public direction for every physical coordinate.
--
--   The corresponding formal source files are [Lem_QSampVerif_NativeDistillationFeedback](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeDistillationFeedback.lean), [Lem_QSampVerif_NativeDistillationNodePads](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeDistillationNodePads.lean), [Lem_QSampVerif_NativeDistillationReportAssembly](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeDistillationReportAssembly.lean), [Lem_QSampVerif_NativeDistillationPhysicalReport](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeDistillationPhysicalReport.lean), [Lem_QSampVerif_NativePacketReportRequest](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativePacketReportRequest.lean), [Lem_QSampVerif_NativeAuthenticatedReplyGuard](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeAuthenticatedReplyGuard.lean), [Lem_QSampVerif_NativePacketPadStore](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativePacketPadStore.lean), [Lem_QSampVerif_NativeAuthenticatedBellReply](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeAuthenticatedBellReply.lean), [Lem_QSampVerif_NativeLogicalFrame](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeLogicalFrame.lean), [Lem_QSampVerif_NativeAuthenticatedHadamardReply](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeAuthenticatedHadamardReply.lean), [Lem_QSampVerif_NativeControlledCNOTFrame](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeControlledCNOTFrame.lean), [Lem_QSampVerif_NativeControlledCNOTReply](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeControlledCNOTReply.lean), [Lem_QSampVerif_NativeDistillationPhysicalFeedback](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeDistillationPhysicalFeedback.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeDistillationFeedback.lean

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

import Definitions.hex_62.hex_17.Def_CVQC_QuantumCircuits_6d59aec5c0
import Definitions.hex_7f.hex_83.Def_CVQC_Authentication_838a0334e1
import Definitions.hex_4d.hex_5e.Def_CVQC_Cryptography_6de5d7a4e9
import Definitions.hex_fa.hex_0c.Def_CVQC_CCZ_12d64a49da
import Definitions.hex_f6.hex_74.Def_CVQC_QuantumCircuits_f53b2eb1b3
import Definitions.hex_e5.hex_df.Def_CVQC_StatePreparation_fc0af10d2e
import Definitions.hex_1d.hex_69.Def_CVQC_QuantumCircuits_f7c50dca3e
import Definitions.hex_fb.hex_b1.Def_CVQC_QuantumCircuits_4cdd1a595e
import Definitions.hex_60.hex_31.Def_CVQC_QuantumCircuits_0d10a08110
import Definitions.hex_52.hex_79.Def_CVQC_CCZ_ad479dd2fc


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeDistillationFeedback


set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace QSampVerif.Distillation

open QAlgorithms QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic TrapCode PauliBinary

/-- An authenticated measured register, retaining the physical raw
report, the basis and the shifted key tracked by the verifier. -/
structure DistillationReportInput (v : ℕ) where
  basis : MeasurementBasis
  pad : Pad (Positions v)
  raw : Report v

private def DistillationReportInput.cvqcPrivate1_code {v : ℕ} (π : Equiv.Perm (Positions v)) (r : DistillationReportInput v) : Str :=
  nativeTrapReadoutRequest v r.basis π r.pad r.raw

private noncomputable def DistillationReportInput.cvqcPrivate1_decode {v : ℕ} (π : Equiv.Perm (Positions v)) (r : DistillationReportInput v) : Option Bool :=
  r.basis.decode v π r.pad r.raw

private theorem cvqcPrivate1_reportFixedWidth_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ o : Option Bool, f (encOptBool o) = fixedOptionWord o := by
  obtain ⟨f,hf,h⟩ := FiniteStateReadout.bounded_polytime 2 (fun w => [w.getD 0 false,w.getD 1 false])
  refine ⟨f,hf,?_⟩
  intro o
  rw [h _ (by cases o <;> simp [encOptBool])]
  cases o <;> rfl

private theorem cvqcPrivate1_checkedReports_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {v : ℕ} (π : Equiv.Perm (Positions v)) (rs : List (DistillationReportInput v)),
      f (tup (rs.map (DistillationReportInput.cvqcPrivate1_code π))) =
        (rs.map (DistillationReportInput.cvqcPrivate1_decode π)).flatMap fixedOptionWord := by
  obtain ⟨read,hRead,hr⟩ := nativeTrapReportFromPermutation_polytime
  obtain ⟨fixed,hFixed,h⟩ := cvqcPrivate1_reportFixedWidth_polytime
  obtain ⟨f,hf,he⟩ := StackMachineComposition.TupleMap.map_polytime (hFixed.comp hRead)
  refine ⟨f,hf,?_⟩
  intro v π rs
  rw [he,List.flatMap_map,List.flatMap_map]
  apply List.flatMap_congr
  intro r _
  change fixed (read (nativeTrapReadoutRequest v r.basis π r.pad r.raw)) = _
  rw [hr,h]
  rfl

/-- The original three one-block readouts, with their independent keys
and the public basis label of each discarded copy. -/
def singleDistillationReadRequest {v : ℕ} (π : Equiv.Perm (Positions v)) (r : Fin 3 → DistillationReportInput v) : Str :=
  tup [[false],tup ((List.ofFn r).map (DistillationReportInput.cvqcPrivate1_code π))]

/-- The six original reports of a pair are kept in measured-copy order. -/
def pairDistillationReadRequest {v : ℕ} (π : Equiv.Perm (Positions v))
    (r : Fin 3 → Fin 2 → DistillationReportInput v) : Str :=
  tup [[true],tup ((List.ofFn fun i : Fin (3*2) => r (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2).map
    (DistillationReportInput.cvqcPrivate1_code π))]

open Classical in
/-- The physical feedback check for one four-to-one node. Every
individual report is unpadded, unpermuted and authenticated before the
logical correction supports are tested. -/
theorem nativeDistillationFeedback_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    (∀ {v : ℕ} (π : Equiv.Perm (Positions v)) (r : Fin 3 → DistillationReportInput v),
      f (singleDistillationReadRequest π r) = [decide (acceptSingleDistillation (fun i => (r i).cvqcPrivate1_decode π))]) ∧
    (∀ {v : ℕ} (π : Equiv.Perm (Positions v)) (r : Fin 3 → Fin 2 → DistillationReportInput v),
      f (pairDistillationReadRequest π r) = [decide (acceptPairDistillation (fun i q => (r i q).cvqcPrivate1_decode π))]) := by
  obtain ⟨report,hReport,hr⟩ := cvqcPrivate1_checkedReports_polytime
  obtain ⟨support,hSupport,hs,hp⟩ := distillationSupport_polytime
  choose field hField hF using (fun i : Fin 2 => tupField_polytime i)
  refine ⟨fun w => support (field 0 w ++ report (field 1 w)),hSupport.comp ((hField 0).append (hReport.comp (hField 1))),?_,?_⟩
  · intro v π r
    let records := tup ((List.ofFn r).map (DistillationReportInput.cvqcPrivate1_code π))
    let w := tup [[false],records]
    change support (field 0 w ++ report (field 1 w)) = _
    rw [show field 0 w = [false] from hF 0 ![[false],records],show field 1 w = records from hF 1 ![[false],records]]
    change support ([false] ++ report (tup ((List.ofFn r).map (DistillationReportInput.cvqcPrivate1_code π)))) = _
    rw [hr,List.map_ofFn]
    exact hs (fun i => (r i).cvqcPrivate1_decode π)
  · intro v π r
    let rows := List.ofFn fun i : Fin (3*2) => r (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2
    let records := tup (rows.map (DistillationReportInput.cvqcPrivate1_code π))
    let w := tup [[true],records]
    change support (field 0 w ++ report (field 1 w)) = _
    rw [show field 0 w = [true] from hF 0 ![[true],records],show field 1 w = records from hF 1 ![[true],records]]
    change support ([true] ++ report (tup (rows.map (DistillationReportInput.cvqcPrivate1_code π)))) = _
    rw [hr]
    dsimp only [rows]
    rw [List.map_ofFn]
    exact hp (fun i q => (r i q).cvqcPrivate1_decode π)

end QSampVerif.Distillation

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeDistillationNodePads


set_option autoImplicit false
set_option maxHeartbeats 2100000

namespace QSampVerif.Distillation

open QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic

/-- The two first child addresses differ by the common subtree width. -/
theorem FourTreeNode.childLeaf_stride {depth : ℕ} (node : FourTreeNode depth) :
    (node.childLeaf 1).val-(node.childLeaf 0).val = 4^node.1.val := by
  change node.2.val*4^(node.1.val+1)+1*4^node.1.val-(node.2.val*4^(node.1.val+1)+0*4^node.1.val) = _
  simp

/-- Each child subtree fills exactly its interval in the original bank. -/
theorem FourTreeNode.childLeaf_interval {depth : ℕ} (node : FourTreeNode depth) (j : Fin 4) :
    (node.childLeaf j).val+4^node.1.val ≤ 4^depth := by
  change node.2.val*4^(node.1.val+1)+j.val*4^node.1.val+4^node.1.val ≤ 4^depth
  have h0 : (j.val+1)*4^node.1.val ≤ 4^(node.1.val+1) := by
    rw [pow_succ']
    exact Nat.mul_le_mul_right _ j.isLt
  have hn : (node.2.val+1)*4^(node.1.val+1) ≤ 4^depth := by
    have h := Nat.mul_le_mul_right (4^(node.1.val+1)) node.2.isLt
    rwa [← pow_add,Nat.sub_add_cancel node.1.isLt] at h
  rw [Nat.succ_mul] at h0 hn
  omega

private def cvqcPrivate2_packPadColumn (row : Str) : Str :=
  row.getD 0 false :: ((List.ofFn fun j : Fin 4 => row.getD (1+2*j.val) false) ++
    List.ofFn fun j : Fin 4 => row.getD (2+2*j.val) false)

private theorem cvqcPrivate2_packPadColumn_eq (b : Bool) (x z : Fin 4 → ZMod 2) :
    cvqcPrivate2_packPadColumn (b :: (List.ofFn fun j => [decide (x j = 1),decide (z j = 1)]).flatten) =
      distillationPadColumn b x z := by
  unfold cvqcPrivate2_packPadColumn distillationPadColumn wordStr
  congr 1

private theorem cvqcPrivate2_nodePadColumn_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {depth n : ℕ} (node : FourTreeNode depth) (pattern : Fin n → Bool) (bank : List (Str × List Str)) (i : Fin n),
      4^depth ≤ bank.length →
      (∀ leaf ∈ bank, n ≤ leaf.2.length) →
      (∀ leaf ∈ bank, ∀ w ∈ leaf.2, w.length ≤ 2) →
      let key := node.replayedKeys pattern (terminalDistillationLeaves bank)
      f (tup [input (fun j : Fin 4 => (node.childLeaf j).val),unary i.val,distillationKeyRecords bank,[pattern i]]) =
        distillationPadColumn (pattern i) (fun j => (key j).1 i) (fun j => (key j).2 i) := by
  obtain ⟨read,hRead,hr⟩ := nativeDistillationReplayKeyColumn_polytime
  obtain ⟨diff,hDiff,hd⟩ := sub (argument (0 : Fin 2)) (argument 1)
  obtain ⟨pack,hPack,hp⟩ := FiniteStateReadout.bounded_polytime 9 cvqcPrivate2_packPadColumn
  choose field hField hF using (fun j : Fin 4 => tupField_polytime j)
  let address (j : Fin 4) := field j ∘ field 0
  have hAddr (j : Fin 4) : PolyTimeComputable (address j) := (hField j).comp (hField 0)
  let width (w : Str) := diff (tup [address 1 w,address 0 w])
  have hWidth : PolyTimeComputable width := hDiff.comp ((hAddr 1).tup2 (hAddr 0))
  let args (j : Fin 4) (w : Str) := tup [address j w,width w,field 1 w,field 2 w,field 3 w]
  have hArgs (j : Fin 4) : PolyTimeComputable (args j) := by
    apply tuple_polytime [address j,width,field 1,field 2,field 3]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact hAddr j
    · exact hWidth
    · exact hField 1
    · exact hField 2
    · exact hField 3
  let digits (j : Fin 4) := read ∘ args j
  have hDigits (j : Fin 4) : PolyTimeComputable (digits j) := hRead.comp (hArgs j)
  let bytes (w : Str) := field 3 w ++ digits 0 w ++ digits 1 w ++ digits 2 w ++ digits 3 w
  have hBytes : PolyTimeComputable bytes := ((((hField 3).append (hDigits 0)).append (hDigits 1)).append (hDigits 2)).append (hDigits 3)
  refine ⟨pack ∘ bytes,hPack.comp hBytes,?_⟩
  intro depth n node pattern bank i hFit hRows hSmall key
  let childs (j : Fin 4) := unary (node.childLeaf j).val
  let query := tup (List.ofFn childs)
  let a : Fin 4 → Str := ![query,unary i.val,distillationKeyRecords bank,[pattern i]]
  let w := tup (List.ofFn a)
  have hA (j : Fin 4) : field j w = a j := hF j a
  have hAddr' (j : Fin 4) : address j w = childs j := (congrArg (field j) (hA 0)).trans (hF j childs)
  have hWidth' : width w = unary (4^node.1.val) := by
    change diff (tup [address 1 w,address 0 w]) = _
    rw [hAddr' 1,hAddr' 0]
    change diff (input (![(node.childLeaf 1).val,(node.childLeaf 0).val] : Fin 2 → ℕ)) = _
    have h := hd ![(node.childLeaf 1).val,(node.childLeaf 0).val]
    change _ = unary ((node.childLeaf 1).val-(node.childLeaf 0).val) at h
    rw [h,node.childLeaf_stride]
  let result (j : Fin 4) := [decide ((key j).1 i = 1),decide ((key j).2 i = 1)]
  have hDigit (j : Fin 4) : digits j w = result j := by
    change read (tup [address j w,width w,field 1 w,field 2 w,field 3 w]) = _
    rw [hAddr' j,hWidth',hA 1,hA 2,hA 3]
    exact hr pattern bank (node.childLeaf j).val node.1.val i ((node.childLeaf_interval j).trans hFit) hRows hSmall
  have hBytes' : bytes w = pattern i :: (List.ofFn result).flatten := by
    change field 3 w ++ digits 0 w ++ digits 1 w ++ digits 2 w ++ digits 3 w = _
    rw [show field 3 w = [pattern i] from hA 3,hDigit 0,hDigit 1,hDigit 2,hDigit 3]
    simp [List.ofFn_succ,result]
  have hLen : (bytes w).length ≤ 9 := by
    simp [hBytes',List.ofFn_succ,result]
  change pack (bytes w) = _
  rw [hp _ hLen,hBytes']
  exact cvqcPrivate2_packPadColumn_eq (pattern i) _ _

/-- Compute all input pad columns of an actual native node from the ordered
terminal records and the same child index row as the circuit compiler. -/
theorem nativeDistillationNodePads_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {depth n : ℕ} (node : FourTreeNode depth) (pattern : Fin n → Bool) (bank : List (Str × List Str)),
      4^depth ≤ bank.length →
      (∀ leaf ∈ bank, n ≤ leaf.2.length) →
      (∀ leaf ∈ bank, ∀ w ∈ leaf.2, w.length ≤ 2) →
      let key := node.replayedKeys pattern (terminalDistillationLeaves bank)
      f (tup [unary n,tup (List.ofFn fun i => [pattern i]),
        input (fun j : Fin 4 => (node.childLeaf j).val),distillationKeyRecords bank]) =
        distillationPadColumnBank pattern (fun j => (key j).1) (fun j => (key j).2) := by
  obtain ⟨one,hOne,ho⟩ := cvqcPrivate2_nodePadColumn_polytime
  obtain ⟨lookup,hLookup,hl⟩ := unaryTupleLookup_polytime
  choose pair hPair hP using (fun j : Fin 2 => tupField_polytime j)
  choose field hField hF using (fun j : Fin 4 => tupField_polytime j)
  let flip (w : Str) := lookup (tup [pair 1 w,field 1 (pair 0 w)])
  have hFlip : PolyTimeComputable flip := hLookup.comp ((hPair 1).tup2 ((hField 1).comp (hPair 0)))
  let args (w : Str) := tup [field 2 (pair 0 w),pair 1 w,field 3 (pair 0 w),flip w]
  have hArgs : PolyTimeComputable args := by
    apply tuple_polytime [field 2 ∘ pair 0,pair 1,field 3 ∘ pair 0,flip]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact (hField 2).comp (hPair 0)
    · exact hPair 1
    · exact (hField 3).comp (hPair 0)
    · exact hFlip
  let emit := selfDelim ∘ one ∘ args
  have hEmit : PolyTimeComputable emit := StringTransducers.selfDelim_polytime.comp (hOne.comp hArgs)
  obtain ⟨loop,hLoop,hs⟩ := NativeTemplateStream.indexedRows_polytime hEmit
  let same := StringTransducers.rewriteBits [] [] (fun b => [b])
  have hSame : PolyTimeComputable same := StringTransducers.rewriteBits_polytime ..
  refine ⟨fun w => loop (tup [same w,field 0 w]),hLoop.comp (hSame.tup2 (hField 0)),?_⟩
  intro depth n node pattern bank hFit hRows hSmall key
  let bits := List.ofFn (fun i : Fin n => [pattern i])
  let query := input (fun j : Fin 4 => (node.childLeaf j).val)
  let a : Fin 4 → Str := ![unary n,tup bits,query,distillationKeyRecords bank]
  let hdr := tup (List.ofFn a)
  have hSame' : same hdr = hdr := by simp [same,StringTransducers.rewriteBits]
  have hN : field 0 hdr = unary n := hF 0 a
  let result (i : Fin n) := distillationPadColumn (pattern i) (fun j => (key j).1 i) (fun j => (key j).2 i)
  have hAt (i : Fin n) : emit (tup [hdr,unary i.val]) = selfDelim (result i) := by
    let w := tup [hdr,unary i.val]
    have h0 : pair 0 w = hdr := hP 0 ![hdr,unary i.val]
    have h1 : pair 1 w = unary i.val := hP 1 ![hdr,unary i.val]
    have hFlip' : flip w = [pattern i] := by
      change lookup (tup [pair 1 w,field 1 (pair 0 w)]) = _
      rw [h0,h1,show field 1 hdr = tup bits from hF 1 a,hl _ _ (by simp [bits])]
      simp [bits]
    change selfDelim (one (tup [field 2 (pair 0 w),pair 1 w,field 3 (pair 0 w),flip w])) = _
    rw [h0,h1,show field 2 hdr = query from hF 2 a,show field 3 hdr = distillationKeyRecords bank from hF 3 a,hFlip']
    exact congrArg selfDelim (ho node pattern bank i hFit hRows hSmall)
  change loop (tup [same hdr,field 0 hdr]) = tup (List.ofFn result)
  rw [hSame',hN,hs,← TicketRows.finRange_values,List.flatMap_map]
  change (List.finRange n).flatMap (fun i => emit (tup [hdr,unary i.val])) = _
  rw [List.flatMap_congr (fun i _ => hAt i)]
  simp only [tup,List.ofFn_eq_map,List.flatMap_map]

end QSampVerif.Distillation

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeDistillationReportAssembly


set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace QSampVerif.Distillation

open QAlgorithms QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic

theorem rawBitSlice_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (bits : Str) start count, start+count ≤ bits.length →
      f (tup [bits,unary start,unary count]) = (bits.drop start).take count := by
  obtain ⟨slice,hSlice,hs⟩ := framedListSlice_polytime
  let frame := StringTransducers.rewriteBits [] [] (fun b => selfDelim [b])
  have hFrame : PolyTimeComputable frame := StringTransducers.rewriteBits_polytime ..
  choose field hField hF using (fun j : Fin 3 => tupField_polytime j)
  let args (w : Str) := tup [tup [frame (field 0 w),field 1 w],field 2 w]
  have hArgs : PolyTimeComputable args := (((hFrame.comp (hField 0)).tup2 (hField 1))).tup2 (hField 2)
  refine ⟨StringTransducers.unpackTuple ∘ slice ∘ args,
    StringTransducers.unpackTuple_polytime.comp (hSlice.comp hArgs),?_⟩
  intro bits start count hFit
  let w := tup [bits,unary start,unary count]
  let framed := bits.map (fun b => [b])
  have h0 : field 0 w = bits := hF 0 ![bits,unary start,unary count]
  have h1 : field 1 w = unary start := hF 1 ![bits,unary start,unary count]
  have h2 : field 2 w = unary count := hF 2 ![bits,unary start,unary count]
  have hFrame' : frame bits = tup framed := by
    simp only [frame,StringTransducers.rewriteBits,tup,framed,List.flatMap_map,List.nil_append,List.append_nil]
  change StringTransducers.unpackTuple (slice (tup [tup [frame (field 0 w),field 1 w],field 2 w])) = _
  rw [h0,h1,h2,hFrame',hs _ _ _ (by simpa only [framed,List.length_map] using hFit),StringTransducers.unpackTuple_tup,
    ← List.map_drop,← List.map_take]
  exact List.flatMap_singleton' _

private theorem cvqcPrivate3_distillationMaskDigit_polytime (axis : Bool) : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (child : Fin 3) (column : Str), column.length = 8 →
      f (tup [unary child.val,column]) = [column.getD ((if axis then 5 else 1)+child.val) false] := by
  let read (w : Str) : Str := [w.getD ((if axis then 5 else 1)+2*(w.length-8)) false]
  obtain ⟨bits,hBits,hb⟩ := FiniteStateReadout.bounded_polytime 10 read
  choose pair hPair hP using (fun j : Fin 2 => tupField_polytime j)
  refine ⟨fun w => bits (pair 0 w ++ pair 1 w),hBits.comp ((hPair 0).append (hPair 1)),?_⟩
  intro child column hLen
  let w := tup [unary child.val,column]
  change bits (pair 0 w ++ pair 1 w) = _
  rw [show pair 0 w = unary child.val from hP 0 ![unary child.val,column],
    show pair 1 w = column from hP 1 ![unary child.val,column]]
  have hWidth : (unary child.val ++ column).length = child.val+8 := by simp [unary,hLen]
  rw [hb _ (by rw [hWidth]; have := child.isLt; omega)]
  change [(unary child.val ++ column).getD ((if axis then 5 else 1)+2*((unary child.val ++ column).length-8)) false] = _
  rw [hWidth,Nat.add_sub_cancel]
  let first := if axis then 5 else 1
  change [(unary child.val ++ column).getD (first+2*child.val) false] = [column.getD (first+child.val) false]
  have hOff : (unary child.val).length ≤ first+2*child.val := by simp [unary]; omega
  rw [List.getD_eq_getElem?_getD,List.getElem?_append_right hOff]
  have he : first+2*child.val-(unary child.val).length = first+child.val := by simp [unary]; omega
  rw [he]
  rfl

private theorem cvqcPrivate3_distillationMaskBlock_polytime (axis : Bool) : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (columns : List Str) (start count : ℕ) (child : Fin 3),
      start+count ≤ columns.length → (∀ c ∈ columns, c.length = 8) →
      f (tup [tup columns,unary start,unary count,unary child.val]) =
        (((columns.drop start).take count).map (fun c => c.getD ((if axis then 5 else 1)+child.val) false)) := by
  obtain ⟨slice,hSlice,hs⟩ := framedListSlice_polytime
  obtain ⟨digit,hDigit,hd⟩ := cvqcPrivate3_distillationMaskDigit_polytime axis
  obtain ⟨share,hShare,hb⟩ := TupleSharedHeader.prependHeader_polytime
  obtain ⟨read,hRead,hr⟩ := StackMachineComposition.TupleMap.map_polytime hDigit
  choose field hField hF using (fun j : Fin 4 => tupField_polytime j)
  let subtable (w : Str) := slice (tup [tup [field 0 w,field 1 w],field 2 w])
  have hSubtable : PolyTimeComputable subtable := hSlice.comp (((hField 0).tup2 (hField 1)).tup2 (hField 2))
  refine ⟨fun w => read (share (selfDelim (field 3 w) ++ subtable w)),hRead.comp
    (hShare.comp ((StringTransducers.selfDelim_polytime.comp (hField 3)).append hSubtable)),?_⟩
  intro columns start count child hFit hAll
  let a : Fin 4 → Str := ![tup columns,unary start,unary count,unary child.val]
  let w := tup (List.ofFn a)
  let selected := (columns.drop start).take count
  have hA (j : Fin 4) : field j w = a j := hF j a
  have hp : subtable w = tup selected := by
    change slice (tup [tup [field 0 w,field 1 w],field 2 w]) = _
    rw [hA 0,hA 1,hA 2]
    exact hs columns start count hFit
  change read (share (selfDelim (field 3 w) ++ subtable w)) = _
  rw [show field 3 w = unary child.val from hA 3,hp,hb,hr,List.flatMap_map]
  have hEmit (col : Str) (hc : col ∈ selected) :
      digit (tup [unary child.val,col]) = [col.getD ((if axis then 5 else 1)+child.val) false] :=
    hd child col (hAll col (List.mem_of_mem_drop (List.mem_of_mem_take hc)))
  rw [List.flatMap_congr hEmit]
  simpa only [List.flatMap_map,Function.comp_def] using
    List.flatMap_singleton' (selected.map fun c => c.getD ((if axis then 5 else 1)+child.val) false)

/-- Assemble the strict trap request for one consumed physical block.
The report interval is copy-major and the updated pad interval uses the
same logical block of that measured copy's original aligned columns. -/
theorem nativeDistillationReportRequest_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ v rawFirst keyFirst (child : Fin 3) basis (perm raw : Str) (columns : List Str),
      rawFirst+3*7^v ≤ raw.length → keyFirst+3*7^v ≤ columns.length →
      (∀ c ∈ columns, c.length = 8) →
      f (tup [unary (7^v),unary rawFirst,unary keyFirst,unary child.val,unary basis,perm,raw,tup columns]) =
        tup [unary (7^v),unary basis,perm,(raw.drop rawFirst).take (3*7^v),
          tup [((columns.drop keyFirst).take (3*7^v)).map (fun c => c.getD (1+child.val) false),
            ((columns.drop keyFirst).take (3*7^v)).map (fun c => c.getD (5+child.val) false)]] := by
  obtain ⟨slice,hSlice,hs⟩ := rawBitSlice_polytime
  choose mask hMask hm using cvqcPrivate3_distillationMaskBlock_polytime
  obtain ⟨triple,hTriple,ht⟩ := mul (constant 3) (argument (0 : Fin 1))
  choose field hField hF using (fun j : Fin 8 => tupField_polytime j)
  let width (w : Str) := triple (selfDelim (field 0 w))
  have hWidth : PolyTimeComputable width := hTriple.comp (StringTransducers.selfDelim_polytime.comp (hField 0))
  let rawBlock (w : Str) := slice (tup [field 6 w,field 1 w,width w])
  have hRawBlock : PolyTimeComputable rawBlock := by
    apply hSlice.comp
    apply tuple_polytime [field 6,field 1,width]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hField 6
    · exact hField 1
    · exact hWidth
  let selected (w : Str) := tup [field 7 w,field 2 w,width w,field 3 w]
  have hSelected : PolyTimeComputable selected := by
    apply tuple_polytime [field 7,field 2,width,field 3]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact hField 7
    · exact hField 2
    · exact hWidth
    · exact hField 3
  let keyBlock (w : Str) := tup [mask false (selected w),mask true (selected w)]
  have hKeyBlock : PolyTimeComputable keyBlock := ((hMask false).comp hSelected).tup2 ((hMask true).comp hSelected)
  refine ⟨fun w => tup [field 0 w,field 4 w,field 5 w,rawBlock w,keyBlock w],?_,?_⟩
  · apply tuple_polytime [field 0,field 4,field 5,rawBlock,keyBlock]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact hField 0
    · exact hField 4
    · exact hField 5
    · exact hRawBlock
    · exact hKeyBlock
  intro v rawFirst keyFirst child basis perm raw columns hRaw hCols hAll
  let a : Fin 8 → Str := ![unary (7^v),unary rawFirst,unary keyFirst,unary child.val,unary basis,perm,raw,tup columns]
  let w := tup (List.ofFn a)
  have hA (j : Fin 8) : field j w = a j := hF j a
  have hW : width w = unary (3*7^v) := by
    change triple (selfDelim (field 0 w)) = _
    rw [show field 0 w = unary (7^v) from hA 0]
    have hEnc : input (![7^v] : Fin 1 → ℕ) = selfDelim (unary (7^v)) := by simp [input,tup]
    rw [← hEnc]
    exact ht ![7^v]
  have hR : rawBlock w = (raw.drop rawFirst).take (3*7^v) := by
    change slice (tup [field 6 w,field 1 w,width w]) = _
    rw [hA 6,hA 1,hW]
    exact hs raw rawFirst _ hRaw
  have hSel : selected w = tup [tup columns,unary keyFirst,unary (3*7^v),unary child.val] := by
    change tup [field 7 w,field 2 w,width w,field 3 w] = _
    rw [hA 7,hA 2,hA 3,hW]
    rfl
  change tup [field 0 w,field 4 w,field 5 w,rawBlock w,
    tup [mask false (selected w),mask true (selected w)]] = _
  rw [hA 0,hA 4,hA 5,hR,hSel,hm false _ _ _ _ hCols hAll,hm true _ _ _ _ hCols hAll]
  rfl

end QSampVerif.Distillation

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeDistillationPhysicalReport


set_option autoImplicit false
set_option maxHeartbeats 2100000

namespace QSampVerif.Distillation

open QAlgorithms QAlgorithms.Complexity TrapCode PauliBinary

private abbrev cvqcPrivate4_Block (v : ℕ) := 3*7^v

/-- A logical block has one public direction for every physical coordinate. -/
def distillationBlockPattern {blocks v : ℕ} (orientation : Fin blocks → Bool) :
    Fin (blocks*cvqcPrivate4_Block v) → Bool :=
  fun i => orientation ((finProdFinEquiv : Fin blocks × Fin (cvqcPrivate4_Block v) ≃ _).symm i).1

def distillationBlockBasis {blocks : ℕ} (orientation : Fin blocks → Bool) (child : Fin 3)
    (block : Fin blocks) : MeasurementBasis :=
  if (if child = 1 then !orientation block else orientation block) then .x else .z

/-- Physical measurement order induces precisely the requested basis on
every coordinate of this block. -/
theorem distillationBlock_measuredPattern {blocks v : ℕ} (orientation : Fin blocks → Bool) (child : Fin 3)
    (block : Fin blocks) (r : Fin (cvqcPrivate4_Block v)) :
    measuredPattern (distillationBlockPattern orientation)
      (finProdFinEquiv (child,finProdFinEquiv (block,r))) =
        (if child = 1 then !orientation block else orientation block) := by
  simp only [measuredPattern,distillationBlockPattern,Equiv.symm_apply_apply]

/-- The exact physical (still encrypted) result and updated masks of a
consumed block, with the trap-code coordinates inherited from its wire
order in the original native report. -/
def nativeDistillationBlockReport {blocks v : ℕ} (orientation : Fin blocks → Bool)
    (raw : Qubits (3*(blocks*cvqcPrivate4_Block v))) (x z : Fin 4 → Fin (blocks*cvqcPrivate4_Block v) → ZMod 2)
    (child : Fin 3) (block : Fin blocks) : DistillationReportInput v where
  basis := distillationBlockBasis orientation child block
  pad := ⟨fun q => x child.succ (finProdFinEquiv (block,finProdFinEquiv q)),
    fun q => z child.succ (finProdFinEquiv (block,finProdFinEquiv q))⟩
  raw := fun q => (raw (finProdFinEquiv (child,finProdFinEquiv (block,finProdFinEquiv q)))).toNat

/-- Output columns of the verifier's Clifford pad update in physical
coordinate order. -/
def distillationUpdatedColumns {n : ℕ} (x z : Fin 4 → Fin n → ZMod 2) : List Str :=
  List.ofFn fun j => wordStr (fun i => x i j) ++ wordStr (fun i => z i j)

theorem list_ofFn_window {α : Type} {n count : ℕ} (f : Fin n → α) (start : ℕ)
    (hFit : start+count ≤ n) :
    ((List.ofFn f).drop start).take count = List.ofFn fun j : Fin count =>
      f ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le hFit⟩ := by
  apply List.ext_getElem
  · simp only [List.length_take,List.length_ofFn,List.length_drop]
    exact Nat.min_eq_left (by omega)
  · intro i hi hj
    rw [List.getElem_take,List.getElem_drop,List.getElem_ofFn,List.getElem_ofFn]

private theorem cvqcPrivate4_blockStart_fits {blocks v : ℕ} (block : Fin blocks) :
    block.val*cvqcPrivate4_Block v+cvqcPrivate4_Block v ≤ blocks*cvqcPrivate4_Block v := by
  rw [← Nat.succ_mul]
  exact Nat.mul_le_mul_right _ block.isLt

private theorem cvqcPrivate4_reportStart_fits {blocks v : ℕ} (child : Fin 3) (block : Fin blocks) :
    (child.val*(blocks*cvqcPrivate4_Block v)+block.val*cvqcPrivate4_Block v)+cvqcPrivate4_Block v ≤ 3*(blocks*cvqcPrivate4_Block v) := by
  have h1 := cvqcPrivate4_blockStart_fits (v := v) block
  have h2 := Nat.mul_le_mul_right (blocks*cvqcPrivate4_Block v) child.isLt
  rw [Nat.succ_mul] at h2
  omega

private theorem cvqcPrivate4_blockAddress_val {blocks v : ℕ} (block : Fin blocks) (r : Fin (cvqcPrivate4_Block v)) :
    (finProdFinEquiv (block,r)).val = block.val*cvqcPrivate4_Block v+r.val := by
  change r.val+cvqcPrivate4_Block v*block.val = _
  ac_rfl

private theorem cvqcPrivate4_rawAddress_val {blocks v : ℕ} (child : Fin 3) (block : Fin blocks) (r : Fin (cvqcPrivate4_Block v)) :
    (finProdFinEquiv (child,finProdFinEquiv (block,r))).val =
      child.val*(blocks*cvqcPrivate4_Block v)+block.val*cvqcPrivate4_Block v+r.val := by
  change (finProdFinEquiv (block,r)).val+(blocks*cvqcPrivate4_Block v)*child.val = _
  rw [cvqcPrivate4_blockAddress_val]
  ac_rfl

private theorem cvqcPrivate4_wordStr_physicalRaw {blocks v : ℕ} (orientation : Fin blocks → Bool)
    (raw : Qubits (3*(blocks*cvqcPrivate4_Block v))) (x z : Fin 4 → Fin (blocks*cvqcPrivate4_Block v) → ZMod 2)
    (child : Fin 3) (block : Fin blocks) :
    wordStr (flatTrapReport (nativeDistillationBlockReport orientation raw x z child block).raw) =
      ((List.ofFn raw).drop (child.val*(blocks*cvqcPrivate4_Block v)+block.val*cvqcPrivate4_Block v)).take (cvqcPrivate4_Block v) := by
  rw [list_ofFn_window raw _ (cvqcPrivate4_reportStart_fits child block)]
  apply congrArg List.ofFn
  funext r
  have hBit (b : Bool) : decide ((b.toNat : ZMod 2) = 1) = b := by decide +revert
  change decide ((raw (finProdFinEquiv (child,finProdFinEquiv (block,
    finProdFinEquiv ((finProdFinEquiv : Positions v ≃ Fin (cvqcPrivate4_Block v)).symm r))))).toNat = (1 : ZMod 2)) = _
  rw [Equiv.apply_symm_apply,hBit]
  apply congrArg raw
  exact Fin.ext (cvqcPrivate4_rawAddress_val child block r)

private theorem cvqcPrivate4_wordStr_physicalMask {blocks v : ℕ}
    (x z : Fin 4 → Fin (blocks*cvqcPrivate4_Block v) → ZMod 2) (child : Fin 3) (block : Fin blocks) (axis : Bool) :
    let part := (if axis then z else x) child.succ
    let columns := distillationUpdatedColumns x z
    wordStr (fun r : Fin (cvqcPrivate4_Block v) => part (finProdFinEquiv (block,r))) =
      (((columns.drop (block.val*cvqcPrivate4_Block v)).take (cvqcPrivate4_Block v)).map fun c => c.getD ((if axis then 5 else 1)+child.val) false) := by
  intro part columns
  rw [show columns = List.ofFn (fun i : Fin (blocks*cvqcPrivate4_Block v) =>
    wordStr (fun j : Fin 4 => x j i) ++ wordStr (fun j : Fin 4 => z j i)) from rfl,
    list_ofFn_window _ _ (cvqcPrivate4_blockStart_fits block),List.map_ofFn]
  apply congrArg List.ofFn
  funext r
  let i := finProdFinEquiv (block,r)
  have hi : (⟨block.val*cvqcPrivate4_Block v+r.val,
    (Nat.add_lt_add_left r.isLt _).trans_le (cvqcPrivate4_blockStart_fits block)⟩ : Fin (blocks*cvqcPrivate4_Block v)) = i :=
    Fin.ext (cvqcPrivate4_blockAddress_val block r).symm
  change decide (part i = 1) =
    (wordStr (fun j : Fin 4 => x j ⟨block.val*cvqcPrivate4_Block v+r.val,_⟩) ++
      wordStr (fun j : Fin 4 => z j ⟨block.val*cvqcPrivate4_Block v+r.val,_⟩)).getD
        ((if axis then 5 else 1)+child.val) false
  rw [hi]
  cases axis <;> fin_cases child <;> rfl

/-- For the literal physical report and the literal updated pad columns,
the verifier assembles exactly the native strict trap request at the
correct basis and private permutation. -/
theorem nativeDistillationBlockReportRequest_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {blocks v : ℕ} (π : Equiv.Perm (Positions v)) (orientation : Fin blocks → Bool)
      (raw : Qubits (3*(blocks*cvqcPrivate4_Block v))) (x z : Fin 4 → Fin (blocks*cvqcPrivate4_Block v) → ZMod 2)
      (child : Fin 3) (block : Fin blocks),
      let r := nativeDistillationBlockReport orientation raw x z child block
      let basis := match r.basis with | .z => 0 | .x => 1
      f (tup [unary (7^v),unary (child.val*(blocks*cvqcPrivate4_Block v)+block.val*cvqcPrivate4_Block v),
        unary (block.val*cvqcPrivate4_Block v),unary child.val,unary basis,wireList (List.ofFn (flatTrapPermutation π)),
        List.ofFn raw,tup (distillationUpdatedColumns x z)]) =
        nativeTrapReadoutRequest v r.basis π r.pad r.raw := by
  obtain ⟨f,hf,h⟩ := nativeDistillationReportRequest_polytime
  refine ⟨f,hf,?_⟩
  intro blocks v π orientation raw x z child block r basis
  have hR : child.val*(blocks*cvqcPrivate4_Block v)+block.val*cvqcPrivate4_Block v+cvqcPrivate4_Block v ≤ (List.ofFn raw).length := by
    rw [List.length_ofFn]
    exact cvqcPrivate4_reportStart_fits child block
  have hK : block.val*cvqcPrivate4_Block v+cvqcPrivate4_Block v ≤ (distillationUpdatedColumns x z).length := by
    rw [show (distillationUpdatedColumns x z).length = blocks*cvqcPrivate4_Block v from List.length_ofFn]
    exact cvqcPrivate4_blockStart_fits block
  have hL : ∀ col ∈ distillationUpdatedColumns x z, col.length = 8 := by
    intro col hc
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hc
    simp [wordStr]
  have hX := cvqcPrivate4_wordStr_physicalMask x z child block false
  have hZ := cvqcPrivate4_wordStr_physicalMask x z child block true
  dsimp only at hX hZ
  simp only [Bool.false_eq_true,if_false,if_true] at hX hZ
  rw [h v _ _ child basis _ _ _ hR hK hL,← cvqcPrivate4_wordStr_physicalRaw orientation raw x z child block,← hX,← hZ]
  have hx : flatTrapReport r.pad.x = fun q : Fin (cvqcPrivate4_Block v) => x child.succ (finProdFinEquiv (block,q)) := by
    funext q
    exact congrArg (fun a => x child.succ (finProdFinEquiv (block,a))) (Equiv.apply_symm_apply _ _)
  have hz : flatTrapReport r.pad.z = fun q : Fin (cvqcPrivate4_Block v) => z child.succ (finProdFinEquiv (block,q)) := by
    funext q
    exact congrArg (fun a => z child.succ (finProdFinEquiv (block,a))) (Equiv.apply_symm_apply _ _)
  unfold nativeTrapReadoutRequest
  rw [hx,hz]
  change tup [unary (7^v),unary (match r.basis with | .z => 0 | .x => 1),_,_,_] = _
  cases r.basis <;> rfl

end QSampVerif.Distillation

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativePacketReportRequest


set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode PauliBinary HonestSourceEval UnaryTupleArithmetic Distillation

/-- Decode the original raw bits of one packet at its transcript offset.
No private permutation or pad has yet been applied. -/
def nativeRawPacket {reports v : ℕ} (raw : Qubits (reports*(3*7^v))) (i : Fin reports) : Report v :=
  fun pos => (raw (finProdFinEquiv (i,finProdFinEquiv pos))).toNat

private theorem cvqcPrivate5_nativeRawPacket_window {reports v : ℕ} (raw : Qubits (reports*(3*7^v))) (i : Fin reports) (padding : Str) :
    (((List.ofFn raw ++ padding).drop (i.val*(3*7^v))).take (3*7^v)) =
      wordStr (flatTrapReport (nativeRawPacket raw i)) := by
  let n := 3*7^v
  have hi : i.val*n+n ≤ reports*n := by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right n i.isLt
  have hFirst : i.val*n ≤ (List.ofFn raw).length := by simpa only [List.length_ofFn] using
    (Nat.le_trans (Nat.le_add_right (i.val*n) n) hi)
  have hWidth : n ≤ ((List.ofFn raw).drop (i.val*n)).length := by
    simp only [List.length_drop,List.length_ofFn]
    change n ≤ reports*n-i.val*n
    omega
  rw [List.drop_append_of_le_length hFirst,List.take_append_of_le_length hWidth,list_ofFn_window _ _ hi]
  apply congrArg List.ofFn
  funext j
  have hAddr : (⟨i.val*n+j.val,(Nat.add_lt_add_left j.isLt _).trans_le hi⟩ : Fin (reports*n)) =
      finProdFinEquiv (i,j) := by
    apply Fin.ext
    change i.val*n+j.val = j.val+n*i.val
    ac_rfl
  change raw ⟨i.val*n+j.val,_⟩ = decide (((raw (finProdFinEquiv
    (i,finProdFinEquiv ((finProdFinEquiv : Positions v ≃ Fin n).symm j)))).toNat : ZMod 2) = 1)
  rw [hAddr,Equiv.apply_symm_apply]
  exact (by decide : ∀ b : Bool, b = decide ((b.toNat : ZMod 2) = 1)) _

theorem nativePacketReportRequest_polytime {reports roles : ℕ} (i : Fin reports)
    (role : Fin roles) (B : MeasurementBasis) : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {v : ℕ} (π : Equiv.Perm (Positions v)) (keys : RegisterKeys v roles)
      (raw : Qubits (reports*(3*7^v))) (padding : Str),
      f (tup [unary (7^v),wireList (List.ofFn (flatTrapPermutation π)),nativePacketKeys keys,List.ofFn raw ++ padding]) =
        nativeTrapReadoutRequest v B π (keys role) (nativeRawPacket raw i) := by
  obtain ⟨slice,hSlice,hs⟩ := rawBitSlice_polytime
  obtain ⟨width,hWidth,hw⟩ := mul (constant 3) (argument (0 : Fin 1))
  obtain ⟨start,hStart,ht⟩ := mul (constant (3*i.val)) (argument (0 : Fin 1))
  obtain ⟨key,hKey,hk⟩ := tupField_polytime role
  choose field hField hF using (fun j : Fin 4 => tupField_polytime j)
  let put := selfDelim ∘ field 0
  have hPut : PolyTimeComputable put := StringTransducers.selfDelim_polytime.comp (hField 0)
  let cut (w : Str) := slice (tup [field 3 w,start (put w),width (put w)])
  have hCut : PolyTimeComputable cut := by
    apply hSlice.comp
    apply tuple_polytime [field 3,start ∘ put,width ∘ put]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hField 3
    · exact hStart.comp hPut
    · exact hWidth.comp hPut
  let flag := unary (match B with | .x => 1 | .z => 0)
  let basis := StringTransducers.rewriteBits flag [] (fun _ => [])
  have hBasis : PolyTimeComputable basis := StringTransducers.rewriteBits_polytime ..
  let fs := [field 0,basis,field 1,cut,key ∘ field 2]
  refine ⟨fun w => tup (fs.map fun f => f w),tuple_polytime fs ?_,?_⟩
  · intro f hf
    simp only [fs,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact hField 0
    · exact hBasis
    · exact hField 1
    · exact hCut
    · exact hKey.comp (hField 2)
  intro v π keys raw padding
  let a : Fin 4 → Str := ![unary (7^v),wireList (List.ofFn (flatTrapPermutation π)),nativePacketKeys keys,List.ofFn raw ++ padding]
  let w := tup (List.ofFn a)
  have hA (j : Fin 4) : field j w = a j := hF j a
  have hPut' : put w = input (![7^v] : Fin 1 → ℕ) := by
    change selfDelim (field 0 w) = _
    rw [hA]
    simp [input,tup,a]
  have hCut' : cut w = wordStr (flatTrapReport (nativeRawPacket raw i)) := by
    change slice (tup [field 3 w,start (put w),width (put w)]) = _
    have hStart' : start (put w) = unary (i.val*(3*7^v)) := by
      rw [hPut',ht]
      change unary (3*i.val*7^v) = unary (i.val*(3*7^v))
      congr 1
      ac_rfl
    have hFit : i.val*(3*7^v)+3*7^v ≤ (List.ofFn raw ++ padding).length := by
      rw [← Nat.succ_mul,List.length_append,List.length_ofFn]
      exact (Nat.mul_le_mul_right _ i.isLt).trans (Nat.le_add_right ..)
    have hWidth' : width (put w) = unary (3*7^v) := hPut' ▸ hw ![7^v]
    rw [show field 3 w = List.ofFn raw ++ padding from hA 3,hStart',hWidth',hs _ _ _ hFit]
    exact cvqcPrivate5_nativeRawPacket_window raw i padding
  have hKey' : key (field 2 w) = nativePacketKey (keys role) :=
    (congrArg key (hA 2)).trans (hk (fun r => nativePacketKey (keys r)))
  have hBasis' : basis w = flag := by simp [basis,StringTransducers.rewriteBits]
  change tup [field 0 w,basis w,field 1 w,cut w,key (field 2 w)] = _
  rw [hA,hBasis',hA,hCut',hKey']
  cases B <;> rfl

end QSampVerif.TriorthogonalCCZ

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeAuthenticatedReplyGuard


set_option autoImplicit false
set_option maxHeartbeats 1900000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity TrapCode PauliBinary TriorthogonalCCZ
  HonestSourceEval UnaryTupleArithmetic

theorem nativeReply_take_ofFn (raw : Str) (n : ℕ) (hn : n ≤ raw.length) :
    List.ofFn (fun i : Fin n => raw.getD i.val false) ++ raw.drop n = raw := by
  have hPrefix : List.ofFn (fun i : Fin n => raw.getD i.val false) = raw.take n := by
    apply List.ext_getElem
    · simp only [List.length_ofFn,List.length_take,Nat.min_eq_left hn]
    · intro i hi hj
      rw [List.getElem_ofFn,List.getElem_take]
      exact List.getD_eq_getElem _ _ _
  rw [hPrefix,List.take_append_drop]

/-- An authenticated reply must contain every original physical bit
before its decoded result may change the verifier's live state. -/
theorem nativeAuthenticatedReplyGuard_polytime (packets : ℕ) : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ width (raw answer : Str),
      f (tup [unary width,raw,answer]) = if packets*(3*width) ≤ raw.length then answer else [false] := by
  obtain ⟨pick,hPick,hp⟩ := unaryTupleLookup_polytime
  obtain ⟨size,hSize,hs⟩ := mul (constant (packets*3)) (argument (0 : Fin 1))
  obtain ⟨enough,hEnough,he⟩ := ifLt (argument (0 : Fin 2)) (argument 1) (constant 0) (constant 1)
  choose field hField hF using (fun j : Fin 3 => tupField_polytime j)
  let count (w : Str) := unary (field 1 w).length
  have hCount : PolyTimeComputable count := unaryLength_polytime.comp (hField 1)
  let expected := size ∘ selfDelim ∘ field 0
  have hExpected : PolyTimeComputable expected := hSize.comp (StringTransducers.selfDelim_polytime.comp (hField 0))
  let select (w : Str) := enough (tup [count w,expected w])
  have hSelect : PolyTimeComputable select := hEnough.comp (hCount.tup2 hExpected)
  let reject := StringTransducers.rewriteBits [false] [] (fun _ => [])
  have hReject : PolyTimeComputable reject := StringTransducers.rewriteBits_polytime ..
  refine ⟨fun w => pick (tup [select w,tup [reject w,field 2 w]]),hPick.comp (hSelect.tup2 (hReject.tup2 (hField 2))),?_⟩
  intro width raw answer
  let a : Fin 3 → Str := ![unary width,raw,answer]
  let w := tup (List.ofFn a)
  let n := packets*(3*width)
  have hA (j : Fin 3) : field j w = a j := hF j a
  have hCount' : count w = unary raw.length := congrArg (fun bits : Str => unary bits.length) (hA 1)
  have hExpected' : expected w = unary n := by
    change size (selfDelim (field 0 w)) = _
    rw [hA]
    change size (selfDelim (unary width)) = _
    have hi : selfDelim (unary width) = input (![width] : Fin 1 → ℕ) := by simp [input,tup]
    rw [hi,hs]
    change unary (packets*3*width) = unary (packets*(3*width))
    rw [Nat.mul_assoc]
  have hSelect' : select w = unary (if raw.length < n then 0 else 1) := by
    change enough (tup [count w,expected w]) = _
    rw [hCount',hExpected']
    exact he ![raw.length,n]
  have hReject' : reject w = [false] := by simp [reject,StringTransducers.rewriteBits]
  change pick (tup [select w,tup [reject w,field 2 w]]) = _
  rw [hSelect',hReject',show field 2 w = answer from hA 2]
  by_cases h : n ≤ raw.length
  · rw [if_neg (Nat.not_lt_of_ge h),if_pos h,hp _ _ (by simp)]
    rfl
  · rw [if_pos (Nat.lt_of_not_ge h),if_neg h,hp _ _ (by simp)]
    rfl

/-- An authenticated direct report uses the original clipped physical
packet under its actual live key and chosen X or Z basis. -/
theorem nativeDirectPacketReply_polytime (B : MeasurementBasis) : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {v : ℕ} (π : Equiv.Perm (Positions v)) (key : Pad (Positions v)) (raw : Str),
      f (tup [unary (7^v),wireList (List.ofFn (flatTrapPermutation π)),nativePacketKey key,raw]) =
        if 3*7^v ≤ raw.length then
          encOptBool (B.decode v π key (nativeRawPacket (reports := 1) (fun i => raw.getD i.val false) 0))
        else [false] := by
  obtain ⟨request,hRequest,hr⟩ := nativePacketReportRequest_polytime (0 : Fin 1) (0 : Fin 1) B
  obtain ⟨decode,hDecode,hd⟩ := nativeTrapReportFromPermutation_polytime
  obtain ⟨guard,hGuard,hg⟩ := nativeAuthenticatedReplyGuard_polytime 1
  choose field hField hF using (fun j : Fin 4 => tupField_polytime j)
  let args (w : Str) := tup [field 0 w,field 1 w,tup [field 2 w],field 3 w]
  have hKey : PolyTimeComputable (fun w => tup [field 2 w]) := by
    simpa only [Function.comp_def,tup,List.flatMap_cons,List.flatMap_nil,List.append_nil] using
      StringTransducers.selfDelim_polytime.comp (hField 2)
  have hArgs : PolyTimeComputable args := by
    apply tuple_polytime [field 0,field 1,(fun w => tup [field 2 w]),field 3]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact hField 0
    · exact hField 1
    · exact hKey
    · exact hField 3
  let answer := decode ∘ request ∘ args
  have hAnswer : PolyTimeComputable answer := hDecode.comp (hRequest.comp hArgs)
  refine ⟨fun w => guard (tup [field 0 w,field 3 w,answer w]),hGuard.comp (tuple_polytime [field 0,field 3,answer] ?_),?_⟩
  · intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hField 0
    · exact hField 3
    · exact hAnswer
  intro v π key raw
  let perm := wireList (List.ofFn (flatTrapPermutation π))
  let a : Fin 4 → Str := ![unary (7^v),perm,nativePacketKey key,raw]
  let w := tup (List.ofFn a)
  have hA (j : Fin 4) : field j w = a j := hF j a
  change guard (tup [field 0 w,field 3 w,answer w]) = _
  rw [show field 0 w = unary (7^v) from hA 0,show field 3 w = raw from hA 3,hg]
  simp only [Nat.one_mul]
  by_cases h : 3*7^v ≤ raw.length
  · rw [if_pos h,if_pos h]
    let report (i : Fin (1*(3*7^v))) := raw.getD i.val false
    have hRaw : List.ofFn report ++ raw.drop (1*(3*7^v)) = raw := nativeReply_take_ofFn _ _ (by simpa)
    have hArgs' : args w = tup [unary (7^v),perm,nativePacketKeys (fun _ : Fin 1 => key),raw] := by
      change tup [field 0 w,field 1 w,tup [field 2 w],field 3 w] = _
      rw [hA,hA,hA,hA,nativePacketKeys,List.ofFn_succ,List.ofFn_zero]
      rfl
    change decode (request (args w)) = _
    rw [hArgs']
    have hReq := hr π (fun _ => key) report (raw.drop (1*(3*7^v)))
    rw [hRaw] at hReq
    exact (congrArg decode hReq).trans (hd v B π key (nativeRawPacket report 0))
  · rw [if_neg h,if_neg h]

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativePacketPadStore


set_option autoImplicit false
set_option maxHeartbeats 1700000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic

/-- Store a private key at the original first physical wire of its packet.
The rest of the address chart stays in the public placement record. -/
def nativePadSlotsWrite {K : Type*} {roles : ℕ} (indices : Fin roles → ℕ) (keys : Fin roles → K)
    (table : List K) : List K :=
  (List.finRange roles).foldl (fun state r => state.set (indices r) (keys r)) table

private theorem cvqcPrivate7_nativePadStoreFold_length {K : Type*} {roles : ℕ} (rs : List (Fin roles)) (indices : Fin roles → ℕ)
    (keys : Fin roles → K) (table : List K) :
    (rs.foldl (fun state r => state.set (indices r) (keys r)) table).length = table.length := by
  induction rs generalizing table with
  | nil => rfl
  | cons r rs ih => rw [List.foldl_cons,ih,List.length_set]

private theorem cvqcPrivate7_nativePadStoreWrite_apply {K : Type*} {roles : ℕ} (rs : List (Fin roles)) (indices : Fin roles → ℕ)
    (keys : Fin roles → K) (table : List K) (i : ℕ) (hi : i < table.length)
    (hMiss : ∀ r ∈ rs, indices r ≠ i) :
    (rs.foldl (fun state r => state.set (indices r) (keys r)) table)[i]'(by rwa [cvqcPrivate7_nativePadStoreFold_length]) = table[i] := by
  induction rs generalizing table with
  | nil => rfl
  | cons r rs ih =>
    let updated := table.set (indices r) (keys r)
    have hI : i < updated.length := by simpa [updated] using hi
    have ht := ih updated hI (fun r hr => hMiss r (List.mem_cons_of_mem _ hr))
    change (rs.foldl (fun state r => state.set (indices r) (keys r)) updated)[i]'(by
      rwa [cvqcPrivate7_nativePadStoreFold_length]) = table[i]
    rw [ht]
    exact List.getElem_set_ne (hMiss r List.mem_cons_self) hI

theorem nativePadSlotsWrite_retains {K : Type*} {roles : ℕ} (indices : Fin roles → ℕ) (keys : Fin roles → K)
    (table : List K) (i : ℕ) (hi : i < table.length) (hMiss : ∀ r, indices r ≠ i) :
    (nativePadSlotsWrite indices keys table)[i]'(by rwa [nativePadSlotsWrite,cvqcPrivate7_nativePadStoreFold_length]) = table[i] :=
  cvqcPrivate7_nativePadStoreWrite_apply _ indices keys table i hi (fun r _ => hMiss r)

private theorem cvqcPrivate7_nativePadStoreFold_target {K : Type*} {roles : ℕ} (rs : List (Fin roles)) (hN : rs.Nodup)
    (indices : Fin roles → ℕ) (hDistinct : Function.Injective indices) (keys : Fin roles → K)
    (table : List K) (r : Fin roles) (hMem : r ∈ rs) (hi : indices r < table.length) :
    (rs.foldl (fun state r => state.set (indices r) (keys r)) table)[indices r]'(by
      rwa [cvqcPrivate7_nativePadStoreFold_length]) = keys r := by
  induction rs generalizing table with
  | nil => exact (List.not_mem_nil hMem).elim
  | cons j rs ih =>
    let updated := table.set (indices j) (keys j)
    have hI : indices r < updated.length := by simpa [updated] using hi
    change (rs.foldl (fun state r => state.set (indices r) (keys r)) updated)[indices r]'(by
      rwa [cvqcPrivate7_nativePadStoreFold_length]) = _
    rcases List.mem_cons.mp hMem with rfl | hRest
    · have hMiss (k : Fin roles) (hk : k ∈ rs) : indices k ≠ indices r :=
        fun h => (List.nodup_cons.mp hN).1 (hDistinct h ▸ hk)
      exact (cvqcPrivate7_nativePadStoreWrite_apply rs indices keys updated _ hI hMiss).trans (List.getElem_set_self hI)
    · exact ih (List.nodup_cons.mp hN).2 updated hRest hI

theorem nativePadSlotsWrite_read {K : Type*} {roles : ℕ} (indices : Fin roles → ℕ) (hDistinct : Function.Injective indices)
    (keys : Fin roles → K) (table : List K) (r : Fin roles) (hi : indices r < table.length) :
    (nativePadSlotsWrite indices keys table)[indices r]'(by rwa [nativePadSlotsWrite,cvqcPrivate7_nativePadStoreFold_length]) = keys r :=
  cvqcPrivate7_nativePadStoreFold_target _ (List.nodup_finRange roles) indices hDistinct keys table r (List.mem_finRange r) hi

def nativePadStoreWrite {roles : ℕ} (indices : Fin roles → ℕ) (keys : Fin roles → Str)
    (table : List Str) : List Str := nativePadSlotsWrite indices keys table

theorem nativePadStoreWrite_retains {roles : ℕ} (indices : Fin roles → ℕ) (keys : Fin roles → Str)
    (table : List Str) (i : ℕ) (hi : i < table.length) (hMiss : ∀ r, indices r ≠ i) :
    (nativePadStoreWrite indices keys table)[i]'(by rwa [nativePadStoreWrite,nativePadSlotsWrite,cvqcPrivate7_nativePadStoreFold_length]) = table[i] :=
  nativePadSlotsWrite_retains indices keys table i hi hMiss

theorem nativePadStoreWrite_read {roles : ℕ} (indices : Fin roles → ℕ) (hDistinct : Function.Injective indices)
    (keys : Fin roles → Str) (table : List Str) (r : Fin roles) (hi : indices r < table.length) :
    (nativePadStoreWrite indices keys table)[indices r]'(by
      rwa [nativePadStoreWrite,nativePadSlotsWrite,cvqcPrivate7_nativePadStoreFold_length]) = keys r :=
  nativePadSlotsWrite_read indices hDistinct keys table r hi

/-- Write a fixed physical packet group into the private key table. This
updates the same framed table used by later actual replies. -/
theorem nativePadStoreWrite_polytime (roles : ℕ) : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (indices : Fin roles → ℕ) (keys : Fin roles → Str) (table : List Str),
      (∀ r, indices r < table.length) →
      f (tup [tup (List.ofFn fun r => unary (indices r)),tup (List.ofFn keys),tup table]) =
        tup (nativePadStoreWrite indices keys table) := by
  obtain ⟨set,hSet,hs⟩ := framedListSet_polytime
  choose field hField hF using (fun j : Fin 3 => tupField_polytime j)
  choose select hSelect hS using (fun r : Fin roles => tupField_polytime r)
  let headWriters (r : Fin roles) (w : Str) := set (tup [field 2 w,select r (field 0 w),select r (field 1 w)])
  have hHead (r : Fin roles) : PolyTimeComputable (headWriters r) := by
    apply hSet.comp
    apply tuple_polytime [field 2,select r ∘ field 0,select r ∘ field 1]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hField 2
    · exact (hSelect r).comp (hField 0)
    · exact (hSelect r).comp (hField 1)
  have hOne (r : Fin roles) (indices : Fin roles → ℕ) (keys : Fin roles → Str) (table : List Str)
      (hi : indices r < table.length) :
      headWriters r (tup [tup (List.ofFn fun r => unary (indices r)),tup (List.ofFn keys),tup table]) =
        tup (table.set (indices r) (keys r)) := by
    let a : Fin 3 → Str := ![tup (List.ofFn fun r => unary (indices r)),tup (List.ofFn keys),tup table]
    let w := tup (List.ofFn a)
    have h0 : select r (field 0 w) = unary (indices r) :=
      (congrArg (select r) (hF 0 a)).trans (hS r (fun j => unary (indices j)))
    have h1 : select r (field 1 w) = keys r := (congrArg (select r) (hF 1 a)).trans (hS r keys)
    change set (tup [field 2 w,select r (field 0 w),select r (field 1 w)]) = _
    rw [show field 2 w = tup table from hF 2 a,h0,h1,hs _ _ _ hi]
  have hWrite (rs : List (Fin roles)) : ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (indices : Fin roles → ℕ) (keys : Fin roles → Str) (table : List Str),
        (∀ r, indices r < table.length) →
        f (tup [tup (List.ofFn fun r => unary (indices r)),tup (List.ofFn keys),tup table]) =
          tup (rs.foldl (fun state r => state.set (indices r) (keys r)) table) := by
    induction rs with
    | nil =>
      refine ⟨field 2,hField 2,?_⟩
      intro indices keys table _
      exact hF 2 ![tup (List.ofFn fun r => unary (indices r)),tup (List.ofFn keys),tup table]
    | cons r rs ih =>
      obtain ⟨rest,hRest,hr⟩ := ih
      let args (w : Str) := tup [field 0 w,field 1 w,headWriters r w]
      have hArgs : PolyTimeComputable args := by
        apply tuple_polytime [field 0,field 1,headWriters r]
        intro f hf
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
        rcases hf with rfl | rfl | rfl
        · exact hField 0
        · exact hField 1
        · exact hHead r
      refine ⟨rest ∘ args,hRest.comp hArgs,?_⟩
      intro indices keys table hi
      let a : Fin 3 → Str := ![tup (List.ofFn fun r => unary (indices r)),tup (List.ofFn keys),tup table]
      let w := tup (List.ofFn a)
      change rest (tup [field 0 w,field 1 w,headWriters r w]) = _
      rw [show field 0 w = a 0 from hF 0 a,show field 1 w = a 1 from hF 1 a,
        show headWriters r w = tup (table.set (indices r) (keys r)) from hOne r indices keys table (hi r)]
      exact hr indices keys (table.set (indices r) (keys r)) (by simpa using hi)
  exact hWrite (List.finRange roles)

/-- Original packet addresses serve as the keys for sparse verifier state.
An empty entry still uses the original key from its preparation record. -/
theorem nativePadStoreRead_polytime (roles : ℕ) : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (indices : Fin roles → ℕ) (initial : Fin roles → Str) (table : List Str),
      (∀ r, indices r < table.length) →
      f (tup [tup (List.ofFn fun r => unary (indices r)),tup (List.ofFn initial),tup table]) =
        tup (List.ofFn fun r => if (table[indices r]?.getD []).isEmpty then initial r else table[indices r]?.getD []) := by
  obtain ⟨lookup,hLookup,hl⟩ := unaryTupleLookup_polytime
  obtain ⟨select,hSelect,hs⟩ := ifLt (argument (0 : Fin 1)) (constant 1) (constant 0) (constant 1)
  choose field hField hF using (fun j : Fin 3 => tupField_polytime j)
  choose atRole hRole hR using (fun r : Fin roles => tupField_polytime r)
  let current (r : Fin roles) (w : Str) := lookup (tup [atRole r (field 0 w),field 2 w])
  have hCurrent (r : Fin roles) : PolyTimeComputable (current r) :=
    hLookup.comp (((hRole r).comp (hField 0)).tup2 (hField 2))
  let index (r : Fin roles) (w : Str) := select (selfDelim (unary (current r w).length))
  have hIndex (r : Fin roles) : PolyTimeComputable (index r) := hSelect.comp
    (StringTransducers.selfDelim_polytime.comp (unaryLength_polytime.comp (hCurrent r)))
  let read (r : Fin roles) (w : Str) := lookup (tup [index r w,tup [atRole r (field 1 w),current r w]])
  have hRead (r : Fin roles) : PolyTimeComputable (read r) := hLookup.comp
    ((hIndex r).tup2 (((hRole r).comp (hField 1)).tup2 (hCurrent r)))
  refine ⟨fun w => tup ((List.ofFn read).map fun f => f w),tuple_polytime (List.ofFn read) ?_,?_⟩
  · intro f hf
    obtain ⟨r,rfl⟩ := List.mem_ofFn.mp hf
    exact hRead r
  intro indices initial table hIn
  let a : Fin 3 → Str := ![tup (List.ofFn fun r => unary (indices r)),tup (List.ofFn initial),tup table]
  let w := tup (List.ofFn a)
  have hA (j : Fin 3) : field j w = a j := hF j a
  have hAt (r : Fin roles) : read r w =
      (if (table[indices r]?.getD []).isEmpty then initial r else table[indices r]?.getD []) := by
    have hOld : atRole r (field 1 w) = initial r := (congrArg (atRole r) (hA 1)).trans (hR r initial)
    have hAddr : atRole r (field 0 w) = unary (indices r) :=
      (congrArg (atRole r) (hA 0)).trans (hR r (fun j => unary (indices j)))
    let value := table[indices r]'(hIn r)
    have hNow : current r w = value := by
      change lookup (tup [atRole r (field 0 w),field 2 w]) = _
      rw [hAddr,show field 2 w = tup table from hA 2,hl _ _ (hIn r)]
    have hIndex' : index r w = unary (if value.length < 1 then 0 else 1) := by
      change select (selfDelim (unary (current r w).length)) = _
      rw [hNow]
      have hi : selfDelim (unary value.length) = input (![value.length] : Fin 1 → ℕ) := by simp [input,tup]
      rw [hi]
      exact hs ![value.length]
    change lookup (tup [index r w,tup [atRole r (field 1 w),current r w]]) = _
    rw [hIndex',hOld,hNow,List.getElem?_eq_getElem (hIn r)]
    change lookup (tup [unary (if value.length < 1 then 0 else 1),tup [initial r,value]]) =
      if value.isEmpty then initial r else value
    cases value with
    | nil =>
      exact hl [initial r,[]] 0 (by simp)
    | cons b tail =>
      have hLen : ¬ (b :: tail).length < 1 := by simp
      rw [if_neg hLen,hl _ _ (by simp)]
      rfl
  change tup ((List.ofFn read).map fun f => f w) = _
  simp only [List.map_ofFn,Function.comp_def,hAt]

/-- A rejected transition has no updated state. On acceptance, every
packet in the proposed patch is written at its actual physical address. -/
theorem nativePadStoreCommit_polytime (roles : ℕ) : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (indices : Fin roles → ℕ) (patch : Option (Fin roles → Str)) (table : List Str),
      (∀ r, indices r < table.length) →
      f (tup [tup (List.ofFn fun r => unary (indices r)),encOpt (patch.map (tup ∘ List.ofFn)),tup table]) =
        encOpt (patch.map fun keys => tup (nativePadStoreWrite indices keys table)) := by
  obtain ⟨write,hWrite,hw⟩ := nativePadStoreWrite_polytime roles
  obtain ⟨slice,hSlice,hs⟩ := Distillation.rawBitSlice_polytime
  obtain ⟨lookup,hLookup,hl⟩ := unaryTupleLookup_polytime
  obtain ⟨subtract,hSubtract,hd⟩ := sub (argument (0 : Fin 1)) (constant 1)
  choose field hField hF using (fun j : Fin 3 => tupField_polytime j)
  let one := StringTransducers.rewriteBits (unary 1) [] (fun _ => [])
  have hOne : PolyTimeComputable one := StringTransducers.rewriteBits_polytime ..
  let width (w : Str) := subtract (selfDelim (unary (field 1 w).length))
  have hWidth : PolyTimeComputable width := hSubtract.comp
    (StringTransducers.selfDelim_polytime.comp (unaryLength_polytime.comp (hField 1)))
  let payload (w : Str) := slice (tup [field 1 w,one w,width w])
  have hPayload : PolyTimeComputable payload := by
    apply hSlice.comp
    apply tuple_polytime [field 1,one,width]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hField 1
    · exact hOne
    · exact hWidth
  let args (w : Str) := tup [field 0 w,payload w,field 2 w]
  have hArgs : PolyTimeComputable args := by
    apply tuple_polytime [field 0,payload,field 2]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hField 0
    · exact hPayload
    · exact hField 2
  let keep (s : Option Bool) (b : Bool) := s.or (some b)
  let first (w : Str) := unary ((w.foldl keep none).getD false).toNat
  have hFirst : PolyTimeComputable first := FiniteStateReadout.polytime keep (fun s => unary (s.getD false).toNat) none
  have hFirstAt (w : Str) (s : Option Bool) : w.foldl keep s = s.or w.head? := by
    induction w generalizing s with
    | nil => cases s <;> rfl
    | cons b w ih => rw [List.foldl_cons,ih]; cases s <;> rfl
  let reject := StringTransducers.rewriteBits [false] [] (fun _ => [])
  have hReject : PolyTimeComputable reject := StringTransducers.rewriteBits_polytime ..
  let accept := (fun w : Str => true :: w) ∘ write ∘ args
  have hAccept : PolyTimeComputable accept := (StringTransducers.prepend_polytime [true]).comp (hWrite.comp hArgs)
  refine ⟨fun w => lookup (tup [first (field 1 w),tup [reject w,accept w]]),
    hLookup.comp ((hFirst.comp (hField 1)).tup2 (hReject.tup2 hAccept)),?_⟩
  intro indices patch table hi
  let addresses := tup (List.ofFn fun r => unary (indices r))
  let code := encOpt (patch.map (tup ∘ List.ofFn))
  let a : Fin 3 → Str := ![addresses,code,tup table]
  let w := tup (List.ofFn a)
  have hA (j : Fin 3) : field j w = a j := hF j a
  have hCode : field 1 w = code := hA 1
  have hReject' : reject w = [false] := by simp [reject,StringTransducers.rewriteBits]
  have hFlag : first code = unary patch.isSome.toNat := by
    change unary ((code.foldl keep none).getD false).toNat = _
    rw [hFirstAt]
    cases patch <;> rfl
  change lookup (tup [first (field 1 w),tup [reject w,accept w]]) = _
  rw [hCode,hFlag,hReject']
  cases patch with
  | none =>
    change lookup (tup [unary 0,tup [[false],accept w]]) = _
    rw [hl _ _ (by simp)]
    rfl
  | some keys =>
    change lookup (tup [unary 1,tup [[false],accept w]]) = _
    rw [hl _ _ (by simp)]
    let new := tup (List.ofFn keys)
    have hLen : code.length = new.length+1 := rfl
    have hWidth' : width w = unary new.length := by
      change subtract (selfDelim (unary (field 1 w).length)) = _
      rw [hCode,hLen]
      have hInput : selfDelim (unary (new.length+1)) = input (![new.length+1] : Fin 1 → ℕ) := by
        simp [input,tup]
      rw [hInput,hd]
      rfl
    have hOne' : one w = unary 1 := by simp [one,StringTransducers.rewriteBits]
    have hPayload' : payload w = new := by
      change slice (tup [field 1 w,one w,width w]) = _
      rw [hCode,hOne',hWidth',hs _ _ _ (by omega)]
      change new.take new.length = new
      exact List.take_length
    have hArgs' : args w = tup [addresses,new,tup table] := by
      change tup [field 0 w,payload w,field 2 w] = _
      rw [hA,hPayload',hA]
      rfl
    change true :: write (args w) = _
    rw [hArgs',hw _ _ _ hi]
    rfl

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeAuthenticatedBellReply


set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection PauliBinary TriorthogonalCCZ
  HonestSourceEval UnaryTupleArithmetic

/-- A Bell label is available only after both authenticated packet reads
pass. The verifier preserves the X/Z order in the accepted label. -/
def nativeBellLabelCode : Option BellLabel → Str
  | none => [false]
  | some (x,z) => [true,x,z]

private theorem cvqcPrivate8_pairReportDecode_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {v : ℕ} (π : Equiv.Perm (Positions v)) (p q : Pad (Positions v)) (raw : Report v × Report v),
      f (tup [nativeTrapReadoutRequest v .x π p raw.1,nativeTrapReadoutRequest v .z π q raw.2]) =
        nativeBellLabelCode (do
          let x ← MeasurementBasis.decode .x v π p raw.1
          let z ← MeasurementBasis.decode .z v π q raw.2
          return (x,z)) := by
  obtain ⟨decode,hDecode,hd⟩ := nativeTrapReportFromPermutation_polytime
  let pack (w : Str) : Str :=
    if w.length = 4 && w.getD 0 false && w.getD 2 false then [true,w.getD 1 false,w.getD 3 false] else [false]
  obtain ⟨combine,hCombine,hc⟩ := FiniteStateReadout.bounded_polytime 4 pack
  choose field hField hF using (fun j : Fin 2 => tupField_polytime j)
  let a := decode ∘ field 0
  let b := decode ∘ field 1
  refine ⟨fun w => combine (a w ++ b w),hCombine.comp ((hDecode.comp (hField 0)).append (hDecode.comp (hField 1))),?_⟩
  intro v π p q raw
  let x := nativeTrapReadoutRequest v .x π p raw.1
  let z := nativeTrapReadoutRequest v .z π q raw.2
  let w := tup [x,z]
  let xVal := MeasurementBasis.decode .x v π p raw.1
  let zVal := MeasurementBasis.decode .z v π q raw.2
  have hx : a w = encOptBool xVal := (congrArg decode (hF 0 ![x,z])).trans (hd v .x π p raw.1)
  have hz : b w = encOptBool zVal := (congrArg decode (hF 1 ![x,z])).trans (hd v .z π q raw.2)
  change combine (a w ++ b w) = nativeBellLabelCode (do let x ← xVal; let z ← zVal; return (x,z))
  rw [hx,hz,hc _ (by cases xVal <;> cases zVal <;> simp [encOptBool])]
  cases xVal <;> cases zVal <;> rfl

private theorem cvqcPrivate8_bellReadAddressPair_disjoint {pairs : ℕ} {i k : Fin pairs} (h : i ≠ k) (a b : Fin 2) :
    bellReadAddressPair i a ≠ bellReadAddressPair k b :=
  fun e => h (congrArg Prod.fst (finProdFinEquiv.injective e))

private theorem cvqcPrivate8_bellReadWordKeys_away {v pairs : ℕ} (ls : List (Fin pairs)) (keys : RegisterKeys v (pairs*2))
    (i : Fin pairs) (hi : i ∉ ls) (a : Fin 2) :
    runAddressedCnotKeys bellReadAddressPair ls keys (bellReadAddressPair i a) = keys (bellReadAddressPair i a) := by
  induction ls generalizing keys with
  | nil => rfl
  | cons k ls ih =>
    have hk : i ≠ k := fun e => hi (List.mem_cons.mpr (Or.inl e))
    have ht : i ∉ ls := fun e => hi (List.mem_cons_of_mem _ e)
    change runAddressedCnotKeys bellReadAddressPair ls (registerCNOTKeys (bellReadAddressPair k) keys)
      (bellReadAddressPair i a) = _
    rw [ih _ ht]
    exact nativeRegisterCNOTKey_other (bellReadAddressPair k) keys _
      (cvqcPrivate8_bellReadAddressPair_disjoint hk a 0) (cvqcPrivate8_bellReadAddressPair_disjoint hk a 1)

private theorem cvqcPrivate8_bellReadWordKeys_pair {v pairs : ℕ} (ls : List (Fin pairs)) (hls : ls.Nodup)
    (keys : RegisterKeys v (pairs*2)) (i : Fin pairs) (hi : i ∈ ls) :
    let next := runAddressedCnotKeys bellReadAddressPair ls keys
    (next (bellReadAddressPair i 0),next (bellReadAddressPair i 1)) =
      cnotPadUpdate (keys (bellReadAddressPair i 0)) (keys (bellReadAddressPair i 1)) := by
  induction ls generalizing keys with
  | nil => exact (List.not_mem_nil hi).elim
  | cons k ls ih =>
    let updated := registerCNOTKeys (bellReadAddressPair k) keys
    let next := runAddressedCnotKeys bellReadAddressPair ls updated
    change (next (bellReadAddressPair i 0),next (bellReadAddressPair i 1)) = _
    obtain ⟨hAbsent,hTail⟩ := List.nodup_cons.mp hls
    rcases List.mem_cons.mp hi with rfl | hm
    · change (runAddressedCnotKeys bellReadAddressPair ls updated (bellReadAddressPair i 0),
        runAddressedCnotKeys bellReadAddressPair ls updated (bellReadAddressPair i 1)) = _
      rw [cvqcPrivate8_bellReadWordKeys_away _ _ _ hAbsent,cvqcPrivate8_bellReadWordKeys_away _ _ _ hAbsent]
      change (registerCNOTKeys (bellReadAddressPair i) keys (bellReadAddressPair i 0),
        registerCNOTKeys (bellReadAddressPair i) keys (bellReadAddressPair i 1)) = _
      rw [nativeRegisterCNOTKey_control,nativeRegisterCNOTKey_target]
      rfl
    · have hk : i ≠ k := fun e => hAbsent (e ▸ hm)
      have hSame (a : Fin 2) : updated (bellReadAddressPair i a) = keys (bellReadAddressPair i a) :=
        nativeRegisterCNOTKey_other (bellReadAddressPair k) keys _
          (cvqcPrivate8_bellReadAddressPair_disjoint hk a 0) (cvqcPrivate8_bellReadAddressPair_disjoint hk a 1)
      exact (ih hTail updated hm).trans (by rw [hSame 0,hSame 1])

def nativeBellRawPair {v pairs : ℕ} (raw : Qubits ((pairs*2)*(3*7^v))) (i : Fin pairs) : BellRecord v :=
  (nativeRawPacket raw (bellReadAddressPair i 0),nativeRawPacket raw (bellReadAddressPair i 1))

private theorem cvqcPrivate8_nativeBellReplyPair_polytime {pairs : ℕ} (i : Fin pairs) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ {v : ℕ} (π : Equiv.Perm (Positions v)) (keys : RegisterKeys v (pairs*2))
        (raw : Qubits ((pairs*2)*(3*7^v))) (padding : Str),
        let p := keys (bellReadAddressPair i 0)
        let q := keys (bellReadAddressPair i 1)
        let next := runAddressedCnotKeys bellReadAddressPair (List.finRange pairs) keys
        f (tup [unary (7^v),wireList (List.ofFn (flatTrapPermutation π)),nativePacketKeys next,List.ofFn raw ++ padding]) =
          nativeBellLabelCode (decodeBell v π p q (nativeBellRawPair raw i)) := by
  obtain ⟨emitX,hx,hX⟩ := nativePacketReportRequest_polytime (bellReadAddressPair i 0) (bellReadAddressPair i 0) .x
  obtain ⟨emitZ,hz,hZ⟩ := nativePacketReportRequest_polytime (bellReadAddressPair i 1) (bellReadAddressPair i 1) .z
  obtain ⟨decode,hDecode,hd⟩ := cvqcPrivate8_pairReportDecode_polytime
  refine ⟨fun w => decode (tup [emitX w,emitZ w]),hDecode.comp (hx.tup2 hz),?_⟩
  intro v π keys raw padding p q next
  let perm := wireList (List.ofFn (flatTrapPermutation π))
  let w := tup [unary (7^v),perm,nativePacketKeys next,List.ofFn raw ++ padding]
  have hK : (next (bellReadAddressPair i 0),next (bellReadAddressPair i 1)) = cnotPadUpdate p q :=
    cvqcPrivate8_bellReadWordKeys_pair (List.finRange pairs) (List.nodup_finRange pairs) keys i (List.mem_finRange i)
  change decode (tup [emitX w,emitZ w]) = _
  rw [show emitX w = _ from hX π next raw padding,show emitZ w = _ from hZ π next raw padding]
  refine (hd π (next (bellReadAddressPair i 0)) (next (bellReadAddressPair i 1)) (nativeBellRawPair raw i)).trans ?_
  have h0 := congrArg Prod.fst hK
  have h1 := congrArg Prod.snd hK
  change nativeBellLabelCode (do
    let x ← MeasurementBasis.decode .x v π (next (bellReadAddressPair i 0)) (nativeBellRawPair raw i).1
    let z ← MeasurementBasis.decode .z v π (next (bellReadAddressPair i 1)) (nativeBellRawPair raw i).2
    return (x,z)) = _
  change next (bellReadAddressPair i 0) = (cnotPadUpdate p q).1 at h0
  change next (bellReadAddressPair i 1) = (cnotPadUpdate p q).2 at h1
  rw [h0,h1]
  rfl

/-- Each original X/Z pair is decoded with its actual input pads. All
individual rejection flags are retained for the adaptive verifier. -/
theorem nativeBellReadReply_polytime (pairs : ℕ) : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {v : ℕ} (π : Equiv.Perm (Positions v)) (keys : RegisterKeys v (pairs*2))
      (raw : Qubits ((pairs*2)*(3*7^v))) (padding : Str),
      f (tup [unary (7^v),wireList (List.ofFn (flatTrapPermutation π)),nativePacketKeys keys,List.ofFn raw ++ padding]) =
        tup (List.ofFn fun i : Fin pairs => nativeBellLabelCode (decodeBell v π
          (keys (bellReadAddressPair i 0)) (keys (bellReadAddressPair i 1)) (nativeBellRawPair raw i))) := by
  obtain ⟨update,hUpdate,hu⟩ := nativePacketCNOTWordKeys_polytime ((List.finRange pairs).map bellReadAddressPair)
  obtain ⟨width,hWidth,hw⟩ := mul (constant 3) (argument (0 : Fin 1))
  choose record hRecord hR using (fun i : Fin pairs => cvqcPrivate8_nativeBellReplyPair_polytime i)
  choose field hField hF using (fun j : Fin 4 => tupField_polytime j)
  let put := selfDelim ∘ field 0
  let bank (w : Str) := update (tup [width (put w),field 2 w])
  have hBank : PolyTimeComputable bank := hUpdate.comp
    ((hWidth.comp (StringTransducers.selfDelim_polytime.comp (hField 0))).tup2 (hField 2))
  let fs := [field 0,field 1,bank,field 3]
  let args (w : Str) := tup (fs.map fun f => f w)
  have hArgs : PolyTimeComputable args := by
    apply tuple_polytime fs
    intro f hf
    simp only [fs,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact hField 0
    · exact hField 1
    · exact hBank
    · exact hField 3
  let rows (w : Str) := tup ((List.ofFn record).map fun f => f w)
  have hRows : PolyTimeComputable rows := by
    apply tuple_polytime
    intro f hf
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hf
    exact hRecord i
  refine ⟨rows ∘ args,hRows.comp hArgs,?_⟩
  intro v π keys raw padding
  let perm := wireList (List.ofFn (flatTrapPermutation π))
  let bits := List.ofFn raw ++ padding
  let a : Fin 4 → Str := ![unary (7^v),perm,nativePacketKeys keys,bits]
  let w := tup (List.ofFn a)
  let next := runAddressedCnotKeys bellReadAddressPair (List.finRange pairs) keys
  have hA (j : Fin 4) : field j w = a j := hF j a
  have hPut' : put w = input (![7^v] : Fin 1 → ℕ) := by
    change selfDelim (field 0 w) = _
    rw [hA]
    simp [input,tup,a]
  have hB : bank w = nativePacketKeys next := by
    change update (tup [width (put w),field 2 w]) = _
    rw [hPut',hw,hA]
    refine (hu keys).trans (congrArg nativePacketKeys ?_)
    simp only [next,runAddressedCnotKeys,List.foldl_map,id_eq]
  have hArgs' : args w = tup [unary (7^v),perm,nativePacketKeys next,bits] := by
    change tup [field 0 w,field 1 w,bank w,field 3 w] = _
    rw [hA,hA,hA,hB]
    rfl
  change tup ((List.ofFn record).map fun f => f (args w)) = _
  rw [hArgs',List.map_ofFn]
  apply congrArg (tup ∘ List.ofFn)
  funext i
  exact hR i π keys raw padding

/-- The aggregate Bell check succeeds precisely when each original pair
has an authenticated X/Z result. -/
theorem nativeBellLabelTableAccepted_polytime (pairs : ℕ) : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ labels : Fin pairs → Option BellLabel,
      f (tup (List.ofFn fun i => nativeBellLabelCode (labels i))) = [decide (∀ i, (labels i).isSome)] := by
  obtain ⟨flag,hFlag,hf⟩ := FiniteStateReadout.bounded_polytime 3 (fun w : Str => [w.getD 0 false])
  obtain ⟨flags,hFlags,hs⟩ := StackMachineComposition.TupleMap.map_polytime hFlag
  let accept (w : Str) := [w.foldl Bool.and true]
  have hAccept : PolyTimeComputable accept := FiniteStateReadout.polytime Bool.and (fun b => [b]) true
  refine ⟨accept ∘ flags,hAccept.comp hFlags,?_⟩
  intro labels
  have hAt (b : Option BellLabel) : flag (nativeBellLabelCode b) = [b.isSome] := by
    rw [hf _ (by cases b <;> simp [nativeBellLabelCode])]
    cases b <;> rfl
  have hFlags' : flags (tup (List.ofFn fun i => nativeBellLabelCode (labels i))) =
      List.ofFn fun i => (labels i).isSome := by
    rw [hs,List.ofFn_eq_map,List.flatMap_map]
    simp only [hAt,List.ofFn_eq_map,← List.map_eq_flatMap]
  have hFold (w : Str) (b : Bool) : w.foldl Bool.and b = (b && w.all id) := by
    induction w generalizing b with
    | nil => simp
    | cons a w ih => simp [ih,Bool.and_assoc]
  change accept (flags (tup (List.ofFn fun i => nativeBellLabelCode (labels i)))) = _
  rw [hFlags']
  change [((List.ofFn fun i => (labels i).isSome).foldl Bool.and true)] = _
  simp only [hFold,Bool.true_and]
  apply congrArg (fun b : Bool => [b])
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq,List.all_eq_true]
  constructor
  · intro h i
    exact h _ (List.mem_ofFn.mpr ⟨i,rfl⟩)
  · intro h a ha
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
    exact h i

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeLogicalFrame


set_option autoImplicit false
set_option maxHeartbeats 1900000

namespace QSampVerif.TrapCode

open QAlgorithms QAlgorithms.Complexity PauliBinary TriorthogonalCCZ HonestSourceEval UnaryTupleArithmetic

private theorem cvqcPrivate9_unaryMember_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (i : ℕ) (xs : List ℕ), f (tup [unary i,tup (xs.map unary)]) = [decide (i ∈ xs)] := by
  let left := argument (0 : Fin 2)
  let right := argument (1 : Fin 2)
  obtain ⟨equal,hEqual,he⟩ := ifLt left right (constant 0)
    (ifLt right left (constant 0) (constant 1))
  obtain ⟨flag,hFlag,hf⟩ := FiniteStateReadout.bounded_polytime 1 (fun w : Str => [w.length = 1])
  obtain ⟨map,hMap,hm⟩ := StackMachineComposition.TupleMap.map_polytime (hFlag.comp hEqual)
  obtain ⟨share,hShare,hs⟩ := TupleSharedHeader.prependHeader_polytime
  choose field hField hF using (fun j : Fin 2 => tupField_polytime j)
  let any (w : Str) := [w.foldl Bool.or false]
  have hAny : PolyTimeComputable any := FiniteStateReadout.polytime Bool.or (fun b => [b]) false
  let args (w : Str) := selfDelim (field 0 w) ++ field 1 w
  have hArgs : PolyTimeComputable args := (StringTransducers.selfDelim_polytime.comp (hField 0)).append (hField 1)
  refine ⟨any ∘ map ∘ share ∘ args,hAny.comp (hMap.comp (hShare.comp hArgs)),?_⟩
  intro i xs
  let w := tup [unary i,tup (xs.map unary)]
  have h0 : field 0 w = unary i := hF 0 ![unary i,tup (xs.map unary)]
  have h1 : field 1 w = tup (xs.map unary) := hF 1 ![unary i,tup (xs.map unary)]
  have hAt (j : ℕ) : flag (equal (tup [unary i,unary j])) = [decide (i = j)] := by
    have hRequest : tup [unary i,unary j] = input (![i,j] : Fin 2 → ℕ) := rfl
    rw [hRequest,he]
    change flag (unary (if i < j then 0 else if j < i then 0 else 1)) = _
    by_cases h : i = j
    · subst j
      simp only [lt_self_iff_false,if_false]
      rw [hf _ (by decide)]
      rfl
    · by_cases hl : i < j
      · rw [if_pos hl,hf _ (by decide)]
        simp [h,unary]
      · rw [if_neg hl,if_pos (by omega),hf _ (by decide)]
        simp [h,unary]
  change any (map (share (selfDelim (field 0 w) ++ field 1 w))) = _
  rw [h0,h1,hs,hm,List.flatMap_map,List.flatMap_map]
  change any (xs.flatMap fun j => flag (equal (tup [unary i,unary j]))) = _
  rw [List.flatMap_congr (fun j _ => hAt j)]
  have hAnySpec (ws : Str) (a : Bool) : ws.foldl Bool.or a = (a || ws.any id) := by
    induction ws generalizing a with
    | nil => simp
    | cons b ws ih => simp [ih,Bool.or_assoc]
  simp only [any,hAnySpec,Bool.false_or]
  apply congrArg (fun b : Bool => [b])
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true,List.mem_flatMap,List.mem_singleton,decide_eq_true_eq,id_eq]
  constructor
  · rintro ⟨b,⟨j,hj,rfl⟩,h⟩
    exact (of_decide_eq_true h).symm ▸ hj
  · intro h
    exact ⟨true,⟨i,h,(decide_eq_true rfl).symm⟩,rfl⟩

private theorem cvqcPrivate9_dataBin_mem {v : ℕ} (π : Equiv.Perm (Positions v)) (i : Fin (3*7^v)) :
    i.val ∈ (List.ofFn (trapBinAddress π 0)).map Fin.val ↔ ((π.symm (finProdFinEquiv.symm i)).1 = 0) := by
  constructor
  · intro hi
    obtain ⟨a,ha,he⟩ := List.mem_map.mp hi
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp ha
    have h := Fin.ext he
    change finProdFinEquiv (π (0,j)) = i at h
    rw [← h,Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  · intro h
    let pos := π.symm (finProdFinEquiv.symm i)
    have hPos : (0,pos.2) = pos := Prod.ext h.symm rfl
    apply List.mem_map.mpr
    refine ⟨trapBinAddress π 0 pos.2,List.mem_ofFn.mpr ⟨pos.2,rfl⟩,?_⟩
    change (finProdFinEquiv (π (0,pos.2))).val = i.val
    rw [hPos]
    change (finProdFinEquiv (π (π.symm (finProdFinEquiv.symm i)))).val = i.val
    rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply]

/-- A logical correction toggles precisely the original physical data bin
under the private permutation, leaving every trap coordinate's key intact. -/
theorem nativeLogicalPhysicalMask_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {v : ℕ} (π : Equiv.Perm (Positions v)) (b : Bool),
      f (tup [unary (7^v),wireList (List.ofFn (flatTrapPermutation π)),[b]]) =
        wordStr (flatTrapReport (logicalPhysicalMask π b)) := by
  obtain ⟨member,hMember,hm⟩ := cvqcPrivate9_unaryMember_polytime
  obtain ⟨dataBin,hDataBin,hd⟩ := trapBinAddress_polytime
  obtain ⟨width,hWidth,hw⟩ := mul (constant 3) (argument (0 : Fin 1))
  obtain ⟨gate,hGate,hg⟩ := FiniteStateReadout.bounded_polytime 2
    (fun w : Str => [w.getD 0 false && w.getD 1 false])
  choose field hField hF using (fun j : Fin 3 => tupField_polytime j)
  choose pair hPair hP using (fun j : Fin 2 => tupField_polytime j)
  let haveAddr (w : Str) := member (tup [pair 1 w,pair 0 (pair 0 w)])
  let enable := pair 1 ∘ pair 0
  let emit (w : Str) := gate (enable w ++ haveAddr w)
  have hEmit : PolyTimeComputable emit := hGate.comp
    (((hPair 1).comp (hPair 0)).append (hMember.comp ((hPair 1).tup2 ((hPair 0).comp (hPair 0)))))
  obtain ⟨loop,hLoop,hl⟩ := NativeTemplateStream.indexedRows_polytime hEmit
  let zero := StringTransducers.rewriteBits [] [] (fun _ => [])
  have hZero : PolyTimeComputable zero := StringTransducers.rewriteBits_polytime ..
  let dataArg (w : Str) := tup [field 1 w,field 0 w,zero w]
  have hDataArg : PolyTimeComputable dataArg := by
    apply tuple_polytime [field 1,field 0,zero]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hField 1
    · exact hField 0
    · exact hZero
  let header (w : Str) := tup [dataBin (dataArg w),field 2 w]
  have hHeader : PolyTimeComputable header := (hDataBin.comp hDataArg).tup2 (hField 2)
  let count := width ∘ selfDelim ∘ field 0
  have hCount : PolyTimeComputable count := hWidth.comp (StringTransducers.selfDelim_polytime.comp (hField 0))
  refine ⟨fun w => loop (tup [header w,count w]),hLoop.comp (hHeader.tup2 hCount),?_⟩
  intro v π b
  let n := 3*7^v
  let perm := wireList (List.ofFn (flatTrapPermutation π))
  let a : Fin 3 → Str := ![unary (7^v),perm,[b]]
  let w := tup (List.ofFn a)
  let addrs := (List.ofFn (trapBinAddress π 0)).map Fin.val
  let fields := tup (addrs.map unary)
  let initial := tup [fields,[b]]
  have hA (j : Fin 3) : field j w = a j := hF j a
  have hH : header w = initial := by
    have hz : zero w = unary 0 := by simp [zero,unary,StringTransducers.rewriteBits]
    change tup [dataBin (tup [field 1 w,field 0 w,zero w]),field 2 w] = _
    rw [hA,hA,hA,hz]
    change tup [dataBin (tup [perm,unary (7^v),unary 0]),[b]] = _
    rw [show dataBin (tup [perm,unary (7^v),unary 0]) = wireList (List.ofFn (trapBinAddress π 0)) from hd v π 0]
    simp only [initial,fields,addrs,wireList,List.map_map,Function.comp_def]
  have hCount' : count w = unary n := by
    change width (selfDelim (field 0 w)) = _
    rw [hA]
    change width (selfDelim (unary (7^v))) = _
    have hIn : selfDelim (unary (7^v)) = input (![7^v] : Fin 1 → ℕ) := by simp [input,tup]
    rw [hIn,hw]
    rfl
  have hItem (i : Fin n) : emit (tup [initial,unary i.val]) =
      [decide (flatTrapReport (logicalPhysicalMask π b) i = 1)] := by
    let row := tup [initial,unary i.val]
    have h0 : pair 0 row = initial := hP 0 ![initial,unary i.val]
    have h1 : pair 1 row = unary i.val := hP 1 ![initial,unary i.val]
    have hData : pair 0 initial = fields := hP 0 ![fields,[b]]
    have hB : pair 1 initial = [b] := hP 1 ![fields,[b]]
    change gate (pair 1 (pair 0 row) ++ member (tup [pair 1 row,pair 0 (pair 0 row)])) = _
    rw [h0,h1,hData,hB,show member (tup [unary i.val,fields]) = [decide (i.val ∈ addrs)] from hm _ _,hg _ (by simp)]
    have he := cvqcPrivate9_dataBin_mem π i
    change (i.val ∈ addrs ↔ _) at he
    change [b && decide (i.val ∈ addrs)] = [decide (flatTrapReport (logicalPhysicalMask π b) i = 1)]
    simp only [he,flatTrapReport,logicalPhysicalMask,Function.comp_def,dataMask]
    cases b
    · simp
    · by_cases h : (π.symm (finProdFinEquiv.symm i)).1 = 0 <;> simp_all
  change loop (tup [header w,count w]) = _
  rw [hH,hCount',hl,← TicketRows.finRange_values,List.flatMap_map]
  change (List.finRange n).flatMap (fun i => emit (tup [initial,unary i.val])) = _
  rw [List.flatMap_congr (fun i _ => hItem i),wordStr,List.ofFn_eq_map,List.map_eq_flatMap]

/-- Absorb the authenticated Bell or direct-read Pauli correction in the
live ciphertext's original private key, without another prover gate. -/
theorem nativeAbsorbLogicalFrame_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {v : ℕ} (π : Equiv.Perm (Positions v)) (key : Pad (Positions v)) (x z : Bool),
      f (tup [unary (7^v),wireList (List.ofFn (flatTrapPermutation π)),nativePacketKey key,[x],[z]]) =
        nativePacketKey (absorbLogicalFrame π key x z) := by
  obtain ⟨mask,hMask,hm⟩ := nativeLogicalPhysicalMask_polytime
  obtain ⟨addWord,hAddWord,ha⟩ := alignedWordSum_polytime
  obtain ⟨width,hWidth,hw⟩ := mul (constant 3) (argument (0 : Fin 1))
  choose field hField hF using (fun j : Fin 5 => tupField_polytime j)
  choose pair hPair hP using (fun j : Fin 2 => tupField_polytime j)
  let digit (j : Fin 2) : Fin 5 := ⟨3+j.val,by have := j.isLt; omega⟩
  let correction (j : Fin 2) (w : Str) := mask (tup [field 0 w,field 1 w,field (digit j) w])
  have hCorrection (j : Fin 2) : PolyTimeComputable (correction j) := by
    apply hMask.comp
    apply tuple_polytime [field 0,field 1,field (digit j)]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl <;> exact hField _
  let old (j : Fin 2) := pair j ∘ field 2
  let count := width ∘ selfDelim ∘ field 0
  have hCount : PolyTimeComputable count := hWidth.comp (StringTransducers.selfDelim_polytime.comp (hField 0))
  let axis (j : Fin 2) (w : Str) := addWord (tup [count w,old j w,correction j w])
  have hAxis (j : Fin 2) : PolyTimeComputable (axis j) := by
    apply hAddWord.comp
    apply tuple_polytime [count,old j,correction j]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hCount
    · exact (hPair j).comp (hField 2)
    · exact hCorrection j
  refine ⟨fun w => tup [axis 0 w,axis 1 w],(hAxis 0).tup2 (hAxis 1),?_⟩
  intro v π key x z
  let perm := wireList (List.ofFn (flatTrapPermutation π))
  let a : Fin 5 → Str := ![unary (7^v),perm,nativePacketKey key,[x],[z]]
  let w := tup (List.ofFn a)
  have hA (j : Fin 5) : field j w = a j := hF j a
  have hCnt : count w = unary (3*7^v) := by
    change width (selfDelim (field 0 w)) = _
    rw [hA]
    change width (selfDelim (unary (7^v))) = _
    have hIn : selfDelim (unary (7^v)) = input (![7^v] : Fin 1 → ℕ) := by simp [input,tup]
    rw [hIn,hw]
    rfl
  have hOld0 : old 0 w = wordStr (flatTrapReport key.x) :=
    (congrArg (pair 0) (hA 2)).trans (hP 0 ![wordStr (flatTrapReport key.x),wordStr (flatTrapReport key.z)])
  have hOld1 : old 1 w = wordStr (flatTrapReport key.z) :=
    (congrArg (pair 1) (hA 2)).trans (hP 1 ![wordStr (flatTrapReport key.x),wordStr (flatTrapReport key.z)])
  have hFix (j : Fin 2) : correction j w = wordStr (flatTrapReport (logicalPhysicalMask π (![x,z] j))) := by
    change mask (tup [field 0 w,field 1 w,field (digit j) w]) = _
    rw [hA,hA,hA]
    fin_cases j
    · exact hm π x
    · exact hm π z
  change tup [addWord (tup [count w,old 0 w,correction 0 w]),addWord (tup [count w,old 1 w,correction 1 w])] = _
  rw [hCnt,hOld0,hOld1,hFix,hFix,ha,ha]
  rfl

end QSampVerif.TrapCode

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeAuthenticatedHadamardReply


set_option autoImplicit false
set_option maxHeartbeats 1900000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity TrapCode PauliBinary TriorthogonalCCZ
  HonestSourceEval UnaryTupleArithmetic

/-- A successful Hadamard Bell report updates the key of the second
resource packet in place. A rejected report has no live output key. -/
theorem nativeHadamardBellFrame_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {v : ℕ} (π : Equiv.Perm (Positions v)) (key : Pad (Positions v)) (label : Option BellLabel),
      f (tup [unary (7^v),wireList (List.ofFn (flatTrapPermutation π)),nativePacketKey key,nativeBellLabelCode label]) =
        encOpt (label.map fun b => nativePacketKey (absorbLogicalFrame π key b.1 b.2)) := by
  obtain ⟨applyFrame,hFrame,hf⟩ := nativeAbsorbLogicalFrame_polytime
  obtain ⟨pick,hPick,hp⟩ := unaryTupleLookup_polytime
  obtain ⟨present,hPresent,hpr⟩ := FiniteStateReadout.bounded_polytime 3
    (fun w : Str => unary (w.getD 0 false).toNat)
  choose bit hBit hB using (fun j : Fin 2 => FiniteStateReadout.bounded_polytime 3
    (fun w : Str => [w.getD (1+j.val) false]))
  choose field hField hF using (fun j : Fin 4 => tupField_polytime j)
  let bitX := bit 0 ∘ field 3
  let bitZ := bit 1 ∘ field 3
  let fs := [field 0,field 1,field 2,bitX,bitZ]
  let args (w : Str) := tup (fs.map fun f => f w)
  have hArgs : PolyTimeComputable args := by
    apply tuple_polytime fs
    intro f hf'
    simp only [fs,List.mem_cons,List.not_mem_nil,or_false] at hf'
    rcases hf' with rfl | rfl | rfl | rfl | rfl
    · exact hField 0
    · exact hField 1
    · exact hField 2
    · exact (hBit 0).comp (hField 3)
    · exact (hBit 1).comp (hField 3)
  let reject := StringTransducers.rewriteBits [false] [] (fun _ => [])
  have hReject : PolyTimeComputable reject := StringTransducers.rewriteBits_polytime ..
  let accept := (fun w : Str => true :: w) ∘ applyFrame ∘ args
  have hAccept : PolyTimeComputable accept := (StringTransducers.prepend_polytime [true]).comp (hFrame.comp hArgs)
  refine ⟨fun w => pick (tup [present (field 3 w),tup [reject w,accept w]]),
    hPick.comp ((hPresent.comp (hField 3)).tup2 (hReject.tup2 hAccept)),?_⟩
  intro v π key label
  let perm := wireList (List.ofFn (flatTrapPermutation π))
  let a : Fin 4 → Str := ![unary (7^v),perm,nativePacketKey key,nativeBellLabelCode label]
  let w := tup (List.ofFn a)
  have hA (j : Fin 4) : field j w = a j := hF j a
  have hCode : field 3 w = nativeBellLabelCode label := hA 3
  have hReject' : reject w = [false] := by simp [reject,StringTransducers.rewriteBits]
  change pick (tup [present (field 3 w),tup [reject w,accept w]]) = _
  rw [hCode,hReject']
  cases label with
  | none =>
    rw [hpr _ (by decide)]
    change pick (tup [unary 0,tup [[false],accept w]]) = _
    rw [hp _ _ (by simp)]
    rfl
  | some b =>
    have hBitX : bitX w = [b.1] := by
      change bit 0 (field 3 w) = _
      rw [hCode,hB _ _ (by simp [nativeBellLabelCode])]
      rfl
    have hBitZ : bitZ w = [b.2] := by
      change bit 1 (field 3 w) = _
      rw [hCode,hB _ _ (by simp [nativeBellLabelCode])]
      rfl
    have hArgs' : args w = tup [unary (7^v),perm,nativePacketKey key,[b.1],[b.2]] := by
      change tup [field 0 w,field 1 w,field 2 w,bitX w,bitZ w] = _
      rw [hA,hA,hA,hBitX,hBitZ]
      rfl
    rw [hpr _ (by simp [nativeBellLabelCode])]
    change pick (tup [unary 1,tup [[false],accept w]]) = _
    rw [hp _ _ (by simp)]
    change true :: applyFrame (args w) = _
    rw [hArgs',hf]
    rfl

/-- The actual Hadamard consumption reads the original data and first
resource packet. The second resource's physical wire is the live output. -/
theorem nativeHadamardReadReply_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {v : ℕ} (π : Equiv.Perm (Positions v)) (input first second : Pad (Positions v))
      (raw : Qubits (2*(3*7^v))) (padding : Str),
      f (tup [unary (7^v),wireList (List.ofFn (flatTrapPermutation π)),nativePacketKeys ![input,first],
        nativePacketKey second,List.ofFn raw ++ padding]) =
        encOpt ((decodeBell v π input first (nativeBellRawPair (pairs := 1) raw 0)).map
          fun b => nativePacketKey (absorbLogicalFrame π second b.1 b.2)) := by
  obtain ⟨bell,hBell,hb⟩ := nativeBellReadReply_polytime 1
  obtain ⟨frame,hFrame,hf⟩ := nativeHadamardBellFrame_polytime
  obtain ⟨label,hLabel,hl⟩ := tupField_polytime (0 : Fin 1)
  choose field hField hF using (fun j : Fin 5 => tupField_polytime j)
  let bellArgs (w : Str) := tup [field 0 w,field 1 w,field 2 w,field 4 w]
  have hBellArgs : PolyTimeComputable bellArgs := by
    apply tuple_polytime [field 0,field 1,field 2,field 4]
    intro f hf'
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf'
    rcases hf' with rfl | rfl | rfl | rfl <;> exact hField _
  let outcome := label ∘ bell ∘ bellArgs
  let frameArgs (w : Str) := tup [field 0 w,field 1 w,field 3 w,outcome w]
  have hFrameArgs : PolyTimeComputable frameArgs := by
    apply tuple_polytime [field 0,field 1,field 3,outcome]
    intro f hf'
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf'
    rcases hf' with rfl | rfl | rfl | rfl
    · exact hField 0
    · exact hField 1
    · exact hField 3
    · exact hLabel.comp (hBell.comp hBellArgs)
  refine ⟨frame ∘ frameArgs,hFrame.comp hFrameArgs,?_⟩
  intro v π input first second raw padding
  let perm := wireList (List.ofFn (flatTrapPermutation π))
  let keys : RegisterKeys v 2 := ![input,first]
  let bits := List.ofFn raw ++ padding
  let a : Fin 5 → Str := ![unary (7^v),perm,nativePacketKeys keys,nativePacketKey second,bits]
  let w := tup (List.ofFn a)
  let result := decodeBell v π input first (nativeBellRawPair (pairs := 1) raw 0)
  have hA (j : Fin 5) : field j w = a j := hF j a
  have hArgs : bellArgs w = tup [unary (7^v),perm,nativePacketKeys keys,bits] := by
    change tup [field 0 w,field 1 w,field 2 w,field 4 w] = _
    rw [hA,hA,hA,hA]
    rfl
  have hOut : outcome w = nativeBellLabelCode result := by
    change label (bell (bellArgs w)) = _
    rw [hArgs,show bell (tup [unary (7^v),perm,nativePacketKeys keys,bits]) = _ from hb π keys raw padding,hl]
    rfl
  change frame (tup [field 0 w,field 1 w,field 3 w,outcome w]) = _
  rw [hA,hA,hA,hOut]
  exact hf π second result

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeControlledCNOTFrame


set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace QSampVerif.GardenHose

open QAlgorithms QAlgorithms.Complexity PauliBinary TrapCode HonestSourceEval UnaryTupleArithmetic
  TriorthogonalCCZ

/-- Address in the first or second Bell layer, followed by its track and
wire. The upper output always uses the input's original upper correction. -/
private abbrev cvqcPrivate11_BellAddress := Bool × Bool × Fin 2

private def cvqcPrivate11_bellAddressIndex (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (track : Fin 4 ≃ Bool × Fin 2)
    (a : cvqcPrivate11_BellAddress) : Fin 8 :=
  split.symm (if a.1 then .inr (track.symm a.2) else .inl (track.symm a.2))

private def cvqcPrivate11_bellAxis (phase : Bool) (b : BellLabel) : Bool := if phase then b.1 else b.2

/-- Two Bell outcomes are always added. The active CNOT track contributes
one extra outcome to the phase on its control or the shift on its target. -/
private def cvqcPrivate11_cnotCorrectionSources (c phase side : Bool) (wire : Fin 2) : cvqcPrivate11_BellAddress × cvqcPrivate11_BellAddress × Option cvqcPrivate11_BellAddress :=
  ((true, xor side c, wire),(false,side,wire),
    if side ≠ c ∧ wire = (if phase then 0 else 1) then some (false,side,if phase then 1 else 0) else none)

private def cvqcPrivate11_cnotCorrectionBit (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (track : Fin 4 ≃ Bool × Fin 2)
    (c phase side : Bool) (wire : Fin 2) (labels : Fin 8 → BellLabel) : Bool :=
  let sites := cvqcPrivate11_cnotCorrectionSources c phase side wire
  let bit (a : cvqcPrivate11_BellAddress) := cvqcPrivate11_bellAxis phase (labels (cvqcPrivate11_bellAddressIndex split track a))
  xor (bit sites.1) (xor (bit sites.2.1) ((sites.2.2.map bit).getD false))

private def cvqcPrivate11_padDigit (a : Bool) : ZMod 2 := if a then 1 else 0

private theorem cvqcPrivate11_bitsEquiv_symm_digit {n : ℕ} (x : Qubits n) (i : Fin n) :
    (bitsEquiv n).symm x i = cvqcPrivate11_padDigit (x i) := rfl

private theorem cvqcPrivate11_digit_sum (a b : Bool) : decide (cvqcPrivate11_padDigit a + cvqcPrivate11_padDigit b = 1) = xor a b := by decide +revert
private theorem cvqcPrivate11_digit_sum_three (a b c : Bool) :
    decide (cvqcPrivate11_padDigit a + (cvqcPrivate11_padDigit b + cvqcPrivate11_padDigit c) = 1) = xor a (xor b c) := by decide +revert

private theorem cvqcPrivate11_controlledCNOTFrameBits_eq (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (track : Fin 4 ≃ Bool × Fin 2) (labels : Fin 8 → BellLabel) (c phase side : Bool) (wire : Fin 2) :
    let i := layerReports track (splitLayerLabels split labels).1
    let o := layerReports track (splitLayerLabels split labels).2
    let frames := gadgetOutputFrames cnotFrameUpdate c i o
    cvqcPrivate11_cnotCorrectionBit split track c phase side wire labels =
      trackBitsEquiv track (if phase then frames.1 else frames.2) (track.symm (side,wire)) := by
  dsimp only
  cases c <;> cases phase <;> cases side <;> fin_cases wire <;>
    simp [cvqcPrivate11_cnotCorrectionBit,cvqcPrivate11_cnotCorrectionSources,cvqcPrivate11_bellAxis,cvqcPrivate11_bellAddressIndex,gadgetOutputFrames,
      upperReports,lowerReports,cnotFrameUpdate,bundleCNOTWord,addFrame,
      trackBitsEquiv,trackWordEquiv,layerReports,splitLayerLabels,bitsOfZMod,cvqcPrivate11_bitsEquiv_symm_digit,
      Matrix.vecHead,Matrix.vecTail,cvqcPrivate11_digit_sum,cvqcPrivate11_digit_sum_three]

private theorem cvqcPrivate11_controlledCNOTCorrectionBit_polytime (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (track : Fin 4 ≃ Bool × Fin 2) (c phase side : Bool) (wire : Fin 2) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ labels : Fin 8 → BellLabel,
      f (tup (List.ofFn fun i => nativeBellLabelCode (some (labels i)))) =
        [cvqcPrivate11_cnotCorrectionBit split track c phase side wire labels] := by
  let sites := cvqcPrivate11_cnotCorrectionSources c phase side wire
  let pickBit (w : Str) : Str := [w.getD (if phase then 1 else 2) false]
  obtain ⟨bit,hBit,hb⟩ := FiniteStateReadout.bounded_polytime 3 pickBit
  obtain ⟨parity,hParity,hp⟩ := FiniteStateReadout.bounded_polytime 3
    (fun w : Str => [xor (w.getD 0 false) (xor (w.getD 1 false) (w.getD 2 false))])
  choose field hField hF using (fun j : Fin 8 => tupField_polytime j)
  let read (a : cvqcPrivate11_BellAddress) := bit ∘ field (cvqcPrivate11_bellAddressIndex split track a)
  have hRead (a : cvqcPrivate11_BellAddress) : PolyTimeComputable (read a) := hBit.comp (hField _)
  let zero := StringTransducers.rewriteBits [false] [] (fun _ => [])
  have hZero : PolyTimeComputable zero := StringTransducers.rewriteBits_polytime ..
  let extra := (sites.2.2.map read).getD zero
  have hExtra : PolyTimeComputable extra := by
    dsimp only [extra]
    cases sites.2.2 with
    | none => exact hZero
    | some a => exact hRead a
  refine ⟨fun w => parity (read sites.1 w ++ read sites.2.1 w ++ extra w),
    hParity.comp (((hRead sites.1).append (hRead sites.2.1)).append hExtra),?_⟩
  intro labels
  let table (j : Fin 8) := nativeBellLabelCode (some (labels j))
  let w := tup (List.ofFn table)
  let readValue (a : cvqcPrivate11_BellAddress) := cvqcPrivate11_bellAxis phase (labels (cvqcPrivate11_bellAddressIndex split track a))
  have hAt (a : cvqcPrivate11_BellAddress) : read a w = [readValue a] := by
    change bit (field (cvqcPrivate11_bellAddressIndex split track a) w) = _
    rw [hF _ table,hb _ (by simp [table,nativeBellLabelCode])]
    cases phase <;> rfl
  have hEx : extra w = [(sites.2.2.map readValue).getD false] := by
    dsimp only [extra]
    cases h : sites.2.2 with
    | none => simp [zero,StringTransducers.rewriteBits]
    | some a => exact hAt a
  change parity (read sites.1 w ++ read sites.2.1 w ++ extra w) = _
  rw [hAt,hAt,hEx,hp _ (by simp)]
  rfl

/-- All four output keys use the original controlled-CNOT frame, with the
phase and shift outcomes applied to their corresponding Pauli masks. -/
theorem nativeControlledCNOTKeys_polytime (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (track : Fin 4 ≃ Bool × Fin 2)
    (c : Bool) : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {v : ℕ} (π : Equiv.Perm (Positions v)) (keys : RegisterKeys v 4) (labels : Fin 8 → BellLabel),
      let i := layerReports track (splitLayerLabels split labels).1
      let o := layerReports track (splitLayerLabels split labels).2
      f (tup [unary (7^v),wireList (List.ofFn (flatTrapPermutation π)),nativePacketKeys keys,
        tup (List.ofFn fun j => nativeBellLabelCode (some (labels j)))]) =
        nativePacketKeys (updateOutputKeys track π keys (gadgetOutputFrames cnotFrameUpdate c i o)) := by
  obtain ⟨frame,hFrame,hf⟩ := nativeAbsorbLogicalFrame_polytime
  choose correction hCorrection hC using (fun (a : Bool) (j : Fin 4) =>
    cvqcPrivate11_controlledCNOTCorrectionBit_polytime split track c a (track j).1 (track j).2)
  choose field hField hF using (fun j : Fin 4 => tupField_polytime j)
  choose key hKey hK using (fun j : Fin 4 => tupField_polytime j)
  let args (j : Fin 4) (w : Str) := tup [field 0 w,field 1 w,key j (field 2 w),
    correction false j (field 3 w),correction true j (field 3 w)]
  have hArgs (j : Fin 4) : PolyTimeComputable (args j) := by
    apply tuple_polytime [field 0,field 1,key j ∘ field 2,correction false j ∘ field 3,correction true j ∘ field 3]
    intro f hf'
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf'
    rcases hf' with rfl | rfl | rfl | rfl | rfl
    · exact hField 0
    · exact hField 1
    · exact (hKey j).comp (hField 2)
    · exact (hCorrection false j).comp (hField 3)
    · exact (hCorrection true j).comp (hField 3)
  let out (j : Fin 4) := frame ∘ args j
  refine ⟨fun w => tup ((List.ofFn out).map fun f => f w),tuple_polytime (List.ofFn out) ?_,?_⟩
  · intro f hf'
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hf'
    exact hFrame.comp (hArgs j)
  intro v π keys labels i o
  let frames := gadgetOutputFrames cnotFrameUpdate c i o
  let perm := wireList (List.ofFn (flatTrapPermutation π))
  let table := tup (List.ofFn fun j => nativeBellLabelCode (some (labels j)))
  let a : Fin 4 → Str := ![unary (7^v),perm,nativePacketKeys keys,table]
  let w := tup (List.ofFn a)
  have hA (j : Fin 4) : field j w = a j := hF j a
  have hField3 : field 3 w = table := hA 3
  have hAt (j : Fin 4) : out j w = nativePacketKey (updateOutputKeys track π keys frames j) := by
    have hKey' : key j (field 2 w) = nativePacketKey (keys j) :=
      (congrArg (key j) (hA 2)).trans (hK j (fun r => nativePacketKey (keys r)))
    have hBits (axis : Bool) : correction axis j (field 3 w) =
        [trackBitsEquiv track (if axis then frames.1 else frames.2) j] := by
      rw [hField3,hC axis j]
      have h := cvqcPrivate11_controlledCNOTFrameBits_eq split track labels c axis (track j).1 (track j).2
      change cvqcPrivate11_cnotCorrectionBit split track c axis (track j).1 (track j).2 labels =
        trackBitsEquiv track (if axis then frames.1 else frames.2) (track.symm (track j)) at h
      rw [Equiv.symm_apply_apply] at h
      exact congrArg (fun b : Bool => [b]) h
    change frame (tup [field 0 w,field 1 w,key j (field 2 w),correction false j (field 3 w),
      correction true j (field 3 w)]) = _
    rw [hA,hA,hKey',hBits,hBits]
    exact hf π (keys j) _ _
  change tup ((List.ofFn out).map fun f => f w) = nativePacketKeys (updateOutputKeys track π keys frames)
  simp only [List.map_ofFn,Function.comp_def,hAt]
  rfl

end QSampVerif.GardenHose

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeControlledCNOTReply


set_option autoImplicit false
set_option maxHeartbeats 1900000

namespace QSampVerif.GardenHose

open QAlgorithms QAlgorithms.Complexity PauliBinary TrapCode HonestSourceEval UnaryTupleArithmetic
  TriorthogonalCCZ

/-- Decode the eight original Bell pairs and apply the selected gadget's
frame to the saved output packets only if every pair passes. -/
noncomputable def nativeControlledCNOTResult {v : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (track : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v)) (c : Bool)
    (keys : RegisterKeys v (8*2)) (output : RegisterKeys v 4) (raw : Qubits ((8*2)*(3*7^v))) : Option Str :=
  (decodeBellPairs v 8 π (fun j => keys (bellReadAddressPair j 0)) (fun j => keys (bellReadAddressPair j 1))
    (nativeBellRawPair raw)).map fun labels =>
      let i := layerReports track (splitLayerLabels split labels).1
      let o := layerReports track (splitLayerLabels split labels).2
      nativePacketKeys (updateOutputKeys track π output (gadgetOutputFrames cnotFrameUpdate c i o))

private theorem cvqcPrivate12_nativeControlledCNOTReplyForBit_polytime (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (track : Fin 4 ≃ Bool × Fin 2) (c : Bool) : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {v : ℕ} (π : Equiv.Perm (Positions v)) (keys : RegisterKeys v (8*2)) (output : RegisterKeys v 4)
      (raw : Qubits ((8*2)*(3*7^v))) (padding : Str),
      f (tup [unary (7^v),wireList (List.ofFn (flatTrapPermutation π)),nativePacketKeys keys,nativePacketKeys output,
        List.ofFn raw ++ padding]) = encOpt (nativeControlledCNOTResult split track π c keys output raw) := by
  obtain ⟨bell,hBell,hb⟩ := nativeBellReadReply_polytime 8
  obtain ⟨valid,hValid,hv⟩ := nativeBellLabelTableAccepted_polytime 8
  obtain ⟨update,hUpdate,hu⟩ := nativeControlledCNOTKeys_polytime split track c
  obtain ⟨branch,hBranch,hbch⟩ := unaryTupleLookup_polytime
  obtain ⟨index,hIndex,hi⟩ := FiniteStateReadout.bounded_polytime 1 (fun w : Str => unary (w.getD 0 false).toNat)
  choose field hField hF using (fun j : Fin 5 => tupField_polytime j)
  let rawArgs (w : Str) := tup [field 0 w,field 1 w,field 2 w,field 4 w]
  have hRawArgs : PolyTimeComputable rawArgs := by
    apply tuple_polytime [field 0,field 1,field 2,field 4]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> exact hField _
  let labels := bell ∘ rawArgs
  have hLabels : PolyTimeComputable labels := hBell.comp hRawArgs
  let select := index ∘ valid ∘ labels
  have hSelect : PolyTimeComputable select := hIndex.comp (hValid.comp hLabels)
  let frameArgs (w : Str) := tup [field 0 w,field 1 w,field 3 w,labels w]
  have hFrameArgs : PolyTimeComputable frameArgs := by
    apply tuple_polytime [field 0,field 1,field 3,labels]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact hField 0
    · exact hField 1
    · exact hField 3
    · exact hLabels
  let reject := StringTransducers.rewriteBits [false] [] (fun _ => [])
  have hReject : PolyTimeComputable reject := StringTransducers.rewriteBits_polytime ..
  let accept := (fun w : Str => true :: w) ∘ update ∘ frameArgs
  have hAccept : PolyTimeComputable accept := (StringTransducers.prepend_polytime [true]).comp (hUpdate.comp hFrameArgs)
  refine ⟨fun w => branch (tup [select w,tup [reject w,accept w]]),
    hBranch.comp (hSelect.tup2 (hReject.tup2 hAccept)),?_⟩
  intro v π keys output raw padding
  let perm := wireList (List.ofFn (flatTrapPermutation π))
  let bits := List.ofFn raw ++ padding
  let a : Fin 5 → Str := ![unary (7^v),perm,nativePacketKeys keys,nativePacketKeys output,bits]
  let w := tup (List.ofFn a)
  let get (j : Fin 8) := decodeBell v π (keys (bellReadAddressPair j 0)) (keys (bellReadAddressPair j 1))
    (nativeBellRawPair raw j)
  let word := tup (List.ofFn fun j => nativeBellLabelCode (get j))
  have hA (j : Fin 5) : field j w = a j := hF j a
  have hArgs : rawArgs w = tup [unary (7^v),perm,nativePacketKeys keys,bits] := by
    change tup [field 0 w,field 1 w,field 2 w,field 4 w] = _
    rw [hA,hA,hA,hA]
    rfl
  have hWord : labels w = word := (congrArg bell hArgs).trans (hb π keys raw padding)
  have hS : select w = unary (decide (∀ j, (get j).isSome)).toNat := by
    change index (valid (labels w)) = _
    rw [hWord,show valid word = [decide (∀ j, (get j).isSome)] from hv get,hi _ (by simp)]
    rfl
  have hReject' : reject w = [false] := by simp [reject,StringTransducers.rewriteBits]
  change branch (tup [select w,tup [reject w,accept w]]) = _
  rw [hReject',hS]
  unfold nativeControlledCNOTResult decodeBellPairs
  by_cases hall : ∀ j, (get j).isSome
  · have hTrue : decide (∀ j, (get j).isSome) = true := decide_eq_true hall
    rw [hTrue,dif_pos hall]
    change branch (tup [unary 1,tup [[false],accept w]]) = _
    rw [hbch _ _ (by simp)]
    let decoded (j : Fin 8) := (get j).get (hall j)
    have hDecodeWord : word = tup (List.ofFn fun j => nativeBellLabelCode (some (decoded j))) := by
      unfold word
      apply congrArg (tup ∘ List.ofFn)
      funext j
      exact congrArg nativeBellLabelCode (Option.some_get (hall j)).symm
    change true :: update (frameArgs w) = _
    have hF' : frameArgs w = tup [unary (7^v),perm,nativePacketKeys output,word] := by
      change tup [field 0 w,field 1 w,field 3 w,labels w] = _
      rw [hA,hA,hA,hWord]
      rfl
    rw [hF',hDecodeWord,hu]
    rfl
  · have hFalse : decide (∀ j, (get j).isSome) = false := decide_eq_false hall
    rw [hFalse,dif_neg hall]
    change branch (tup [unary 0,tup [[false],accept w]]) = _
    rw [hbch _ _ (by simp)]
    rfl

/-- Use the verifier's decoded control bit while the raw records retain
the physical masked member's report order. -/
theorem nativeControlledCNOTReply_polytime (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (track : Fin 4 ≃ Bool × Fin 2) : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {v : ℕ} (π : Equiv.Perm (Positions v)) (c : Bool) (keys : RegisterKeys v (8*2)) (output : RegisterKeys v 4)
      (raw : Qubits ((8*2)*(3*7^v))) (padding : Str),
      f (tup [[c],tup [unary (7^v),wireList (List.ofFn (flatTrapPermutation π)),nativePacketKeys keys,
        nativePacketKeys output,List.ofFn raw ++ padding]]) = encOpt (nativeControlledCNOTResult split track π c keys output raw) := by
  obtain ⟨zero,hZero,hz⟩ := cvqcPrivate12_nativeControlledCNOTReplyForBit_polytime split track false
  obtain ⟨one,hOne,ho⟩ := cvqcPrivate12_nativeControlledCNOTReplyForBit_polytime split track true
  obtain ⟨branch,hBranch,hb⟩ := unaryTupleLookup_polytime
  obtain ⟨index,hIndex,hi⟩ := FiniteStateReadout.bounded_polytime 1 (fun w : Str => unary (w.getD 0 false).toNat)
  choose pair hPair hP using (fun j : Fin 2 => tupField_polytime j)
  refine ⟨fun w => branch (tup [index (pair 0 w),tup [zero (pair 1 w),one (pair 1 w)]]),
    hBranch.comp ((hIndex.comp (hPair 0)).tup2 ((hZero.comp (hPair 1)).tup2 (hOne.comp (hPair 1)))),?_⟩
  intro v π c keys output raw padding
  let payload := tup [unary (7^v),wireList (List.ofFn (flatTrapPermutation π)),nativePacketKeys keys,
    nativePacketKeys output,List.ofFn raw ++ padding]
  let w := tup [[c],payload]
  have h0 : pair 0 w = [c] := hP 0 ![[c],payload]
  have h1 : pair 1 w = payload := hP 1 ![[c],payload]
  change branch (tup [index (pair 0 w),tup [zero (pair 1 w),one (pair 1 w)]]) = _
  rw [h0,h1,hi _ (by simp)]
  cases c
  · change branch (tup [unary 0,tup [zero payload,one payload]]) = _
    rw [hb _ _ (by simp)]
    exact hz π keys output raw padding
  · change branch (tup [unary 1,tup [zero payload,one payload]]) = _
    rw [hb _ _ (by simp)]
    exact ho π keys output raw padding

end QSampVerif.GardenHose

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeDistillationPhysicalFeedback


set_option autoImplicit false
set_option maxHeartbeats 2100000

namespace QSampVerif.Distillation

open QAlgorithms QAlgorithms.Complexity TrapCode HonestSourceEval UnaryTupleArithmetic

private abbrev cvqcPrivate13_Block (v : ℕ) := 3*7^v

/-- The common private permutation, physical reports and updated pad
columns of one verifier check. -/
def distillationPhysicalReportHeader {blocks v : ℕ} (π : Equiv.Perm (Positions v))
    (raw : Qubits (3*(blocks*cvqcPrivate13_Block v))) (x z : Fin 4 → Fin (blocks*cvqcPrivate13_Block v) → ZMod 2) : Str :=
  tup [unary (7^v),unary blocks,wireList (List.ofFn (flatTrapPermutation π)),
    List.ofFn raw,tup (distillationUpdatedColumns x z)]

/-- A logical check selects a consumed copy and a physical block. Both
coordinates refer to the measurement order of the native round. -/
def distillationPhysicalReportIndex {blocks : ℕ} (orientation : Fin blocks → Bool)
    (child : Fin 3) (block : Fin blocks) : Str :=
  input (![child.val,block.val,match distillationBlockBasis orientation child block with | .z => 0 | .x => 1] :
    Fin 3 → ℕ)

private theorem cvqcPrivate13_physicalReportCoordinates_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ b blocks child wire basis,
      f (input (![b,blocks,child,wire,basis] : Fin 5 → ℕ)) =
        input (![b,child*(blocks*(3*b))+wire*(3*b),wire*(3*b),child,basis] : Fin 5 → ℕ) := by
  let width := mul (constant 3) (argument (0 : Fin 5))
  let start := mul (argument (3 : Fin 5)) width
  let row := add (mul (argument (2 : Fin 5)) (mul (argument 1) width)) start
  let args : Fin 5 → (Fin 5 → ℕ) → ℕ :=
    ![fun a => a 0,fun a => a 2*(a 1*(3*a 0))+a 3*(3*a 0),fun a => a 3*(3*a 0),fun a => a 2,fun a => a 4]
  obtain ⟨f,hf,h⟩ := repack_polytime args (fun j => by
    fin_cases j
    · exact argument 0
    · exact row
    · exact start
    · exact argument 2
    · exact argument 4)
  refine ⟨f,hf,fun b blocks child wire basis => ?_⟩
  rw [h]
  rfl

private theorem cvqcPrivate13_physicalReportRow_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {blocks v : ℕ} (π : Equiv.Perm (Positions v)) (orientation : Fin blocks → Bool)
      (raw : Qubits (3*(blocks*cvqcPrivate13_Block v))) (x z : Fin 4 → Fin (blocks*cvqcPrivate13_Block v) → ZMod 2)
      (child : Fin 3) (block : Fin blocks),
      let r := nativeDistillationBlockReport orientation raw x z child block
      f (tup [distillationPhysicalReportHeader π raw x z,distillationPhysicalReportIndex orientation child block]) =
        nativeTrapReadoutRequest v r.basis π r.pad r.raw := by
  obtain ⟨assemble,hAssemble,ha⟩ := nativeDistillationBlockReportRequest_polytime
  obtain ⟨coords,hCoords,hc⟩ := cvqcPrivate13_physicalReportCoordinates_polytime
  choose field hField hF using (fun j : Fin 5 => tupField_polytime j)
  choose pair hPair hP using (fun j : Fin 2 => tupField_polytime j)
  let fieldAt (j : Fin 5) := field j ∘ pair 0
  have hFieldAt (j : Fin 5) : PolyTimeComputable (fieldAt j) := (hField j).comp (hPair 0)
  let coordsInput (w : Str) := tup [fieldAt 0 w,fieldAt 1 w] ++ pair 1 w
  have hCoordsInput : PolyTimeComputable coordsInput := (((hFieldAt 0).tup2 (hFieldAt 1))).append (hPair 1)
  let data (w : Str) := tup [fieldAt 2 w,fieldAt 3 w,fieldAt 4 w]
  have hData : PolyTimeComputable data := by
    apply tuple_polytime [fieldAt 2,fieldAt 3,fieldAt 4]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl <;> exact hFieldAt _
  refine ⟨fun w => assemble (coords (coordsInput w) ++ data w),hAssemble.comp
    ((hCoords.comp hCoordsInput).append hData),?_⟩
  intro blocks v π orientation raw x z child block r
  let p := wireList (List.ofFn (flatTrapPermutation π))
  let bytes := List.ofFn raw
  let columns := tup (distillationUpdatedColumns x z)
  let a : Fin 5 → Str := ![unary (7^v),unary blocks,p,bytes,columns]
  let hdr := tup (List.ofFn a)
  let row := distillationPhysicalReportIndex orientation child block
  let w := tup [hdr,row]
  let basis := match r.basis with | .z => 0 | .x => 1
  have h0 : pair 0 w = hdr := hP 0 ![hdr,row]
  have h1 : pair 1 w = row := hP 1 ![hdr,row]
  have hh (j : Fin 5) : fieldAt j w = a j := (congrArg (field j) h0).trans (hF j a)
  have hCoords' : coordsInput w = input (![7^v,blocks,child.val,block.val,basis] : Fin 5 → ℕ) := by
    change tup [fieldAt 0 w,fieldAt 1 w] ++ pair 1 w = _
    rw [show fieldAt 0 w = unary (7^v) from hh 0,show fieldAt 1 w = unary blocks from hh 1,h1]
    change tup [unary (7^v),unary blocks] ++ tup [unary child.val,unary block.val,unary basis] = _
    simp [input,tup,List.append_assoc]
  have hData' : data w = tup [p,bytes,columns] := by
    change tup [fieldAt 2 w,fieldAt 3 w,fieldAt 4 w] = _
    rw [hh 2,hh 3,hh 4]
    rfl
  change assemble (coords (coordsInput w) ++ data w) = _
  rw [hCoords',hData',hc]
  have hArgs : input (![7^v,child.val*(blocks*(3*7^v))+block.val*(3*7^v),
      block.val*(3*7^v),child.val,basis] : Fin 5 → ℕ) ++ tup [p,bytes,columns] =
      tup [unary (7^v),unary (child.val*(blocks*cvqcPrivate13_Block v)+block.val*cvqcPrivate13_Block v),unary (block.val*cvqcPrivate13_Block v),
        unary child.val,unary basis,p,bytes,columns] := by simp [input,tup,List.append_assoc]
  rw [hArgs]
  exact ha π orientation raw x z child block

open Classical in
/-- Real report checks at a native distillation node, for either one
ciphertext or the two physical endpoints of one slot. In a gadget
the verifier passes the privately paired physical endpoint indices. -/
theorem nativeDistillationPhysicalFeedback_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧
    (∀ {blocks v : ℕ} (π : Equiv.Perm (Positions v)) (orientation : Fin blocks → Bool)
      (raw : Qubits (3*(blocks*cvqcPrivate13_Block v))) (x z : Fin 4 → Fin (blocks*cvqcPrivate13_Block v) → ZMod 2)
      (block : Fin blocks),
      let r (c : Fin 3) := nativeDistillationBlockReport orientation raw x z c block
      f (tup [[false],distillationPhysicalReportHeader π raw x z,
        tup (List.ofFn fun i : Fin 3 => distillationPhysicalReportIndex orientation i block)]) =
        [decide (acceptSingleDistillation (fun i => (r i).basis.decode v π (r i).pad (r i).raw))]) ∧
    (∀ {blocks v : ℕ} (π : Equiv.Perm (Positions v)) (orientation : Fin blocks → Bool)
      (raw : Qubits (3*(blocks*cvqcPrivate13_Block v))) (x z : Fin 4 → Fin (blocks*cvqcPrivate13_Block v) → ZMod 2)
      (endpoints : Fin 2 → Fin blocks),
      let r (c : Fin 3) (q : Fin 2) := nativeDistillationBlockReport orientation raw x z c (endpoints q)
      f (tup [[true],distillationPhysicalReportHeader π raw x z,
        tup (List.ofFn fun i : Fin (3*2) =>
          distillationPhysicalReportIndex orientation (finProdFinEquiv.symm i).1 (endpoints (finProdFinEquiv.symm i).2))]) =
        [decide (acceptPairDistillation (fun i q => (r i q).basis.decode v π (r i q).pad (r i q).raw))]) := by
  classical
  obtain ⟨row,hRow,hr⟩ := cvqcPrivate13_physicalReportRow_polytime
  obtain ⟨share,hShare,hs⟩ := TupleSharedHeader.prependHeader_polytime
  obtain ⟨read,hRead,hb⟩ := StackMachineComposition.TupleMap.map_polytime (StringTransducers.selfDelim_polytime.comp hRow)
  obtain ⟨check,hCheck,hSingle,hPair⟩ := nativeDistillationFeedback_polytime
  choose field hField hF using (fun j : Fin 3 => tupField_polytime j)
  let records (w : Str) := read (share (selfDelim (field 1 w) ++ field 2 w))
  have hRecords : PolyTimeComputable records := hRead.comp (hShare.comp
    ((StringTransducers.selfDelim_polytime.comp (hField 1)).append (hField 2)))
  refine ⟨fun w => check (tup [field 0 w,records w]),hCheck.comp ((hField 0).tup2 hRecords),?_,?_⟩
  · intro blocks v π orientation raw x z block r
    let hdr := distillationPhysicalReportHeader π raw x z
    let indices := List.ofFn fun i : Fin 3 => distillationPhysicalReportIndex orientation i block
    let w := tup [[false],hdr,tup indices]
    have hRec : records w = tup (List.ofFn fun i : Fin 3 =>
        nativeTrapReadoutRequest v (r i).basis π (r i).pad (r i).raw) := by
      change read (share (selfDelim (field 1 w) ++ field 2 w)) = _
      rw [show field 1 w = hdr from hF 1 ![[false],hdr,tup indices],
        show field 2 w = tup indices from hF 2 ![[false],hdr,tup indices],hs,hb,List.flatMap_map]
      simp only [indices,List.ofFn_eq_map,List.flatMap_map,tup,Function.comp_def]
      exact List.flatMap_congr fun i _ => congrArg selfDelim (hr π orientation raw x z i block)
    change check (tup [field 0 w,records w]) = _
    rw [show field 0 w = [false] from hF 0 ![[false],hdr,tup indices],hRec]
    have hSpec : singleDistillationReadRequest π r = tup [[false],tup (List.ofFn fun i : Fin 3 =>
        nativeTrapReadoutRequest v (r i).basis π (r i).pad (r i).raw)] := by
      unfold singleDistillationReadRequest
      rw [List.map_ofFn]
      rfl
    rw [← hSpec]
    exact hSingle π r
  · intro blocks v π orientation raw x z endpoints r
    let hdr := distillationPhysicalReportHeader π raw x z
    let indices := List.ofFn fun i : Fin (3*2) =>
      distillationPhysicalReportIndex orientation (finProdFinEquiv.symm i).1 (endpoints (finProdFinEquiv.symm i).2)
    let w := tup [[true],hdr,tup indices]
    have hRec : records w = tup (List.ofFn fun i : Fin (3*2) =>
        let s := finProdFinEquiv.symm i
        nativeTrapReadoutRequest v (r s.1 s.2).basis π (r s.1 s.2).pad (r s.1 s.2).raw) := by
      change read (share (selfDelim (field 1 w) ++ field 2 w)) = _
      rw [show field 1 w = hdr from hF 1 ![[true],hdr,tup indices],
        show field 2 w = tup indices from hF 2 ![[true],hdr,tup indices],hs,hb,List.flatMap_map]
      simp only [indices,List.ofFn_eq_map,List.flatMap_map,tup,Function.comp_def]
      exact List.flatMap_congr fun i _ =>
        congrArg selfDelim (hr π orientation raw x z (finProdFinEquiv.symm i).1 (endpoints (finProdFinEquiv.symm i).2))
    change check (tup [field 0 w,records w]) = _
    rw [show field 0 w = [true] from hF 0 ![[true],hdr,tup indices],hRec]
    have hSpec : pairDistillationReadRequest π r = tup [[true],tup (List.ofFn fun i : Fin (3*2) =>
        let s := finProdFinEquiv.symm i
        nativeTrapReadoutRequest v (r s.1 s.2).basis π (r s.1 s.2).pad (r s.1 s.2).raw)] := by
      unfold pairDistillationReadRequest
      rw [List.map_ofFn]
      rfl
    rw [← hSpec]
    exact hPair π r

end QSampVerif.Distillation

end


