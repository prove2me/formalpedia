-- Prove2me | Definitions.hex_53.hex_e8.Def_CVQC_CCZ_f40e83122b
-- name    : CVQC_CCZ_f40e83122b
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T16:43:28.08544+00:00
-- url     : https://prove2.me/theorems/53e82fcb-1498-5134-ba75-349cf2e13525
-- title:
--   CCZ Control Read Patch
-- statement:
--   - **CCZ Control Read Patch.** The verifier keeps the decoded control bit private and uses its XOR with the original hidden order for the public gadget member selection.
--   - **CCZ Verifier State.** A successful private CCZ replay keeps the current packet keys and the decoded controls at their original physical and chronological addresses.
--   - **Triorthogonal Native Syndrome Check.** The wire reply order is the nine X packets followed by the 27 Z packets, with their outer block and check indices preserved.
--   - **CCZ Native Context Causality.** A use's six incoming packet addresses are fixed by already completed child nodes.
--
--   The corresponding formal source files are [Lem_QSampVerif_ProtocolCCZControlReadPatch](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolCCZControlReadPatch.lean), [Lem_QSampVerif_ProtocolCCZVerifierState](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolCCZVerifierState.lean), [Lem_QSampVerif_TriorthogonalNativeSyndromeCheck](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_TriorthogonalNativeSyndromeCheck.lean), [Lem_QSampVerif_CCZNativeContextCausality](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeContextCausality.lean), [Lem_QSampVerif_CCZNativeVerifierContext](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeVerifierContext.lean), [Lem_QSampVerif_TriorthogonalNativeSyndromeReply](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_TriorthogonalNativeSyndromeReply.lean), [Lem_QSampVerif_CCZNativeContextCommands](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeContextCommands.lean), [Lem_QSampVerif_TriorthogonalNativeSyndromeFourier](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_TriorthogonalNativeSyndromeFourier.lean), [Lem_QSampVerif_ProtocolCCZStaticPadPatch](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolCCZStaticPadPatch.lean), [Lem_QSampVerif_ProtocolCCZControlledPadPatch](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolCCZControlledPadPatch.lean), [Lem_QSampVerif_ProtocolCCZReplayCapacity](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolCCZReplayCapacity.lean), [Lem_QSampVerif_ProtocolCCZStaticReplies](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolCCZStaticReplies.lean), [Lem_QSampVerif_ProtocolCCZUseReplies](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolCCZUseReplies.lean), [Lem_QSampVerif_ProtocolCCZControlLookup](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolCCZControlLookup.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolCCZControlReadPatch.lean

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

import Definitions.hex_2a.hex_73.Def_CVQC_QuantumCircuits_adf97e4abc
import Definitions.hex_ce.hex_33.Def_CVQC_CCZ_826aa7c2f6
import Definitions.hex_c7.hex_c4.Def_CVQC_CCZ_20ffa344ec
import Definitions.hex_7f.hex_83.Def_CVQC_Authentication_838a0334e1
import Definitions.hex_62.hex_17.Def_CVQC_QuantumCircuits_6d59aec5c0
import Definitions.hex_04.hex_91.Def_CVQC_CCZ_4356b4ed06
import Definitions.hex_60.hex_31.Def_CVQC_QuantumCircuits_0d10a08110
import Definitions.hex_fa.hex_0c.Def_CVQC_CCZ_12d64a49da
import Definitions.hex_f6.hex_74.Def_CVQC_QuantumCircuits_f53b2eb1b3
import Definitions.hex_e5.hex_df.Def_CVQC_StatePreparation_fc0af10d2e
import Definitions.hex_fb.hex_b1.Def_CVQC_QuantumCircuits_4cdd1a595e


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolCCZControlReadPatch


set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity TrapCode PauliBinary HonestSourceEval TriorthogonalCCZ

/-- The verifier keeps the decoded control bit private and uses its XOR
with the original hidden order for the public gadget member selection. -/
def nativeCCZControlCode (order : Bool) : Option Bool → Str
  | none => [false]
  | some c => [true,c,xor c order]

private theorem cvqcPrivate1_nativeCCZControlCode_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (order : Bool) (bit : Option Bool), f ([order] ++ encOptBool bit) = nativeCCZControlCode order bit := by
  let read (w : Str) :=
    if w.getD 1 false then
      let c := w.getD 2 false
      [true,c,xor c (w.getD 0 false)]
    else [false]
  obtain ⟨f,hf,h⟩ := FiniteStateReadout.bounded_polytime 3 read
  refine ⟨f,hf,?_⟩
  intro order bit
  rw [h _ (by cases bit <;> simp [encOptBool])]
  cases bit <;> rfl

/-- An original direct control reply contributes both chronological bits
only after the strict decoder accepts the full physical read. -/
theorem nativeCCZControlReadPatch_polytime (B : MeasurementBasis) : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {v : ℕ} (π : Equiv.Perm (Positions v)) (order : Bool) (key : Pad (Positions v)) (raw : Str),
      f (tup [[order],tup [unary (7^v),wireList (List.ofFn (flatTrapPermutation π)),nativePacketKey key,raw]]) =
        if 3*7^v ≤ raw.length then
          nativeCCZControlCode order (B.decode v π key
            (nativeRawPacket (reports := 1) (fun i => raw.getD i.val false) 0))
        else [false] := by
  obtain ⟨decode,hDecode,hd⟩ := nativeDirectPacketReply_polytime B
  obtain ⟨encode,hEncode,he⟩ := cvqcPrivate1_nativeCCZControlCode_polytime
  choose pair hPair hP using (fun j : Fin 2 => tupField_polytime j)
  refine ⟨fun w => encode (pair 0 w ++ decode (pair 1 w)),hEncode.comp ((hPair 0).append (hDecode.comp (hPair 1))),?_⟩
  intro v π order key raw
  let args := tup [unary (7^v),wireList (List.ofFn (flatTrapPermutation π)),nativePacketKey key,raw]
  let w := tup [[order],args]
  have h0 : pair 0 w = [order] := hP 0 ![[order],args]
  have h1 : pair 1 w = args := hP 1 ![[order],args]
  change encode (pair 0 w ++ decode (pair 1 w)) = _
  rw [h0,h1,show decode args = _ from hd π key raw]
  split
  · exact he order _
  · exact he order none

/-- The three controlling reports follow the literal X, Z, Z schedule
of each of the fourteen native uses. -/
def nativeCCZControlReportIndex (i : Fin 3) : Fin 10 := ![1,5,7] i

def nativeCCZControlReportBasis (i : Fin 3) : MeasurementBasis := ![.x,.z,.z] i

theorem nativeCCZControlReportIndex_group (i : Fin 3) :
    cczUseReadGroup (nativeCCZControlReportIndex i) = .direct i := by
  fin_cases i <;> rfl

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolCCZVerifierState


set_option autoImplicit false
set_option maxHeartbeats 1700000

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic TriorthogonalCCZ

/-- A successful private CCZ replay keeps the current packet keys and the
decoded controls at their original physical and chronological addresses. -/
structure NativeCCZVerifierState where
  pads : List Str
  controls : List Str

def NativeCCZVerifierState.code (s : NativeCCZVerifierState) : Str := tup [tup s.pads,tup s.controls]

def NativeCCZVerifierState.initial (wires nodes : ℕ) : NativeCCZVerifierState :=
  ⟨List.replicate wires [],List.replicate (42*nodes) []⟩

def NativeCCZVerifierState.controlIndex (node : ℕ) (i : Fin 14) (g : Fin 3) : ℕ :=
  42*node + (finProdFinEquiv : Fin 14 × Fin 3 ≃ Fin 42) (i,g)

def NativeCCZVerifierState.privateControl (s : NativeCCZVerifierState) (node : ℕ) (i : Fin 14) (g : Fin 3) : Bool :=
  (s.controls[controlIndex node i g]?.getD []).getD 0 false

def NativeCCZVerifierState.member (s : NativeCCZVerifierState) (node : ℕ) (i : Fin 14) (g : Fin 3) : Bool :=
  (s.controls[controlIndex node i g]?.getD []).getD 1 false

theorem NativeCCZVerifierState.controlIndex_lt {node nodes : ℕ} (h : node < nodes) (i : Fin 14) (g : Fin 3) :
    NativeCCZVerifierState.controlIndex node i g < 42*nodes := by
  have hi := ((finProdFinEquiv : Fin 14 × Fin 3 ≃ Fin 42) (i,g)).isLt
  unfold NativeCCZVerifierState.controlIndex
  omega

theorem nativeFramedEmptyTable_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ n : ℕ, f (unary n) = tup (List.replicate n []) := by
  let f := StringTransducers.rewriteBits [] [] (fun _ => selfDelim [])
  refine ⟨f,StringTransducers.rewriteBits_polytime ..,?_⟩
  intro n
  induction n with
  | zero => rfl
  | succ n =>
    change selfDelim [] ++ f (unary n) = selfDelim [] ++ tup (List.replicate n [])
    rw [‹f (unary n) = _›]

theorem nativeCCZInitialState_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ wires nodes : ℕ, f (tup [unary wires,unary nodes]) = (NativeCCZVerifierState.initial wires nodes).code := by
  obtain ⟨empty,hEmpty,he⟩ := nativeFramedEmptyTable_polytime
  obtain ⟨controls,hControls,hc⟩ := mul (constant 42) (argument (0 : Fin 1))
  choose field hField hF using (fun j : Fin 2 => tupField_polytime j)
  let slots := controls ∘ selfDelim ∘ field 1
  have hSlots : PolyTimeComputable slots := hControls.comp (StringTransducers.selfDelim_polytime.comp (hField 1))
  refine ⟨fun w => tup [empty (field 0 w),empty (slots w)],(hEmpty.comp (hField 0)).tup2 (hEmpty.comp hSlots),?_⟩
  intro wires nodes
  let w := tup [unary wires,unary nodes]
  have h0 : field 0 w = unary wires := hF 0 ![unary wires,unary nodes]
  have h1 : field 1 w = unary nodes := hF 1 ![unary wires,unary nodes]
  have hs : slots w = unary (42*nodes) := by
    change controls (selfDelim (field 1 w)) = _
    rw [h1]
    have h : selfDelim (unary nodes) = input (![nodes] : Fin 1 → ℕ) := by simp [input,tup]
    rw [h]
    exact hc ![nodes]
  change tup [empty (field 0 w),empty (slots w)] = _
  rw [h0,hs,he,he]
  rfl

private theorem cvqcPrivate2_nativeOptionFlag_polytime : PolyTimeComputable (fun w : Str => unary (w.head?.getD false).toNat) := by
  let keep (s : Option Bool) (b : Bool) := s.or (some b)
  have hHead (s : Option Bool) (w : Str) : w.foldl keep s = s.or w.head? := by
    induction w generalizing s with
    | nil => cases s <;> rfl
    | cons b w ih => rw [List.foldl_cons,ih]; cases s <;> rfl
  have hEq : (fun w : Str => unary ((w.foldl keep none).getD false).toNat) =
      fun w => unary (w.head?.getD false).toNat := by
    funext w
    rw [hHead]
    rfl
  exact hEq ▸ FiniteStateReadout.polytime keep (fun s => unary (s.getD false).toNat) none

private theorem cvqcPrivate2_nativeDropFlag_polytime : PolyTimeComputable (List.drop 1 : Str → Str) := by
  obtain ⟨slice,hSlice,hs⟩ := Distillation.rawBitSlice_polytime
  obtain ⟨subtract,hSubtract,hd⟩ := sub (argument (0 : Fin 1)) (constant 1)
  let one := StringTransducers.rewriteBits [true] [] (fun _ => [])
  let count (w : Str) := subtract (selfDelim (unary w.length))
  have hOne : PolyTimeComputable one := StringTransducers.rewriteBits_polytime ..
  have hCount : PolyTimeComputable count := hSubtract.comp
    (StringTransducers.selfDelim_polytime.comp unaryLength_polytime)
  have hId : PolyTimeComputable (id : Str → Str) := by
    have h : StringTransducers.rewriteBits [] [] (fun b => [b]) = (id : Str → Str) := by
      funext w
      simp [StringTransducers.rewriteBits,List.flatMap_singleton']
    exact h ▸ StringTransducers.rewriteBits_polytime ..
  let strip (w : Str) := slice (tup [w,one w,count w])
  have hPPT : PolyTimeComputable strip := hSlice.comp (tuple_polytime [id,one,count] (by
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hId
    · exact hOne
    · exact hCount))
  obtain ⟨lookup,hLookup,hl⟩ := unaryTupleLookup_polytime
  obtain ⟨select,hSelect,ho⟩ := ifLt (argument (0 : Fin 1)) (constant 1) (constant 0) (constant 1)
  let empty := StringTransducers.rewriteBits [] [] (fun _ => [])
  have hEmpty : PolyTimeComputable empty := StringTransducers.rewriteBits_polytime ..
  let idx (w : Str) := select (selfDelim (unary w.length))
  have hIdx : PolyTimeComputable idx := hSelect.comp (StringTransducers.selfDelim_polytime.comp unaryLength_polytime)
  have hEq : (fun w => lookup (tup [idx w,tup [empty w,strip w]])) = (List.drop 1 : Str → Str) := by
    funext w
    have hk : idx w = unary (if w.length < 1 then 0 else 1) := by
      change select (selfDelim (unary w.length)) = _
      have hI : selfDelim (unary w.length) = input (![w.length] : Fin 1 → ℕ) := by simp [input,tup]
      rw [hI]
      exact ho ![w.length]
    rw [hk]
    cases w with
    | nil =>
      change lookup (tup [unary 0,tup [empty [],strip []]]) = []
      rw [hl _ _ (by simp)]
      rfl
    | cons b w =>
      have hL : ¬ (b::w).length < 1 := by simp
      rw [if_neg hL,hl _ _ (by simp)]
      change slice (tup [b::w,one (b::w),count (b::w)]) = w
      have h0 : one (b::w) = unary 1 := by simp [one,StringTransducers.rewriteBits,unary]
      have h1 : count (b::w) = unary w.length := by
        change subtract (selfDelim (unary (w.length+1))) = _
        have hI : selfDelim (unary (w.length+1)) = input (![w.length+1] : Fin 1 → ℕ) := by simp [input,tup]
        rw [hI,hd]
        rfl
      rw [h0,h1,hs _ _ _ (by simp [Nat.add_comm]),List.drop_succ_cons,List.drop_zero,List.take_length]
  exact hEq ▸ hLookup.comp (hIdx.tup2 (hEmpty.tup2 hPPT))

/-- Run the next native response check only on an accepted state. The
response callback takes the original payload followed by the unframed state. -/
theorem nativeVerifierStateBind_polytime {advance : Str → Str} (hAdvance : PolyTimeComputable advance) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ payload (state : Option Str),
      f (tup [payload,encOpt state]) = match state with
        | none => [false]
        | some s => advance (tup [payload,s]) := by
  obtain ⟨lookup,hLookup,hl⟩ := unaryTupleLookup_polytime
  choose field hField hF using (fun j : Fin 2 => tupField_polytime j)
  let yes (w : Str) := advance (tup [field 0 w,(field 1 w).drop 1])
  have hYes : PolyTimeComputable yes := hAdvance.comp ((hField 0).tup2 (cvqcPrivate2_nativeDropFlag_polytime.comp (hField 1)))
  let no := StringTransducers.rewriteBits [false] [] (fun _ => [])
  have hNo : PolyTimeComputable no := StringTransducers.rewriteBits_polytime ..
  refine ⟨fun w => lookup (tup [unary ((field 1 w).head?.getD false).toNat,tup [no w,yes w]]),
    hLookup.comp ((cvqcPrivate2_nativeOptionFlag_polytime.comp (hField 1)).tup2 (hNo.tup2 hYes)),?_⟩
  intro payload state
  let w := tup [payload,encOpt state]
  have h0 : field 0 w = payload := hF 0 ![payload,encOpt state]
  have h1 : field 1 w = encOpt state := hF 1 ![payload,encOpt state]
  change lookup (tup [unary ((field 1 w).head?.getD false).toNat,tup [no w,yes w]]) = _
  rw [h1]
  cases state with
  | none =>
    change lookup (tup [unary 0,tup [no w,yes w]]) = [false]
    rw [hl _ _ (by simp)]
    simp [no,StringTransducers.rewriteBits]
  | some s =>
    change lookup (tup [unary 1,tup [no w,yes w]]) = advance (tup [payload,s])
    rw [hl _ _ (by simp)]
    change advance (tup [field 0 w,(field 1 w).drop 1]) = _
    rw [h0,h1]
    rfl

/-- An inactive verifier state emits the ordinary empty command. An
active state passes the same context and state bytes to its callback. -/
theorem nativeVerifierStateOutput_polytime {send : Str → Str} (hSend : PolyTimeComputable send) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ payload (state : Option Str),
      f (tup [payload,encOpt state]) = (state.map fun s => send (tup [payload,s])).getD [] := by
  have hTagged : PolyTimeComputable (fun w => true :: send w) := (StringTransducers.prepend_polytime [true]).comp hSend
  obtain ⟨bind,hBind,hb⟩ := nativeVerifierStateBind_polytime hTagged
  refine ⟨(List.drop 1) ∘ bind,cvqcPrivate2_nativeDropFlag_polytime.comp hBind,?_⟩
  intro payload state
  change (bind (tup [payload,encOpt state])).drop 1 = _
  rw [hb]
  cases state <;> rfl

def nativeVerifierStateVerdict (w : Str) : Option Str := if w.head?.getD false then some [] else none

theorem nativeVerifierStateVerdict_polytime : PolyTimeComputable (fun w => encOpt (nativeVerifierStateVerdict w)) := by
  obtain ⟨lookup,hLookup,hl⟩ := unaryTupleLookup_polytime
  let words := StringTransducers.rewriteBits (tup [[false],[true]]) [] (fun _ => [])
  have hWords : PolyTimeComputable words := StringTransducers.rewriteBits_polytime ..
  have hEq : (fun w => lookup (tup [unary (w.head?.getD false).toNat,words w])) =
      fun w => encOpt (nativeVerifierStateVerdict w) := by
    funext w
    have hW : words w = tup [[false],[true]] := by simp [words,StringTransducers.rewriteBits]
    rw [hW]
    cases h : w.head?.getD false
    · change lookup (tup [unary 0,tup [[false],[true]]]) = _
      rw [hl _ 0 (by simp)]
      simp [nativeVerifierStateVerdict,h,encOpt]
    · change lookup (tup [unary 1,tup [[false],[true]]]) = _
      rw [hl _ 1 (by simp)]
      simp [nativeVerifierStateVerdict,h,encOpt]
  exact hEq ▸ hLookup.comp (cvqcPrivate2_nativeOptionFlag_polytime.tup2 hWords)

theorem nativeVerifierStateVerdict_at (state : Option Str) :
    nativeVerifierStateVerdict (encOpt state) = state.map (fun _ => []) := by
  cases state <;> rfl

/-- Preserve the chronological controls when a physical pad patch accepts. -/
theorem nativeCCZCommitPads_polytime (roles : ℕ) : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (indices : Fin roles → ℕ) (patch : Option (Fin roles → Str)) (state : NativeCCZVerifierState),
      (∀ r, indices r < state.pads.length) →
      f (tup [tup (List.ofFn fun r => unary (indices r)),encOpt (patch.map (tup ∘ List.ofFn)),state.code]) =
        encOpt (patch.map fun keys => ({state with pads := nativePadStoreWrite indices keys state.pads}).code) := by
  obtain ⟨commit,hCommit,hc⟩ := nativePadStoreCommit_polytime roles
  choose field hField hF using (fun j : Fin 3 => tupField_polytime j)
  choose pos hPos hp using (fun j : Fin 2 => tupField_polytime j)
  let proposed (w : Str) := commit (tup [field 0 w,field 1 w,pos 0 (field 2 w)])
  have hProposed : PolyTimeComputable proposed := by
    apply hCommit.comp
    apply tuple_polytime [field 0,field 1,pos 0 ∘ field 2]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hField 0
    · exact hField 1
    · exact (hPos 0).comp (hField 2)
  let pack (w : Str) := true :: tup [pos 1 w,pos 0 w]
  have hPack : PolyTimeComputable pack := (StringTransducers.prepend_polytime [true]).comp ((hPos 1).tup2 (hPos 0))
  obtain ⟨bind,hBind,hb⟩ := nativeVerifierStateBind_polytime hPack
  refine ⟨fun w => bind (tup [pos 1 (field 2 w),proposed w]),hBind.comp (((hPos 1).comp (hField 2)).tup2 hProposed),?_⟩
  intro indices patch state hFit
  let a : Fin 3 → Str := ![tup (List.ofFn fun r => unary (indices r)),encOpt (patch.map (tup ∘ List.ofFn)),state.code]
  let w := tup (List.ofFn a)
  have hA (j : Fin 3) : field j w = a j := hF j a
  have hPad : pos 0 (field 2 w) = tup state.pads := (congrArg (pos 0) (hA 2)).trans (hp 0 ![tup state.pads,tup state.controls])
  have hControl : pos 1 (field 2 w) = tup state.controls := (congrArg (pos 1) (hA 2)).trans (hp 1 ![tup state.pads,tup state.controls])
  have hProp : proposed w = encOpt (patch.map fun keys => tup (nativePadStoreWrite indices keys state.pads)) := by
    change commit (tup [field 0 w,field 1 w,pos 0 (field 2 w)]) = _
    rw [hA,hA,hPad]
    exact hc indices patch state.pads hFit
  change bind (tup [pos 1 (field 2 w),proposed w]) = _
  rw [hControl,hProp,hb]
  cases patch with
  | none => rfl
  | some keys =>
    let new := tup (nativePadStoreWrite indices keys state.pads)
    change true :: tup [pos 1 (tup [tup state.controls,new]),pos 0 (tup [tup state.controls,new])] = _
    rw [show pos 1 (tup [tup state.controls,new]) = new from hp 1 ![tup state.controls,new],
      show pos 0 (tup [tup state.controls,new]) = tup state.controls from hp 0 ![tup state.controls,new]]
    rfl

/-- The strict control reply records the private decoded bit and the
masked public member in the same chronological cell. -/
theorem nativeCCZCommitControl_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (index : ℕ) (control : Option Str) (state : NativeCCZVerifierState), index < state.controls.length →
      f (tup [unary index,encOpt control,state.code]) =
        encOpt (control.map fun bits => ({state with controls := state.controls.set index bits}).code) := by
  obtain ⟨set,hSet,hs⟩ := framedListSet_polytime
  choose pair hPair hp using (fun j : Fin 2 => tupField_polytime j)
  choose field hField hF using (fun j : Fin 3 => tupField_polytime j)
  let address := pair 0 ∘ pair 0
  let old := pair 1 ∘ pair 0
  let pads := pair 0 ∘ old
  let controls := pair 1 ∘ old
  have hAddr : PolyTimeComputable address := (hPair 0).comp (hPair 0)
  have hOld : PolyTimeComputable old := (hPair 1).comp (hPair 0)
  have hPads : PolyTimeComputable pads := (hPair 0).comp hOld
  have hControls : PolyTimeComputable controls := (hPair 1).comp hOld
  let update (w : Str) := set (tup [controls w,address w,pair 1 w])
  have hUpdate : PolyTimeComputable update := by
    apply hSet.comp
    apply tuple_polytime [controls,address,pair 1]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hControls
    · exact hAddr
    · exact hPair 1
  let success (w : Str) := true :: tup [pads w,update w]
  have hSuccess : PolyTimeComputable success := (StringTransducers.prepend_polytime [true]).comp (hPads.tup2 hUpdate)
  obtain ⟨bind,hBind,hb⟩ := nativeVerifierStateBind_polytime hSuccess
  refine ⟨fun w => bind (tup [tup [field 0 w,field 2 w],field 1 w]),
    hBind.comp (((hField 0).tup2 (hField 2)).tup2 (hField 1)),?_⟩
  intro index control state hi
  let a : Fin 3 → Str := ![unary index,encOpt control,state.code]
  let w := tup (List.ofFn a)
  have hA (j : Fin 3) : field j w = a j := hF j a
  change bind (tup [tup [field 0 w,field 2 w],field 1 w]) = _
  rw [show field 0 w = unary index from hA 0,show field 2 w = state.code from hA 2,
    show field 1 w = encOpt control from hA 1,hb]
  cases control with
  | none => rfl
  | some bits =>
    let context := tup [unary index,state.code]
    let q := tup [context,bits]
    have h0 : pair 0 q = context := hp 0 ![context,bits]
    have h1 : pair 1 q = bits := hp 1 ![context,bits]
    have hIndex : address q = unary index := (congrArg (pair 0) h0).trans (hp 0 ![unary index,state.code])
    have hOld' : old q = state.code := (congrArg (pair 1) h0).trans (hp 1 ![unary index,state.code])
    have hPads' : pads q = tup state.pads := (congrArg (pair 0) hOld').trans (hp 0 ![tup state.pads,tup state.controls])
    have hControls' : controls q = tup state.controls := (congrArg (pair 1) hOld').trans (hp 1 ![tup state.pads,tup state.controls])
    change true :: tup [pads q,set (tup [controls q,address q,pair 1 q])] = _
    rw [hPads',hControls',hIndex,h1,hs _ _ _ hi]
    rfl

/-- Read the forty-two public masked choices in the native node's roster
order. The private control bit stays in the verifier state. -/
theorem nativeCCZNodeMembers_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (node : ℕ) (state : NativeCCZVerifierState), 42*(node+1) ≤ state.controls.length →
      (∀ entry ∈ state.controls, entry.length ≤ 2) →
      f (tup [unary node,state.code]) = cczPublicMemberWord (state.member node) := by
  obtain ⟨lookup,hLookup,hl⟩ := unaryTupleLookup_polytime
  obtain ⟨bit,hBit,hb⟩ := FiniteStateReadout.bounded_polytime 2 (fun w => unary (w.getD 1 false).toNat)
  choose offset hOffset ho using (fun j : Fin 42 => add (mul (constant 42) (argument (0 : Fin 1))) (constant j.val))
  choose pair hPair hp using (fun j : Fin 2 => tupField_polytime j)
  let number := selfDelim ∘ pair 0
  let controls := pair 1 ∘ pair 1
  have hNumber : PolyTimeComputable number := StringTransducers.selfDelim_polytime.comp (hPair 0)
  have hControls : PolyTimeComputable controls := (hPair 1).comp (hPair 1)
  let cell (j : Fin 42) (w : Str) := bit (lookup (tup [offset j (number w),controls w]))
  have hCell (j : Fin 42) : PolyTimeComputable (cell j) := hBit.comp (hLookup.comp (((hOffset j).comp hNumber).tup2 hControls))
  refine ⟨fun w => tup ((List.ofFn cell).map fun f => f w),tuple_polytime (List.ofFn cell) ?_,?_⟩
  · intro f hf
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hf
    exact hCell j
  intro node s hFit hWidth
  let w := tup [unary node,s.code]
  have h0 : pair 0 w = unary node := hp 0 ![unary node,s.code]
  have h1 : pair 1 w = s.code := hp 1 ![unary node,s.code]
  have hN : number w = input (![node] : Fin 1 → ℕ) := by
    change selfDelim (pair 0 w) = _
    rw [h0]
    simp [input,tup]
  have hC : controls w = tup s.controls := (congrArg (pair 1) h1).trans (hp 1 ![tup s.pads,tup s.controls])
  let p (j : Fin 42) := (finProdFinEquiv : Fin 14 × Fin 3 ≃ Fin 42).symm j
  have hAt (j : Fin 42) : cell j w = unary (s.member node (p j).1 (p j).2).toNat := by
    let index := 42*node+j.val
    have hj := j.isLt
    have hL : index < s.controls.length := by dsimp [index]; omega
    have hI : offset j (number w) = unary index := hN ▸ ho j ![node]
    have hW : s.controls[index].length ≤ 2 := hWidth _ (List.getElem_mem hL)
    have hIdx : NativeCCZVerifierState.controlIndex node (p j).1 (p j).2 = index := by
      change 42*node + ((finProdFinEquiv : Fin 14 × Fin 3 ≃ Fin 42) (p j)).val = index
      rw [show (finProdFinEquiv : Fin 14 × Fin 3 ≃ Fin 42) (p j) = j from Equiv.apply_symm_apply _ _]
    change bit (lookup (tup [offset j (number w),controls w])) = _
    rw [hI,hC,hl _ _ hL,hb _ hW]
    simp only [NativeCCZVerifierState.member,hIdx,List.getElem?_eq_getElem hL,Option.getD_some]
  change tup ((List.ofFn cell).map fun f => f w) = _
  simp only [List.map_ofFn,Function.comp_def,hAt,cczPublicMemberWord,p]

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_TriorthogonalNativeSyndromeCheck


set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms.Complexity TrapCode PauliBinary

/-- The wire reply order is the nine X packets followed by the 27 Z
packets, with their outer block and check indices preserved. -/
def syndromeReadIndex : ((Fin 3 × Fin 3) ⊕ (Fin 3 × Fin 9)) ≃ Fin 36 :=
  (finProdFinEquiv.sumCongr finProdFinEquiv).trans finSumFinEquiv

def syndromeCheckRequest {v : ℕ} (π : Equiv.Perm (Positions v))
    (k : SyndromeRegisters (Pad (Positions v))) (raw : SyndromeRegisters (Report v)) : Str :=
  tup (List.ofFn fun i : Fin 36 => match syndromeReadIndex.symm i with
    | .inl (r,c) => nativeTrapReadoutRequest v .x π (k.2 r c) (raw.2 r c)
    | .inr (r,c) => nativeTrapReadoutRequest v .z π (k.1 r c) (raw.1 r c))

open Classical in
/-- All 36 reports must satisfy the literal trap and inner-code checks
and decode to zero after unpadding in the original permutation. -/
theorem nativeSyndromeCheck_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {v : ℕ} (π : Equiv.Perm (Positions v))
      (k : SyndromeRegisters (Pad (Positions v))) (raw : SyndromeRegisters (Report v)),
      f (syndromeCheckRequest π k raw) = [decide (zeroSyndromeAccepted v π k raw)] := by
  obtain ⟨decode,hDecode,h⟩ := nativeTrapReportFromPermutation_polytime
  let isZero (bits : Str) : Str := [bits == encOptBool (some false)]
  obtain ⟨classify,hClassify,hc⟩ := FiniteStateReadout.bounded_polytime 2 isZero
  let allZero (bits : Str) : Str := [bits.all id]
  obtain ⟨finish,hFinish,hf⟩ := FiniteStateReadout.bounded_polytime 36 allZero
  obtain ⟨map,hMap,hm⟩ := StackMachineComposition.TupleMap.map_polytime (hClassify.comp hDecode)
  refine ⟨finish ∘ map,hFinish.comp hMap,?_⟩
  intro v π k raw
  let code (i : Fin 36) := match syndromeReadIndex.symm i with
    | .inl (r,c) => nativeTrapReadoutRequest v .x π (k.2 r c) (raw.2 r c)
    | .inr (r,c) => nativeTrapReadoutRequest v .z π (k.1 r c) (raw.1 r c)
  let value (i : Fin 36) := match syndromeReadIndex.symm i with
    | .inl (r,c) => MeasurementBasis.decode .x v π (k.2 r c) (raw.2 r c)
    | .inr (r,c) => MeasurementBasis.decode .z v π (k.1 r c) (raw.1 r c)
  have isZero_decode (o : Option Bool) : classify (encOptBool o) = [decide (o = some false)] := by
    rw [hc _ (by cases o <;> simp [encOptBool])]
    cases o with
    | none => rfl
    | some b => cases b <;> rfl
  have hAt (i : Fin 36) : classify (decode (code i)) = [decide (value i = some false)] := by
    cases e : syndromeReadIndex.symm i with
    | inl a => simp only [code,value,e,h,isZero_decode]
    | inr a => simp only [code,value,e,h,isZero_decode]
  have hAll : map (syndromeCheckRequest π k raw) = List.ofFn (fun i => decide (value i = some false)) := by
    change map (tup (List.ofFn code)) = _
    rw [hm,List.ofFn_eq_map,List.flatMap_map]
    simp only [Function.comp_def,hAt,List.ofFn_eq_map]
    rw [List.flatMap_def]
    generalize List.finRange 36 = l
    induction l with
    | nil => rfl
    | cons i l ih => simp only [List.map_cons,List.flatten_cons,List.singleton_append,ih]
  have hZero : (∀ i : Fin 36, value i = some false) ↔ zeroSyndromeAccepted v π k raw := by
    constructor
    · intro hall
      refine ⟨fun r c => ?_,fun r c => ?_⟩
      · have hExact := hall (syndromeReadIndex (.inr (r,c)))
        simpa only [value,Equiv.symm_apply_apply,MeasurementBasis.decode] using hExact
      · have hExact := hall (syndromeReadIndex (.inl (r,c)))
        simpa only [value,Equiv.symm_apply_apply,MeasurementBasis.decode] using hExact
    · intro hz i
      cases e : syndromeReadIndex.symm i with
      | inl a => simpa only [value,e,MeasurementBasis.decode] using hz.2 a.1 a.2
      | inr a => simpa only [value,e,MeasurementBasis.decode] using hz.1 a.1 a.2
  change finish (map (syndromeCheckRequest π k raw)) = _
  rw [hAll,hf _ (by simp)]
  apply congrArg (fun b : Bool => [b])
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq,← hZero,List.all_eq_true]
  constructor
  · intro hs i
    exact of_decide_eq_true (hs _ (List.mem_ofFn.mpr ⟨i,rfl⟩))
  · intro hs b hb
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hb
    exact decide_eq_true (hs i)

end QSampVerif.TriorthogonalCCZ

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeContextCausality


set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 2200000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms

/-- A use's six incoming packet addresses are fixed by already completed child nodes. -/
theorem CCZTreeNode.useInputPacket_agrees {depth : ℕ} (node : CCZTreeNode depth) (m m' : CCZPublicMembers depth)
    (i : Fin 14) (hEarlier : ∀ u : CCZTreeNode depth, (cczTreeNodeOrdinal u).val < (cczTreeNodeOrdinal node).val → m u = m' u) :
    node.useInputPacket m i = node.useInputPacket m' i := by
  have hChild (r : Fin 3) : node.childPacket m i r = node.childPacket m' i r := by
    by_cases h : node.1.val+1 < depth
    · rw [node.childPacket_node m i r h,node.childPacket_node m' i r h]
      unfold CCZTreeNode.retainedPacket
      rw [hEarlier _ (cczTreeChildOrdinal_lt node i h)]
    · have he : node.1.val+1 = depth := by have := node.1.isLt; omega
      rw [node.childPacket_leaf m i r he,node.childPacket_leaf m' i r he]
  apply Function.Embedding.ext
  intro w
  let E : Fin 3 ⊕ Fin 3 ≃ Fin 6 := finSumFinEquiv
  obtain ⟨r,rfl⟩ := E.surjective w
  change (match E.symm (E r) with
    | .inl a => node.childPacket m i a
    | .inr a => Sum.inr (node,CCZNodeAuxPacket.outer a i)) =
    (match E.symm (E r) with
    | .inl a => node.childPacket m' i a
    | .inr a => Sum.inr (node,CCZNodeAuxPacket.outer a i))
  rw [Equiv.symm_apply_apply]
  cases r with
  | inl a => exact hChild a
  | inr a => rfl

private theorem cvqcPrivate4_resolve_agrees {depth : ℕ} (node : CCZTreeNode depth) (m m' : CCZPublicMembers depth)
    (i : Fin 14) (hInputs : node.useInputPacket m i = node.useInputPacket m' i) (r : CCZResolvedUsePacket) :
    node.resolveUseAddress m i r = node.resolveUseAddress m' i r := by
  cases r with
  | inl r => exact DFunLike.congr_fun hInputs r
  | inr r => rfl

/-- The read and write tables, including original key identifiers,
depend only on earlier children and member choices available at this cut. -/
theorem CCZGlobalPreparationLayout.usePacketContext_agrees {v depth ambient : ℕ}
    {before after : List PreparationTreeKind} (P : CCZGlobalPreparationLayout v depth ambient before after)
    (node : CCZTreeNode depth) (m m' : CCZPublicMembers depth) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tracks : Fin 4 ≃ Bool × Fin 2) (i : Fin 14) (s : Fin 10)
    (hEarlier : ∀ u : CCZTreeNode depth, (cczTreeNodeOrdinal u).val < (cczTreeNodeOrdinal node).val → m u = m' u)
    (hKnown : ∀ g, (cczUseControlCut g).val ≤ s.val → m node i g = m' node i g) :
    P.packetContext (node.readRole m split tracks i s) (node.updateRole m tracks i s) =
      P.packetContext (node.readRole m' split tracks i s) (node.updateRole m' tracks i s) := by
  have hInputs := node.useInputPacket_agrees m m' i hEarlier
  have hRead : node.readRole m split tracks i s = node.readRole m' split tracks i s := by
    apply Function.Embedding.ext
    intro r
    change node.resolveUseAddress m i (resolveUsePacket (m node) (cczUseReadRole split tracks i s r)) =
      node.resolveUseAddress m' i (resolveUsePacket (m' node) (cczUseReadRole split tracks i s r))
    rw [cczUseReadRole_agrees split tracks (m node) (m' node) i s hKnown]
    exact cvqcPrivate4_resolve_agrees node m m' i hInputs _
  have hWrite : node.updateRole m tracks i s = node.updateRole m' tracks i s := by
    apply Function.Embedding.ext
    intro r
    let q := (cczUseUpdateChoices tracks i s)[r]
    change node.resolveUseAddress m i (resolveUsePacket (m node) q) =
      node.resolveUseAddress m' i (resolveUsePacket (m' node) q)
    have h := cczUseUpdateRole_agrees tracks (m node) (m' node) i s hKnown r
    change resolveUsePacket (m node) q = resolveUsePacket (m' node) q at h
    rw [h]
    exact cvqcPrivate4_resolve_agrees node m m' i hInputs _
  rw [hRead,hWrite]

/-- Local round containing the direct outcome that decides the masked
member bit of this controlled invocation. -/
def cczMemberSignalRound (i : Fin 14) (g : Fin 3) : ℕ := 1+10*i.val+(nativeCCZControlReportIndex g).val

private theorem cvqcPrivate4_cczMemberSignalRound_before (i : Fin 14) (g : Fin 3) (s : Fin 10)
    (h : (cczUseControlCut g).val ≤ s.val) :
    cczMemberSignalRound i g < 1+(finProdFinEquiv (i,s)).val := by
  have hBefore : (nativeCCZControlReportIndex g).val < (cczUseControlCut g).val := by fin_cases g <;> decide
  change 1+10*i.val+(nativeCCZControlReportIndex g).val < 1+(s.val+10*i.val)
  omega

private def cvqcPrivate4_phaseIndex : CCZDistillationRound → ℕ
  | .outerEncoder => 0
  | .use i s => 1+(finProdFinEquiv (i,s)).val
  | .syndrome => 141
  | .outerDecoder => 142
  | .decoderH g => 143+g.val

private theorem cvqcPrivate4_phaseIndex_at (k : Fin cczDistillationNodeRounds) : cvqcPrivate4_phaseIndex (cczDistillationRoundAt k) = k.val := by
  unfold cczDistillationRoundAt
  split
  · rename_i h
    exact h.symm
  split
  · rename_i h0 h1
    let E : Fin 14 × Fin 10 ≃ Fin 140 := finProdFinEquiv
    let a : Fin 140 := ⟨k.val-1,by omega⟩
    change 1+(E (E.symm a)).val = k.val
    rw [Equiv.apply_symm_apply]
    change 1+(k.val-1) = k.val
    omega
  split
  · rename_i h
    exact h.symm
  split
  · rename_i h
    exact h.symm
  · change 143+(k.val-(1+14*10+1+1)) = k.val
    omega

/-- The native context at a local round is unchanged by later choices.
Only member bits derived from strictly earlier raw direct reports or
earlier nodes can contribute to the wire and key-origin tables. -/
theorem CCZGlobalPreparationLayout.roundPacketContext_agrees {v depth ambient : ℕ}
    {before after : List PreparationTreeKind} (P : CCZGlobalPreparationLayout v depth ambient before after)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (node : CCZTreeNode depth)
    (m m' : CCZPublicMembers depth) (k : Fin cczDistillationNodeRounds)
    (hEarlier : ∀ u : CCZTreeNode depth, (cczTreeNodeOrdinal u).val < (cczTreeNodeOrdinal node).val → m u = m' u)
    (hLocal : ∀ i g, cczMemberSignalRound i g < k.val → m node i g = m' node i g) :
    P.roundPacketContext split tracks node m k = P.roundPacketContext split tracks node m' k := by
  have hAll (hk : 141 ≤ k.val) : m node = m' node := by
    funext i g
    apply hLocal
    have hi := i.isLt
    have hg := (nativeCCZControlReportIndex g).isLt
    unfold cczMemberSignalRound
    omega
  have hIdx := cvqcPrivate4_phaseIndex_at k
  unfold CCZGlobalPreparationLayout.roundPacketContext
  cases hStage : cczDistillationRoundAt k with
  | outerEncoder => rfl
  | use i s =>
    rw [hStage] at hIdx
    change 1+(finProdFinEquiv (i,s)).val = k.val at hIdx
    exact P.usePacketContext_agrees node m m' split tracks i s hEarlier fun g hg =>
      hLocal i g ((cvqcPrivate4_cczMemberSignalRound_before i g s hg).trans_eq hIdx)
  | syndrome =>
    rw [hStage] at hIdx
    change 141 = k.val at hIdx
    change P.packetContext _ _ = _
    have hFull := hAll (by omega)
    unfold CCZTreeNode.decoderInputPacket CCZTreeNode.syndromePacket
    simp only [hFull]
  | outerDecoder =>
    rw [hStage] at hIdx
    change 142 = k.val at hIdx
    have hFull := hAll (by omega)
    unfold CCZTreeNode.decoderInputPacket CCZTreeNode.syndromePacket
    simp only [hFull]
  | decoderH g =>
    rw [hStage] at hIdx
    change 143+g.val = k.val at hIdx
    have hFull := hAll (by omega)
    unfold cczDecoderHKeyPacket
    simp only [hFull]

end QSampVerif.TriorthogonalCCZ

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeVerifierContext


set_option autoImplicit false
set_option maxRecDepth 4600
set_option maxHeartbeats 2100000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic

/-- The public selections of this specific CCZ tree in the shared
chronological state, after all previously completed target CCZ trees. -/
def cczStateMembers {depth : ℕ} (first : ℕ) (state : NativeCCZVerifierState) : CCZPublicMembers depth :=
  fun node => state.member (first+(cczTreeNodeOrdinal node).val)

theorem nativeCCZPublicMemberBank_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (first depth : ℕ) (state : NativeCCZVerifierState),
      42*(first+cczDistillationNodes depth) ≤ state.controls.length →
      (∀ entry ∈ state.controls, entry.length ≤ 2) →
      f (tup [tup [unary first,state.code],unary (cczDistillationNodes depth)]) =
        tup (cczPublicMemberBank (cczStateMembers (depth := depth) first state)) := by
  obtain ⟨word,hWord,hw⟩ := nativeCCZNodeMembers_polytime
  choose pair hPair hP using (fun j : Fin 2 => tupField_polytime j)
  let first := pair 0 ∘ pair 0
  let state := pair 1 ∘ pair 0
  let absolute (w : Str) := first w ++ pair 1 w
  have hAbsolute : PolyTimeComputable absolute := ((hPair 0).comp (hPair 0)).append (hPair 1)
  let one (w : Str) := selfDelim (word (tup [absolute w,state w]))
  have hOne : PolyTimeComputable one := StringTransducers.selfDelim_polytime.comp
    (hWord.comp (hAbsolute.tup2 ((hPair 1).comp (hPair 0))))
  obtain ⟨f,hf,h⟩ := NativeTemplateStream.indexedRows_polytime hOne
  refine ⟨f,hf,?_⟩
  intro root depth s hFit hWidth
  let n := cczDistillationNodes depth
  let q := tup [unary root,s.code]
  let members := cczStateMembers (depth := depth) root s
  have hAt (j : ℕ) (hj : j < n) :
      one (tup [q,unary j]) = selfDelim (cczPublicMemberWord (s.member (root+j))) := by
    let w := tup [q,unary j]
    have h0 : pair 0 w = q := hP 0 ![q,unary j]
    have h1 : pair 1 w = unary j := hP 1 ![q,unary j]
    have hState : state w = s.code := (congrArg (pair 1) h0).trans (hP 1 ![unary root,s.code])
    have hF : first w = unary root := (congrArg (pair 0) h0).trans (hP 0 ![unary root,s.code])
    have hIdx : absolute w = unary (root+j) := by
      unfold absolute
      rw [hF,h1]
      exact (List.replicate_add _ _ _).symm
    have hRange : 42*(root+j+1) ≤ s.controls.length := by omega
    change selfDelim (word (tup [absolute w,state w])) = _
    rw [hIdx,hState,hw _ _ hRange hWidth]
  change f (tup [q,unary n]) = tup (cczPublicMemberBank members)
  rw [h]
  have hBank : (List.range n).map (fun j => cczPublicMemberWord (s.member (root+j))) = cczPublicMemberBank members := by
    unfold cczPublicMemberBank
    apply List.ext_getElem
    · simp only [List.length_map,List.length_range,cczTreeNodeOrder_length,cczDistillationNodes,n]
    · intro j hj hk
      have hj' : j < (cczTreeNodeOrder depth).length := by simpa only [List.length_map] using hk
      have hOrd : (cczTreeNodeOrdinal ((cczTreeNodeOrder depth)[j]'hj')).val = j :=
        (cczTreeNodeOrder_nodup depth).idxOf_getElem j hj'
      simp only [List.getElem_map,List.getElem_range,Function.comp_def,members,cczStateMembers,hOrd]
  rw [List.flatMap_congr (fun j hj => hAt j (List.mem_range.mp hj))]
  rw [← List.flatMap_map,hBank]
  rfl

/-- Derive the concrete native step context from the actual chronological
verifier state, without a separately supplied member table. -/
theorem cczRoundPlacedContextFromState_polytime (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {v depth ambient : ℕ} {before after : List PreparationTreeKind}
    (P : CCZGlobalPreparationLayout v depth ambient before after) (node : CCZTreeNode depth)
    (k : Fin cczDistillationNodeRounds) (first : ℕ) (s : NativeCCZVerifierState),
      42*(first+cczDistillationNodes depth) ≤ s.controls.length →
      (∀ entry ∈ s.controls, entry.length ≤ 2) →
      f (tup [unary k.val,unary (4^depth),unary (cczDistillationNodes depth),unary (cczTreeNodeOrdinal node).val,
        unary before.length,unary (3*7^v),unary first,s.code,tup P.roster]) =
        P.roundPacketContext split tracks node (cczStateMembers first s) k := by
  obtain ⟨members,hMembers,hm⟩ := nativeCCZPublicMemberBank_polytime
  obtain ⟨context,hContext,hc⟩ := cczRoundPlacedContextFromOrdinal_polytime split tracks
  choose field hField hF using (fun j : Fin 9 => tupField_polytime j)
  let memberWord (w : Str) := members (tup [tup [field 6 w,field 7 w],field 2 w])
  have hMemberWord : PolyTimeComputable memberWord := hMembers.comp (((hField 6).tup2 (hField 7)).tup2 (hField 2))
  let words := [field 1,field 2,field 3,field 4,field 5,memberWord,field 8]
  let packetArgs (w : Str) := tup (words.map fun f => f w)
  have hMeta : PolyTimeComputable packetArgs := by
    apply UnaryTupleArithmetic.tuple_polytime
    intro f hf
    simp only [words,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact hField _ | exact hMemberWord
  refine ⟨fun w => context (tup [field 0 w,packetArgs w]),hContext.comp ((hField 0).tup2 hMeta),?_⟩
  intro v depth ambient before after P node k first s hFit hWidth
  let a : Fin 9 → Str := ![unary k.val,unary (4^depth),unary (cczDistillationNodes depth),unary (cczTreeNodeOrdinal node).val,
    unary before.length,unary (3*7^v),unary first,s.code,tup P.roster]
  let w := tup (List.ofFn a)
  have hA (j : Fin 9) : field j w = a j := hF j a
  have hMem : memberWord w = tup (cczPublicMemberBank (cczStateMembers (depth := depth) first s)) := by
    change members (tup [tup [field 6 w,field 7 w],field 2 w]) = _
    rw [hA,hA,hA]
    exact hm first depth s hFit hWidth
  have hMetaAt : packetArgs w = P.ordinalContextRequest node (cczStateMembers first s) := by
    change tup [field 1 w,field 2 w,field 3 w,field 4 w,field 5 w,memberWord w,field 8 w] = _
    rw [hA,hA,hA,hA,hA,hMem,hA]
    rfl
  change context (tup [field 0 w,packetArgs w]) = _
  rw [show field 0 w = unary k.val from hA 0,hMetaAt]
  exact hc P node (cczStateMembers first s) k

end QSampVerif.TriorthogonalCCZ

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_TriorthogonalNativeSyndromeReply


set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode PauliBinary HonestSourceEval UnaryTupleArithmetic Distillation

def syndromeReadSite (i : Fin 36) : Fin 78 :=
  match syndromeReadIndex.symm i with
  | .inl (r,c) => syndromeXSite r c
  | .inr (r,c) => syndromeZSite r c

def syndromeReadBasis (i : Fin 36) : MeasurementBasis :=
  match syndromeReadIndex.symm i with
  | .inl _ => .x
  | .inr _ => .z

theorem syndromeNativeReadSites_eq : syndromeXReadSites ++ syndromeZReadSites = List.ofFn syndromeReadSite := by
  decide

/-- The measured wires follow the exact packet-and-coordinate chart used
to decode the verifier's original reply. -/
theorem nativeSyndromeEval_readout {n ambient : ℕ} (place : Fin 78 × Fin n ↪ Fin ambient) :
    (nativeSyndromeEval place).outW = List.ofFn fun j : Fin (36*n) =>
      let p := (finProdFinEquiv : Fin 36 × Fin n ≃ Fin (36*n)).symm j
      place (syndromeReadSite p.1,p.2) := by
  change (syndromeXReadSites ++ syndromeZReadSites).flatMap
    (fun r => List.ofFn fun j : Fin n => place (r,j)) = _
  rw [syndromeNativeReadSites_eq,List.ofFn_mul,List.flatMap_def,List.map_ofFn]
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext i
  apply congrArg List.ofFn
  funext j
  let e : Fin 36 × Fin n ≃ Fin (36*n) := finProdFinEquiv
  have hBound : i.val*n+j.val < 36*n := by
    have h := Nat.mul_le_mul_right n i.isLt
    rw [Nat.succ_mul] at h
    omega
  have h : (⟨i.val*n+j.val,hBound⟩ : Fin (36*n)) = e (i,j) := by
    apply Fin.ext
    change i.val*n+j.val = j.val+n*i.val
    ac_rfl
  change place (syndromeReadSite i,j) = place (syndromeReadSite (e.symm ⟨i.val*n+j.val,hBound⟩).1,
    (e.symm ⟨i.val*n+j.val,hBound⟩).2)
  rw [h,Equiv.symm_apply_apply]

abbrev syndromeRawBlock {v : ℕ} (raw : Qubits (36*(3*7^v))) (i : Fin 36) : Report v :=
  nativeRawPacket raw i

def syndromeRawPackets {v : ℕ} (raw : Qubits (36*(3*7^v))) : SyndromeRegisters (Report v) :=
  (fun r c => syndromeRawBlock raw (syndromeReadIndex (.inr (r,c))),
    fun r c => syndromeRawBlock raw (syndromeReadIndex (.inl (r,c))))

open Classical in
/-- The clipped reply is fed to the strict checks using the exact key table
after the public syndrome CNOTs. Padding beyond the 36 packets is ignored. -/
theorem nativeSyndromeReply_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {v : ℕ} (π : Equiv.Perm (Positions v)) (keys : RegisterKeys v 78)
      (raw : Qubits (36*(3*7^v))) (padding : Str),
      f (tup [unary (7^v),wireList (List.ofFn (flatTrapPermutation π)),nativePacketKeys keys,List.ofFn raw ++ padding]) =
        [decide (zeroSyndromeAccepted v π (syndromeReportKeys (runSyndromeKeys keys)) (syndromeRawPackets raw))] := by
  choose record hRecord hR using (fun i : Fin 36 =>
    nativePacketReportRequest_polytime i (syndromeReadSite i) (syndromeReadBasis i))
  obtain ⟨check,hCheck,hc⟩ := nativeSyndromeCheck_polytime
  obtain ⟨update,hUpdate,hu⟩ := nativeSyndromeKeys_polytime
  obtain ⟨width,hWidth,hw⟩ := mul (constant 3) (argument (0 : Fin 1))
  choose field hField hF using (fun j : Fin 4 => tupField_polytime j)
  let put := selfDelim ∘ field 0
  let keyBank (w : Str) := update (tup [width (put w),field 2 w])
  have hKeyBank : PolyTimeComputable keyBank := hUpdate.comp
    ((hWidth.comp (StringTransducers.selfDelim_polytime.comp (hField 0))).tup2 (hField 2))
  let fs := [field 0,field 1,keyBank,field 3]
  let args (w : Str) := tup (fs.map fun f => f w)
  have hArgs : PolyTimeComputable args := by
    apply tuple_polytime fs
    intro f hf
    simp only [fs,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact hField 0
    · exact hField 1
    · exact hKeyBank
    · exact hField 3
  let rows (w : Str) := tup ((List.ofFn record).map fun f => f w)
  have hRows : PolyTimeComputable rows := by
    apply tuple_polytime
    intro f hf
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hf
    exact hRecord i
  refine ⟨check ∘ rows ∘ args,hCheck.comp (hRows.comp hArgs),?_⟩
  intro v π keys raw padding
  let table := wireList (List.ofFn (flatTrapPermutation π))
  let bits := List.ofFn raw ++ padding
  let a : Fin 4 → Str := ![unary (7^v),table,nativePacketKeys keys,bits]
  let w := tup (List.ofFn a)
  let finalKeys := runSyndromeKeys keys
  have hA (j : Fin 4) : field j w = a j := hF j a
  have hPut' : put w = input (![7^v] : Fin 1 → ℕ) := by
    change selfDelim (field 0 w) = _
    rw [hA]
    simp [input,tup,a]
  have hK : keyBank w = nativePacketKeys finalKeys := by
    change update (tup [width (put w),field 2 w]) = _
    rw [hPut',hw,hA]
    exact hu keys
  have hArgs' : args w = tup [unary (7^v),table,nativePacketKeys finalKeys,bits] := by
    change tup [field 0 w,field 1 w,keyBank w,field 3 w] = _
    rw [hA,hA,hA,hK]
    rfl
  let req := syndromeCheckRequest π (syndromeReportKeys finalKeys) (syndromeRawPackets raw)
  have hReq : tup ((List.ofFn record).map fun f => f (args w)) = req := by
    rw [List.map_ofFn]
    apply congrArg tup
    apply congrArg List.ofFn
    funext i
    change record i (args w) = _
    rw [hArgs',hR]
    have he : syndromeReadIndex (syndromeReadIndex.symm i) = i := Equiv.apply_symm_apply _ _
    cases e : syndromeReadIndex.symm i with
    | inl a =>
      rw [e] at he
      simp only [syndromeRawPackets,syndromeReportKeys,syndromeReadSite,syndromeReadBasis,e,he]
      rfl
    | inr a =>
      rw [e] at he
      simp only [syndromeRawPackets,syndromeReportKeys,syndromeReadSite,syndromeReadBasis,e,he]
      rfl
  change check (tup ((List.ofFn record).map fun f => f (args w))) = _
  rw [hReq]
  exact hc π (syndromeReportKeys finalKeys) (syndromeRawPackets raw)

open Classical in
/-- A short prover reply always rejects. Any longer reply checks exactly
the physical syndrome report prefix, with the actual pre-syndrome keys. -/
theorem nativeSyndromeClippedReply_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {v : ℕ} (π : Equiv.Perm (Positions v)) (keys : RegisterKeys v 78) (raw : Str),
      f (tup [unary (7^v),wireList (List.ofFn (flatTrapPermutation π)),nativePacketKeys keys,raw]) =
        if 36*(3*7^v) ≤ raw.length then
          [decide (zeroSyndromeAccepted v π (syndromeReportKeys (runSyndromeKeys keys))
            (syndromeRawPackets (fun i => raw.getD i.val false)))]
        else [false] := by
  obtain ⟨check,hCheck,hc⟩ := nativeSyndromeReply_polytime
  obtain ⟨pick,hPick,hp⟩ := unaryTupleLookup_polytime
  obtain ⟨size,hSize,hs⟩ := mul (constant (36*3)) (argument (0 : Fin 1))
  obtain ⟨enough,hEnough,he⟩ := ifLt (argument (0 : Fin 2)) (argument 1) (constant 0) (constant 1)
  choose field hField hF using (fun j : Fin 4 => tupField_polytime j)
  let count (w : Str) := unary (field 3 w).length
  have hCount : PolyTimeComputable count := unaryLength_polytime.comp (hField 3)
  let width := size ∘ selfDelim ∘ field 0
  have hWidth : PolyTimeComputable width := hSize.comp (StringTransducers.selfDelim_polytime.comp (hField 0))
  let select (w : Str) := enough (tup [count w,width w])
  have hSelect : PolyTimeComputable select := hEnough.comp (hCount.tup2 hWidth)
  let reject := StringTransducers.rewriteBits [false] [] (fun _ => [])
  have hReject : PolyTimeComputable reject := StringTransducers.rewriteBits_polytime ..
  refine ⟨fun w => pick (tup [select w,tup [reject w,check w]]),hPick.comp (hSelect.tup2 (hReject.tup2 hCheck)),?_⟩
  intro v π keys raw
  let table := wireList (List.ofFn (flatTrapPermutation π))
  let a : Fin 4 → Str := ![unary (7^v),table,nativePacketKeys keys,raw]
  let w := tup (List.ofFn a)
  let n := 36*(3*7^v)
  have hA (j : Fin 4) : field j w = a j := hF j a
  have hCount' : count w = unary raw.length := by
    change unary (field 3 w).length = _
    rw [hA]
    rfl
  have hWidth' : width w = unary n := by
    change size (selfDelim (field 0 w)) = _
    rw [hA]
    have hInput : selfDelim (unary (7^v)) = input (![7^v] : Fin 1 → ℕ) := by simp [input,tup]
    change size (selfDelim (unary (7^v))) = _
    rw [hInput,hs]
    change unary (36*3*7^v) = unary (36*(3*7^v))
    rw [Nat.mul_assoc]
  have hSelect' : select w = unary (if raw.length < n then 0 else 1) := by
    change enough (tup [count w,width w]) = _
    rw [hCount',hWidth']
    exact he ![raw.length,n]
  have hReject' : reject w = [false] := by simp [reject,StringTransducers.rewriteBits]
  change pick (tup [select w,tup [reject w,check w]]) = _
  rw [hSelect',hReject']
  by_cases hFit : n ≤ raw.length
  · let report (i : Fin n) := raw.getD i.val false
    have hReport : List.ofFn report = raw.take n := by
      apply List.ext_getElem
      · simp only [List.length_ofFn,List.length_take,Nat.min_eq_left hFit]
      · intro i hi hj
        rw [List.getElem_ofFn,List.getElem_take]
        exact List.getD_eq_getElem _ _ _
    have hRaw : List.ofFn report ++ raw.drop n = raw := hReport ▸ List.take_append_drop n raw
    have hAt : check w = [decide (zeroSyndromeAccepted v π (syndromeReportKeys (runSyndromeKeys keys))
        (syndromeRawPackets report))] := by
      have hz := hc π keys report (raw.drop n)
      rw [hRaw] at hz
      exact hz
    rw [if_neg (Nat.not_lt_of_ge hFit),if_pos hFit,hp _ _ (by simp)]
    exact hAt
  · rw [if_pos (Nat.lt_of_not_ge hFit),if_neg hFit,hp _ _ (by simp)]
    rfl

end QSampVerif.TriorthogonalCCZ

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeContextCommands


set_option autoImplicit false
set_option maxRecDepth 5500
set_option maxHeartbeats 2300000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity HonestSourceEval

private noncomputable def cvqcPrivate7_phaseEval {v depth ambient : ℕ} {before after : List PreparationTreeKind}
    (P : CCZGlobalPreparationLayout v depth ambient before after) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tracks : Fin 4 ≃ Bool × Fin 2) (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
    (round : CCZDistillationRound) : EvalCircuit :=
  match round with
  | .outerEncoder => nativeOuterEncoderEval (CCZTreeNode.placePackets (cczEncoderPacket node) P.place)
  | .use i s => packetCliffordEval (cczUseReadGateWord s) (cczUseReadWord s) (P.useReadPlace node member split tracks i s)
  | .syndrome => nativeSyndromeEval (CCZTreeNode.placePackets (node.syndromePacket member) P.place)
  | .outerDecoder => nativeOuterDecoderEval (CCZTreeNode.placePackets (node.decoderInputPacket member) P.place)
  | .decoderH g => nativeBellReadEval (pairs := 1) (CCZTreeNode.placePackets (cczDecoderBellPacket node member g) P.place)

private theorem cvqcPrivate7_phaseEval_wires {v depth ambient : ℕ} {before after : List PreparationTreeKind}
    (P : CCZGlobalPreparationLayout v depth ambient before after) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tracks : Fin 4 ≃ Bool × Fin 2) (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
    (round : CCZDistillationRound) : (cvqcPrivate7_phaseEval P split tracks node member round).N = ambient := by
  cases round <;> rfl

/-- The literal evaluator of one native CCZ round on the original
placed prover core. For a decoder H, the third key role is its
recipient and only the first two packets are physically read. -/
noncomputable def CCZGlobalPreparationLayout.roundEval {v depth ambient : ℕ} {before after : List PreparationTreeKind}
    (P : CCZGlobalPreparationLayout v depth ambient before after) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tracks : Fin 4 ≃ Bool × Fin 2) (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
    (k : Fin cczDistillationNodeRounds) : EvalCircuit :=
  cvqcPrivate7_phaseEval P split tracks node member (cczDistillationRoundAt k)

theorem CCZGlobalPreparationLayout.roundEval_wires {v depth ambient : ℕ} {before after : List PreparationTreeKind}
    (P : CCZGlobalPreparationLayout v depth ambient before after) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tracks : Fin 4 ≃ Bool × Fin 2) (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
    (k : Fin cczDistillationNodeRounds) : (P.roundEval split tracks node member k).N = ambient :=
  cvqcPrivate7_phaseEval_wires P split tracks node member (cczDistillationRoundAt k)

/-- Every native CCZ node command and its unpadded report fit the same
public capacities, including the two bundled CNOT preludes. -/
theorem CCZGlobalPreparationLayout.roundEval_capacity {v depth ambient : ℕ} {before after : List PreparationTreeKind}
    (P : CCZGlobalPreparationLayout v depth ambient before after) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tracks : Fin 4 ≃ Bool × Fin 2) (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
    (k : Fin cczDistillationNodeRounds) :
    let E := P.roundEval split tracks node member k
    E.circ.flatten.length ≤ 195*(3*7^v) ∧ E.outW.length ≤ 36*(3*7^v) := by
  intro E
  change (cvqcPrivate7_phaseEval P split tracks node member (cczDistillationRoundAt k)).circ.flatten.length ≤ _ ∧
    (cvqcPrivate7_phaseEval P split tracks node member (cczDistillationRoundAt k)).outW.length ≤ _
  cases h : cczDistillationRoundAt k with
  | outerEncoder =>
    simp only [cvqcPrivate7_phaseEval,nativeOuterEncoderEval,packetCliffordEval_gateLength,packetCliffordEval_reportLength,
      List.length_map,outerEncoderWord_length,List.length_nil,zero_mul,Nat.zero_le,and_true]
    exact Nat.mul_le_mul_right _ (by decide)
  | use i s =>
    simp only [cvqcPrivate7_phaseEval,packetCliffordEval_gateLength,packetCliffordEval_reportLength]
    exact ⟨Nat.mul_le_mul_right _ ((cczUseReadGateWord_bound s).trans (by decide)),
      Nat.mul_le_mul_right _ ((cczUseReadWord_bound s).trans (by decide))⟩
  | syndrome =>
    have hRead : (syndromeXReadSites ++ syndromeZReadSites).length = 36 := by decide
    simp only [cvqcPrivate7_phaseEval,nativeSyndromeEval,packetCliffordEval_gateLength,packetCliffordEval_reportLength,
      nativeSyndromeGateWord_length,hRead,le_refl,and_self]
  | outerDecoder =>
    simp only [cvqcPrivate7_phaseEval,nativeOuterDecoderEval,packetCliffordEval_gateLength,packetCliffordEval_reportLength,
      List.length_map,outerDecoderWord_length,List.length_nil,zero_mul,Nat.zero_le,and_true]
    exact Nat.mul_le_mul_right _ (by decide)
  | decoderH g =>
    simp only [cvqcPrivate7_phaseEval,nativeBellReadEval,packetCliffordEval_gateLength,packetCliffordEval_reportLength,
      nativeBellReadGateWord_length,List.length_finRange]
    exact ⟨Nat.mul_le_mul_right _ (by decide),Nat.mul_le_mul_right _ (by decide)⟩

private theorem cvqcPrivate7_commandContextArgs_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ ambient gates reports width (readRows readOrigins writeRows writeOrigins : Str),
      f (tup [unary ambient,unary gates,unary reports,unary width,tup [readRows,readOrigins,writeRows,writeOrigins]]) =
        tup [unary ambient,unary gates,unary reports,readRows,unary width] := by
  choose field hField hF using (fun j : Fin 5 => tupField_polytime j)
  obtain ⟨read,hRead,hr⟩ := tupField_polytime (0 : Fin 4)
  let rows := read ∘ field 4
  let args := [field 0,field 1,field 2,rows,field 3]
  refine ⟨fun w => tup (args.map fun f => f w),UnaryTupleArithmetic.tuple_polytime args ?_,?_⟩
  · intro f hf
    simp only [args,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    all_goals first | exact hField _ | exact hRead.comp (hField 4)
  intro ambient gates reports width r o u p
  let a : Fin 5 → Str := ![unary ambient,unary gates,unary reports,unary width,tup [r,o,u,p]]
  let w := tup (List.ofFn a)
  have hA (j : Fin 5) : field j w = a j := hF j a
  have hRows : rows w = r := (congrArg read (hA 4)).trans (hr ![r,o,u,p])
  change tup [field 0 w,field 1 w,field 2 w,rows w,field 3 w] = _
  rw [hA,hA,hA,hRows,hA]
  rfl

private theorem cvqcPrivate7_decoderHBellRows_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {v depth ambient : ℕ} {before after : List PreparationTreeKind}
    (P : CCZGlobalPreparationLayout v depth ambient before after) (node : CCZTreeNode depth)
    (member : CCZPublicMembers depth) (g : Fin 11),
      f (packetRows (CCZTreeNode.placePackets (cczDecoderHKeyPacket node member g) P.place)) =
        packetRows (CCZTreeNode.placePackets (cczDecoderBellPacket node member g) P.place) := by
  choose field hField hF using (fun r : Fin 3 => tupField_polytime r)
  refine ⟨fun w => tup [field 0 w,field 1 w],(hField 0).tup2 (hField 1),?_⟩
  intro v depth ambient before after P node member g
  let key := CCZTreeNode.placePackets (cczDecoderHKeyPacket node member g) P.place
  let bell := CCZTreeNode.placePackets (cczDecoderBellPacket node member g) P.place
  let word (r : Fin 3) := wireList (List.ofFn fun j : Fin (3*7^v) => key (r,j))
  let w := packetRows key
  have hAt (r : Fin 3) : field r w = word r := hF r word
  have hKey (r : Fin 2) (j : Fin (3*7^v)) : key (r.castAdd 1,j) = bell (r,j) := by
    change P.place (Sum.inr (node,(Fin.append (cczDecoderBellPacketChoice g) (fun _ : Fin 1 =>
      CCZPacketChoice.fixed (CCZNodeAuxPacket.decoderH g 1)) (r.castAdd 1)).selected (member node)),j) = _
    rw [Fin.append_left]
    rfl
  change tup [field 0 w,field 1 w] = packetRows bell
  rw [hAt,hAt]
  have h2 (r : Fin 2) : word (r.castAdd 1) = wireList (List.ofFn fun j : Fin (3*7^v) => bell (r,j)) :=
    congrArg wireList (congrArg List.ofFn (funext (hKey r)))
  have h0 := h2 0
  have h1 := h2 1
  change word 0 = _ at h0
  change word 1 = _ at h1
  rw [h0,h1]
  rfl

private theorem cvqcPrivate7_adjustBellCommandArgs_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {v depth ambient : ℕ} {before after : List PreparationTreeKind}
    (P : CCZGlobalPreparationLayout v depth ambient before after) (node : CCZTreeNode depth)
    (member : CCZPublicMembers depth) (g : Fin 11) (gates reports : ℕ),
      f (tup [unary ambient,unary gates,unary reports,
        packetRows (CCZTreeNode.placePackets (cczDecoderHKeyPacket node member g) P.place),unary (3*7^v)]) =
      tup [unary ambient,unary gates,unary reports,
        packetRows (CCZTreeNode.placePackets (cczDecoderBellPacket node member g) P.place),unary (3*7^v)] := by
  obtain ⟨bell,hBell,hb⟩ := cvqcPrivate7_decoderHBellRows_polytime
  choose field hField hF using (fun j : Fin 5 => tupField_polytime j)
  let rows := bell ∘ field 3
  let args := [field 0,field 1,field 2,rows,field 4]
  refine ⟨fun w => tup (args.map fun f => f w),UnaryTupleArithmetic.tuple_polytime args ?_,?_⟩
  · intro f hf
    simp only [args,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    all_goals first | exact hField _ | exact hBell.comp (hField 3)
  intro v depth ambient before after P node member g gates reports
  let r := packetRows (CCZTreeNode.placePackets (cczDecoderHKeyPacket node member g) P.place)
  let a : Fin 5 → Str := ![unary ambient,unary gates,unary reports,r,unary (3*7^v)]
  let w := tup (List.ofFn a)
  have hA (j : Fin 5) : field j w = a j := hF j a
  have hRows := (congrArg bell (hA 3)).trans (hb P node member g)
  change tup [field 0 w,field 1 w,field 2 w,bell (field 3 w),field 4 w] = _
  rw [hA,hA,hA,hRows,hA]
  rfl

private theorem cvqcPrivate7_useCommandDispatch_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {v depth ambient : ℕ} {before after : List PreparationTreeKind}
    (P : CCZGlobalPreparationLayout v depth ambient before after) (node : CCZTreeNode depth)
    (member : CCZPublicMembers depth) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (i : Fin 14) (s : Fin 10) (gates reports : ℕ),
      16*(3*7^v) ≤ gates → 16*(3*7^v) ≤ reports →
      let place := P.useReadPlace node member split tracks i s
      f (tup [unary (finProdFinEquiv (i,s)).val,
        tup [unary ambient,unary gates,unary reports,packetRows place,unary (3*7^v)]]) =
        NativeProgramEncoding.evalProgram ambient gates reports
          (packetCliffordEval (cczUseReadGateWord s) (cczUseReadWord s) place) le_rfl := by
  let E : Fin 14 × Fin 10 ≃ Fin 140 := finProdFinEquiv
  choose action hAction hAt using (fun s : Fin 10 => cczUseReadProgram_polytime s)
  obtain ⟨lookup,hLookup,hl⟩ := unaryTupleLookup_polytime
  choose pair hPair hP using (fun j : Fin 2 => tupField_polytime j)
  let all (w : Str) := tup ((List.ofFn fun a : Fin 140 => action (E.symm a).2 ∘ pair 1).map fun f => f w)
  have hAll : PolyTimeComputable all := by
    apply UnaryTupleArithmetic.tuple_polytime
    intro f hf
    obtain ⟨a,rfl⟩ := List.mem_ofFn.mp hf
    exact (hAction (E.symm a).2).comp (hPair 1)
  refine ⟨fun w => lookup (tup [pair 0 w,all w]),hLookup.comp ((hPair 0).tup2 hAll),?_⟩
  intro v depth ambient before after P node member split tracks i s gates reports hg hr place
  let a := E (i,s)
  let args := tup [unary ambient,unary gates,unary reports,packetRows place,unary (3*7^v)]
  let w := tup [unary a.val,args]
  have hW : pair 1 w = args := hP 1 ![unary a.val,args]
  change lookup (tup [pair 0 w,all w]) = _
  rw [show pair 0 w = unary a.val from hP 0 ![unary a.val,args]]
  unfold all
  rw [List.map_ofFn,hl _ _ (by simp only [List.length_ofFn]; exact a.isLt),List.getElem_ofFn]
  change action (E.symm a).2 (pair 1 w) = _
  rw [hW,show E.symm a = (i,s) from E.symm_apply_apply (i,s)]
  exact hAt s place gates reports ((Nat.mul_le_mul_right _ (cczUseReadGateWord_bound s)).trans hg)
    ((Nat.mul_le_mul_right _ (cczUseReadWord_bound s)).trans hr)

private theorem cvqcPrivate7_decoderCommand_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {n m : ℕ} (place : Fin 42 × Fin n ↪ Fin m) (gates reports : ℕ), 177*n ≤ gates →
      f (tup [unary m,unary gates,unary reports,packetRows place,unary n]) =
        NativeProgramEncoding.evalProgram m gates reports (nativeOuterDecoderEval place) le_rfl := by
  exact nativeOuterDecoderProgram_polytime.imp (fun f hf =>
    ⟨hf.1,fun p gates reports hG => hf.2 p gates reports (by simpa only [outerDecoderWord_length] using hG)⟩)

/-- The evaluator command and checked reply use exactly the same placed
context. A single polynomial-time dispatcher covers all native rounds. -/
theorem cczRoundProgramFromContext_polytime (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {v depth ambient : ℕ} {before after : List PreparationTreeKind}
    (P : CCZGlobalPreparationLayout v depth ambient before after) (node : CCZTreeNode depth)
    (member : CCZPublicMembers depth) (k : Fin cczDistillationNodeRounds) (gates reports : ℕ),
      195*(3*7^v) ≤ gates → 36*(3*7^v) ≤ reports →
      f (tup [unary k.val,tup [unary ambient,unary gates,unary reports,unary (3*7^v),
        P.roundPacketContext split tracks node member k]]) =
        NativeProgramEncoding.evalProgram ambient gates reports (P.roundEval split tracks node member k)
          (P.roundEval_wires split tracks node member k).le := by
  obtain ⟨pre,hPre,hp⟩ := cvqcPrivate7_commandContextArgs_polytime
  obtain ⟨encode,hEncode,he⟩ := nativeOuterEncoderProgram_polytime
  obtain ⟨use,hUse,hu⟩ := cvqcPrivate7_useCommandDispatch_polytime
  obtain ⟨syndrome,hSyndrome,hsy⟩ := nativeSyndromeProgram_polytime
  obtain ⟨decode,hDecode,hd⟩ := cvqcPrivate7_decoderCommand_polytime
  obtain ⟨bell,hBell,hb⟩ := nativeBellReadProgram_polytime 1
  obtain ⟨adjust,hAdjust,ha⟩ := cvqcPrivate7_adjustBellCommandArgs_polytime
  let finish (_ : Fin 11) := bell ∘ adjust
  obtain ⟨dispatch,hDispatch,h⟩ := nativeCCZNodeDispatcher_polytime hEncode hUse hSyndrome hDecode
    (finishH := finish) (fun _ => hBell.comp hAdjust)
  choose field hField hF using (fun j : Fin 2 => tupField_polytime j)
  let data := pre ∘ field 1
  have hData : PolyTimeComputable data := hPre.comp (hField 1)
  let args (w : Str) := tup [field 0 w,data w,data w]
  have hArgs : PolyTimeComputable args := by
    apply UnaryTupleArithmetic.tuple_polytime [field 0,data,data]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals first | exact hField 0 | exact hData
  refine ⟨dispatch ∘ args,hDispatch.comp hArgs,?_⟩
  intro v depth ambient before after P node member k gates reports hg hr
  let q := tup [unary ambient,unary gates,unary reports,unary (3*7^v),P.roundPacketContext split tracks node member k]
  let w := tup [unary k.val,q]
  have hQ : field 1 w = q := hF 1 ![unary k.val,q]
  change dispatch (tup [field 0 w,data w,data w]) = _
  rw [show field 0 w = unary k.val from hF 0 ![unary k.val,q],h]
  have hDataAt : data w = pre q := congrArg pre hQ
  rw [hDataAt]
  have hPreCtx {reads writes : ℕ} (read : Fin reads ↪ CCZTreePacket depth) (write : Fin writes ↪ CCZTreePacket depth) :
      pre (tup [unary ambient,unary gates,unary reports,unary (3*7^v),P.packetContext read write]) =
        tup [unary ambient,unary gates,unary reports,packetRows (CCZTreeNode.placePackets read P.place),unary (3*7^v)] :=
    hp _ _ _ _ _ _ _ _
  unfold q CCZGlobalPreparationLayout.roundPacketContext
  change _ = NativeProgramEncoding.evalProgram ambient gates reports
    (cvqcPrivate7_phaseEval P split tracks node member (cczDistillationRoundAt k))
    (cvqcPrivate7_phaseEval_wires P split tracks node member (cczDistillationRoundAt k)).le
  cases cczDistillationRoundAt k <;> dsimp only
  case outerEncoder =>
    rw [hPreCtx]
    exact he _ _ _ (by omega)
  case use i s =>
    rw [hPreCtx]
    exact hu P node member split tracks i s gates reports (by omega) (by omega)
  case syndrome =>
    rw [hPreCtx]
    exact hsy _ _ _ (by rwa [nativeSyndromeGateWord_length]) hr
  case outerDecoder =>
    rw [hPreCtx]
    exact hd _ _ _ (by omega)
  case decoderH g =>
    rw [hPreCtx]
    change bell (adjust _) = _
    rw [ha P node member g gates reports]
    exact hb _ _ _ (by omega) (by omega)

/-- Later member choices leave the original public send word unchanged. -/
theorem CCZGlobalPreparationLayout.roundCommand_agrees {v depth ambient : ℕ}
    {before after : List PreparationTreeKind} (P : CCZGlobalPreparationLayout v depth ambient before after)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (node : CCZTreeNode depth)
    (m m' : CCZPublicMembers depth) (k : Fin cczDistillationNodeRounds) (gates reports : ℕ)
    (hg : 195*(3*7^v) ≤ gates) (hr : 36*(3*7^v) ≤ reports)
    (hEarlier : ∀ u : CCZTreeNode depth, (cczTreeNodeOrdinal u).val < (cczTreeNodeOrdinal node).val → m u = m' u)
    (hLocal : ∀ i g, cczMemberSignalRound i g < k.val → m node i g = m' node i g) :
    NativeProgramEncoding.evalProgram ambient gates reports (P.roundEval split tracks node m k)
      (P.roundEval_wires split tracks node m k).le =
    NativeProgramEncoding.evalProgram ambient gates reports (P.roundEval split tracks node m' k)
      (P.roundEval_wires split tracks node m' k).le := by
  obtain ⟨f,_,h⟩ := cczRoundProgramFromContext_polytime split tracks
  rw [← h P node m k gates reports hg hr,← h P node m' k gates reports hg hr,
    P.roundPacketContext_agrees split tracks node m m' k hEarlier hLocal]

/-- Uniform public send command for every native CCZ round. Its address
lookup uses the same chronological state and original roster as the
private typed reply step. -/
theorem cczRoundCommandFromState_polytime (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {v depth ambient : ℕ} {before after : List PreparationTreeKind}
    (P : CCZGlobalPreparationLayout v depth ambient before after) (node : CCZTreeNode depth)
    (k : Fin cczDistillationNodeRounds) (first : ℕ) (s : NativeCCZVerifierState) (gates reports : ℕ),
      42*(first+cczDistillationNodes depth) ≤ s.controls.length →
      (∀ entry ∈ s.controls, entry.length ≤ 2) →
      195*(3*7^v) ≤ gates → 36*(3*7^v) ≤ reports →
      f (tup [unary ambient,unary gates,unary reports,
        tup [unary k.val,unary (4^depth),unary (cczDistillationNodes depth),unary (cczTreeNodeOrdinal node).val,
          unary before.length,unary (3*7^v),unary first,s.code,tup P.roster]]) =
        NativeProgramEncoding.evalProgram ambient gates reports (P.roundEval split tracks node (cczStateMembers first s) k)
          (P.roundEval_wires split tracks node (cczStateMembers first s) k).le := by
  obtain ⟨ctx,hCtx,hc⟩ := cczRoundPlacedContextFromState_polytime split tracks
  obtain ⟨command,hCommand,hQ⟩ := cczRoundProgramFromContext_polytime split tracks
  choose outer hOuter hO using (fun j : Fin 4 => tupField_polytime j)
  choose field hField hF using (fun j : Fin 9 => tupField_polytime j)
  let item (j : Fin 9) := field j ∘ outer 3
  have hItem (j : Fin 9) : PolyTimeComputable (item j) := (hField j).comp (hOuter 3)
  let options := [outer 0,outer 1,outer 2,item 5,ctx ∘ outer 3]
  let payload (w : Str) := tup (options.map fun f => f w)
  have hPayload : PolyTimeComputable payload := by
    apply UnaryTupleArithmetic.tuple_polytime options
    intro f hf
    simp only [options,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    all_goals first | exact hOuter _ | exact hItem 5 | exact hCtx.comp (hOuter 3)
  refine ⟨fun w => command (tup [item 0 w,payload w]),hCommand.comp ((hItem 0).tup2 hPayload),?_⟩
  intro v depth ambient before after P node k first s gates reports hFit hWidth hG hR
  let a : Fin 9 → Str := ![unary k.val,unary (4^depth),unary (cczDistillationNodes depth),unary (cczTreeNodeOrdinal node).val,
    unary before.length,unary (3*7^v),unary first,s.code,tup P.roster]
  let q := tup (List.ofFn a)
  let b : Fin 4 → Str := ![unary ambient,unary gates,unary reports,q]
  let w := tup (List.ofFn b)
  have hAt (j : Fin 4) : outer j w = b j := hO j b
  have hP (j : Fin 9) : item j w = a j := (congrArg (field j) (hAt 3)).trans (hF j a)
  have hCtxAt : ctx (outer 3 w) = P.roundPacketContext split tracks node (cczStateMembers first s) k :=
    (congrArg ctx (hAt 3)).trans (hc P node k first s hFit hWidth)
  change command (tup [item 0 w,tup [outer 0 w,outer 1 w,outer 2 w,item 5 w,ctx (outer 3 w)]]) = _
  rw [hP,hAt,hAt,hAt,hP,hCtxAt]
  exact hQ P node (cczStateMembers first s) k gates reports hG hR

end QSampVerif.TriorthogonalCCZ

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_TriorthogonalNativeSyndromeFourier


set_option autoImplicit false
set_option maxRecDepth 5500
set_option maxHeartbeats 2300000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode PauliBinary CCZInjection
open scoped Classical Matrix

private abbrev cvqcPrivate8_SyndromeXCoordinate (v : ℕ) := Fin 3 × Fin 3 × Positions v
private abbrev cvqcPrivate8_SyndromeXWord (v : ℕ) := Fin 3 → Fin 3 → Report v
private abbrev cvqcPrivate8_SyndromeXSize (v : ℕ) := 3*(3*(3*7^v))

private def cvqcPrivate8_syndromeXFlat (v : ℕ) : Fin (cvqcPrivate8_SyndromeXSize v) ≃ Fin 3 × Fin 3 × Fin (3*7^v) :=
  finProdFinEquiv.symm.trans ((Equiv.refl _).prodCongr finProdFinEquiv.symm)

private def cvqcPrivate8_syndromeXIndex (v : ℕ) : Fin (cvqcPrivate8_SyndromeXSize v) ≃ cvqcPrivate8_SyndromeXCoordinate v :=
  (cvqcPrivate8_syndromeXFlat v).trans ((Equiv.refl _).prodCongr ((Equiv.refl _).prodCongr finProdFinEquiv.symm))

private def cvqcPrivate8_syndromeXAmbient {v ambient : ℕ} (place : Fin 78 × Fin (3*7^v) ↪ Fin ambient) :
    Fin (cvqcPrivate8_SyndromeXSize v) ↪ Fin ambient where
  toFun i := let a := cvqcPrivate8_syndromeXIndex v i; place (syndromeXSite a.1 a.2.1,finProdFinEquiv a.2.2)
  inj' := by
    intro i j h
    apply (cvqcPrivate8_syndromeXIndex v).injective
    let a := cvqcPrivate8_syndromeXIndex v i
    let b := cvqcPrivate8_syndromeXIndex v j
    have hEq := place.injective h
    have hPair : (a.1,a.2.1) = (b.1,b.2.1) := Sum.inl.inj (Sum.inr.inj (syndromeSites.injective (congrArg Prod.fst hEq)))
    change a = b
    exact Prod.ext (congrArg (Prod.fst : Fin 3 × Fin 3 → Fin 3) hPair)
      (Prod.ext (congrArg (Prod.snd : Fin 3 × Fin 3 → Fin 3) hPair)
        (finProdFinEquiv.injective (congrArg Prod.snd hEq)))

private theorem cvqcPrivate8_syndromeXAmbient_at {v ambient : ℕ} (place : Fin 78 × Fin (3*7^v) ↪ Fin ambient)
    (i j : Fin 3) (p : Positions v) :
    cvqcPrivate8_syndromeXAmbient place ((cvqcPrivate8_syndromeXIndex v).symm (i,j,p)) = place (syndromeXSite i j,finProdFinEquiv p) := by
  change place (syndromeXSite ((cvqcPrivate8_syndromeXIndex v) ((cvqcPrivate8_syndromeXIndex v).symm (i,j,p))).1
      ((cvqcPrivate8_syndromeXIndex v) ((cvqcPrivate8_syndromeXIndex v).symm (i,j,p))).2.1,
    finProdFinEquiv ((cvqcPrivate8_syndromeXIndex v) ((cvqcPrivate8_syndromeXIndex v).symm (i,j,p))).2.2) = _
  rw [Equiv.apply_symm_apply]

private def cvqcPrivate8_syndromeXWordEquiv (v : ℕ) : Qubits (cvqcPrivate8_SyndromeXSize v) ≃ cvqcPrivate8_SyndromeXWord v :=
  (bitsEquiv (cvqcPrivate8_SyndromeXSize v)).symm.trans ((Equiv.arrowCongr (cvqcPrivate8_syndromeXIndex v) (Equiv.refl _)).trans
    ((Equiv.curry _ _ _).trans (Equiv.piCongrRight fun _ : Fin 3 => Equiv.curry _ _ _)))

private theorem cvqcPrivate8_syndromeXWord_at (v : ℕ) (b : Qubits (cvqcPrivate8_SyndromeXSize v)) (i j : Fin 3) (p : Positions v) :
    cvqcPrivate8_syndromeXWordEquiv v b i j p = packetBit (b ((cvqcPrivate8_syndromeXIndex v).symm (i,j,p))) := rfl

private theorem cvqcPrivate8_ofFn_product {m n : ℕ} {A : Type*} (f : Fin m × Fin n → A) :
    List.ofFn (f ∘ (finProdFinEquiv : Fin m × Fin n ≃ Fin (m*n)).symm) =
      (List.finRange m).flatMap fun i => List.ofFn fun j => f (i,j) := by
  rw [List.ofFn_mul,List.flatMap_def,← List.ofFn_eq_map]
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext i
  apply congrArg List.ofFn
  funext j
  apply congrArg f
  apply (finProdFinEquiv : Fin m × Fin n ≃ Fin (m*n)).injective
  rw [Equiv.apply_symm_apply]
  apply Fin.ext
  change i.val*n+j.val = j.val+n*i.val
  ac_rfl

private theorem cvqcPrivate8_syndromeXPlacedCircuit {v ambient : ℕ} (place : Fin 78 × Fin (3*7^v) ↪ Fin ambient) :
    (packetCliffordEval (syndromeXReadSites.map PacketGate.hadamard) [] place).circ =
      (List.ofFn fun i => [Instr.h (cvqcPrivate8_syndromeXAmbient place i)] : Layered ambient) := by
  rw [packetCliffordEval_circuit,List.flatMap_map]
  change (syndromeXReadSites.flatMap fun r => List.ofFn fun p : Fin (3*7^v) => [Instr.h (place (r,p))]) = _
  have hFlat (i : Fin (cvqcPrivate8_SyndromeXSize v)) : cvqcPrivate8_syndromeXAmbient place i =
      place (syndromeXSite (cvqcPrivate8_syndromeXFlat v i).1 (cvqcPrivate8_syndromeXFlat v i).2.1,(cvqcPrivate8_syndromeXFlat v i).2.2) := by
    change place (syndromeXSite (cvqcPrivate8_syndromeXFlat v i).1 (cvqcPrivate8_syndromeXFlat v i).2.1,
      finProdFinEquiv (finProdFinEquiv.symm (cvqcPrivate8_syndromeXFlat v i).2.2)) = _
    rw [Equiv.apply_symm_apply]
  simp only [hFlat]
  let f (r : Fin 3) (a : Fin 3 × Fin (3*7^v)) := [Instr.h (place (syndromeXSite r a.1,a.2))]
  let g (a : Fin 3 × Fin (3*(3*7^v))) := f a.1 ((finProdFinEquiv : Fin 3 × Fin (3*7^v) ≃ Fin (3*(3*7^v))).symm a.2)
  change _ = List.ofFn (g ∘ (finProdFinEquiv : Fin 3 × Fin (3*(3*7^v)) ≃ Fin (cvqcPrivate8_SyndromeXSize v)).symm)
  rw [cvqcPrivate8_ofFn_product]
  unfold syndromeXReadSites
  rw [List.flatMap_assoc]
  apply List.flatMap_congr
  intro r _
  have hr := cvqcPrivate8_ofFn_product (f r)
  change (List.ofFn (syndromeXSite r)).flatMap (fun s => List.ofFn fun p => [Instr.h (place (s,p))]) =
    List.ofFn (f r ∘ (finProdFinEquiv : Fin 3 × Fin (3*7^v) ≃ Fin (3*(3*7^v))).symm)
  rw [hr,List.ofFn_eq_map,List.flatMap_map]

private theorem cvqcPrivate8_syndromeXReplace_off {v ambient : ℕ} (place : Fin 78 × Fin (3*7^v) ↪ Fin ambient)
    (x : Qubits ambient) (b : Qubits (cvqcPrivate8_SyndromeXSize v)) (row : Fin 78) (p : Positions v)
    (hRow : ∀ r j, row ≠ syndromeXSite r j) :
    (ambientPacketBasis place (Steane.replaceBits (cvqcPrivate8_syndromeXAmbient place) x b)).1 row p =
      (ambientPacketBasis place x).1 row p := by
  rw [ambientPacketBasis_used,ambientPacketBasis_used,Steane.replaceBits_outside]
  rintro ⟨k,h⟩
  exact hRow _ _ (congrArg Prod.fst (place.injective h)).symm

private theorem cvqcPrivate8_syndromeXReplace_chart {v ambient : ℕ} (place : Fin 78 × Fin (3*7^v) ↪ Fin ambient)
    (x : Qubits ambient) (b : Qubits (cvqcPrivate8_SyndromeXSize v)) :
    let a := ambientPacketBasis place x
    let A := syndromeRegisterBasis (Report v) a.1
    ambientPacketBasis place (Steane.replaceBits (cvqcPrivate8_syndromeXAmbient place) x b) =
      ((syndromeRegisterBasis (Report v)).symm (A.1,cvqcPrivate8_syndromeXWordEquiv v b,A.2.2),a.2) := by
  intro a A
  let y := Steane.replaceBits (cvqcPrivate8_syndromeXAmbient place) x b
  apply Prod.ext
  · apply (syndromeRegisterBasis (Report v)).injective
    rw [Equiv.apply_symm_apply]
    apply Prod.ext
    · funext r p
      let row := syndromeSites (.inl ((finProdFinEquiv : Fin 3 × Fin 14 ≃ Fin 42).symm r))
      change (ambientPacketBasis place y).1 row p = (ambientPacketBasis place x).1 row p
      apply cvqcPrivate8_syndromeXReplace_off
      intro i j he
      exact Sum.inl_ne_inr (syndromeSites.injective he)
    · apply Prod.ext
      · funext i j p
        change (ambientPacketBasis place y).1 (syndromeXSite i j) p = cvqcPrivate8_syndromeXWordEquiv v b i j p
        rw [ambientPacketBasis_used,cvqcPrivate8_syndromeXWord_at]
        let k := (cvqcPrivate8_syndromeXIndex v).symm (i,j,p)
        have he : cvqcPrivate8_syndromeXAmbient place k = place (syndromeXSite i j,finProdFinEquiv p) := cvqcPrivate8_syndromeXAmbient_at place i j p
        change packetBit (Steane.replaceBits (cvqcPrivate8_syndromeXAmbient place) x b (place (syndromeXSite i j,finProdFinEquiv p))) =
          packetBit (b k)
        rw [← he,Steane.replaceBits_inside]
      · funext i j p
        change (ambientPacketBasis place y).1 (syndromeZSite i j) p = (ambientPacketBasis place x).1 (syndromeZSite i j) p
        apply cvqcPrivate8_syndromeXReplace_off
        intro r s he
        exact Sum.inr_ne_inl (Sum.inr.inj (syndromeSites.injective he))
  · funext r
    change (ambientPacketBasis place y).2 r = (ambientPacketBasis place x).2 r
    rw [ambientPacketBasis_unused,ambientPacketBasis_unused]
    apply Steane.replaceBits_outside
    rintro ⟨k,h⟩
    exact r.2 ⟨_,h⟩

private theorem cvqcPrivate8_hMat_character (a b : Bool) :
    hMat a b = (Real.sqrt 2 : ℂ)⁻¹ * PauliBinary.sign (packetBit a * packetBit b) := by
  cases a <;> cases b <;> simp [hMat,packetBit,PauliBinary.sign]

private theorem cvqcPrivate8_sign_sum {A : Type*} (s : Finset A) (a : A → ZMod 2) :
    PauliBinary.sign (∑ i ∈ s, a i) = ∏ i ∈ s, PauliBinary.sign (a i) := by
  induction s using Finset.induction_on with
  | empty => simp [PauliBinary.sign]
  | insert j s hj ih => rw [Finset.sum_insert hj,Finset.prod_insert hj,PauliBinary.sign_add,ih]

private theorem cvqcPrivate8_syndromeXKernel {v ambient : ℕ} (place : Fin 78 × Fin (3*7^v) ↪ Fin ambient)
    (x : Qubits ambient) (b : Qubits (cvqcPrivate8_SyndromeXSize v)) :
    let z := ((syndromeRegisterBasis (Report v)) (ambientPacketBasis place x).1).2.1
    let B := cvqcPrivate8_syndromeXWordEquiv v b
    (∏ k, hMat (x (cvqcPrivate8_syndromeXAmbient place k)) (b k)) =
      ∏ i : Fin 3, ∏ j : Fin 3, plusTrapScale (Positions v) * PauliBinary.sign (z i j ⬝ᵥ B i j) := by
  intro z B
  let f (g : cvqcPrivate8_SyndromeXCoordinate v) :=
    hMat (x (cvqcPrivate8_syndromeXAmbient place ((cvqcPrivate8_syndromeXIndex v).symm g))) (b ((cvqcPrivate8_syndromeXIndex v).symm g))
  have hreindex : (∏ k, hMat (x (cvqcPrivate8_syndromeXAmbient place k)) (b k)) =
      ∏ i : Fin 3, ∏ j : Fin 3, ∏ p : Positions v, f (i,j,p) := by
    calc
      _ = ∏ g, f g := (Equiv.prod_comp (cvqcPrivate8_syndromeXIndex v).symm
        (fun k => hMat (x (cvqcPrivate8_syndromeXAmbient place k)) (b k))).symm
      _ = ∏ i : Fin 3, ∏ u : Fin 3 × Positions v, f (i,u) := Fintype.prod_prod_type f
      _ = _ := by
        apply Finset.prod_congr rfl
        intro i _
        exact Fintype.prod_prod_type (fun u : Fin 3 × Positions v => f (i,u))
  rw [hreindex]
  apply Finset.prod_congr rfl
  intro i _
  apply Finset.prod_congr rfl
  intro j _
  unfold plusTrapScale dotProduct
  rw [cvqcPrivate8_sign_sum]
  have hScale : ((Real.sqrt 2 : ℂ)⁻¹ ^ Fintype.card (Positions v)) =
      ∏ _ : Positions v, (Real.sqrt 2 : ℂ)⁻¹ := by simp
  rw [hScale,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p _
  change hMat (x (cvqcPrivate8_syndromeXAmbient place ((cvqcPrivate8_syndromeXIndex v).symm (i,j,p)))) (b ((cvqcPrivate8_syndromeXIndex v).symm (i,j,p))) = _
  rw [cvqcPrivate8_syndromeXAmbient_at,cvqcPrivate8_hMat_character]
  have hx : z i j p = packetBit (x (place (syndromeXSite i j,finProdFinEquiv p))) := ambientPacketBasis_used place x _ p
  rw [hx,show B i j p = _ from cvqcPrivate8_syndromeXWord_at v b i j p]

/-- The exact placed syndrome evaluator gives the native branch amplitude
on arbitrary entangled states, with the raw X/Z values specified by the
actual ambient output basis and the other coordinates retaining coherence. -/
theorem nativeSyndromeEval_run {v ambient : ℕ} (place : Fin 78 × Fin (3*7^v) ↪ Fin ambient)
    (φ : RegisterBasis v 78 → AmbientPacketReference place → ℂ) (x : Qubits ambient) :
    let b := ambientPacketBasis place x
    let a := syndromeRegisterBasis (Report v) b.1
    runLayered (nativeSyndromeEval place).circ (ambientPacketState place φ) x =
      physicalSyndromeRead (runSyndromeCipher φ) (a.2.2,a.2.1) a.1 b.2 := by
  intro chart a
  let pre : Layered ambient := (packetCliffordEval (syndromeCNOTWord.map PacketGate.cnot) [] place).circ
  let post : Layered ambient := List.ofFn fun i => [Instr.h (cvqcPrivate8_syndromeXAmbient place i)]
  have hCircuit : (nativeSyndromeEval place).circ = pre ++ post := by
    unfold nativeSyndromeEval nativeSyndromeGateWord
    rw [packetCliffordEval_circuit,List.flatMap_append]
    congr 1
    · exact (packetCliffordEval_circuit _ _ place).symm
    · exact (packetCliffordEval_circuit _ _ place).symm.trans (cvqcPrivate8_syndromeXPlacedCircuit place)
  rw [hCircuit]
  change runLayered (pre ++ post) (ambientPacketState place φ) x = _
  have hRun : runLayered (pre ++ post) (ambientPacketState place φ) =
      runLayered post (runLayered pre (ambientPacketState place φ)) := List.foldl_append ..
  rw [hRun,show runLayered pre (ambientPacketState place φ) = _ from nativeSyndromeCnotEval_run place φ]
  unfold post
  rw [runPlacedHadamards]
  unfold physicalSyndromeRead
  rw [← Equiv.sum_comp (cvqcPrivate8_syndromeXWordEquiv v).symm]
  apply Finset.sum_congr rfl
  intro B _
  let b := (cvqcPrivate8_syndromeXWordEquiv v).symm B
  change (∏ k, hMat (x (cvqcPrivate8_syndromeXAmbient place k)) (b k)) * ambientPacketState place (runSyndromeCipher φ)
      (Steane.replaceBits (cvqcPrivate8_syndromeXAmbient place) x b) = _
  rw [cvqcPrivate8_syndromeXKernel]
  unfold ambientPacketState
  rw [cvqcPrivate8_syndromeXReplace_chart,Equiv.apply_symm_apply]

/-- The original X-then-Z wire list decodes to precisely the Z/X branch used
by the syndrome analysis. -/
theorem nativeSyndromeEval_rawPackets {v ambient : ℕ} (place : Fin 78 × Fin (3*7^v) ↪ Fin ambient)
    (x : Qubits ambient) :
    let q := syndromeRegisterBasis (Report v) (ambientPacketBasis place x).1
    syndromeRawPackets (HonestSourceEval.evalReport (nativeSyndromeEval place) (36*(3*7^v)) x) = (q.2.2,q.2.1) := by
  intro q
  let raw := HonestSourceEval.evalReport (nativeSyndromeEval place) (36*(3*7^v)) x
  have hCell (i : Fin (36*(3*7^v))) : raw i =
      let j := (finProdFinEquiv : Fin 36 × Fin (3*7^v) ≃ Fin (36*(3*7^v))).symm i
      x (place (syndromeReadSite j.1,j.2)) := by
    change (((nativeSyndromeEval place).outW[i.val]?).map x).getD false = _
    rw [nativeSyndromeEval_readout]
    let f (j : Fin (36*(3*7^v))) : Fin ambient :=
        let p := (finProdFinEquiv : Fin 36 × Fin (3*7^v) ≃ Fin (36*(3*7^v))).symm j
        place (syndromeReadSite p.1,p.2)
    change ((List.ofFn f)[i.val]?.map x).getD false = x (f i)
    have hi : i.val < (List.ofFn f).length := by simpa only [List.length_ofFn] using i.isLt
    rw [List.getElem?_eq_getElem hi,List.getElem_ofFn]
    rfl
  have hBit (i : Fin 36) (p : Positions v) :
      nativeRawPacket raw i p = (ambientPacketBasis place x).1 (syndromeReadSite i) p := by
    unfold nativeRawPacket
    rw [hCell,Equiv.symm_apply_apply,ambientPacketBasis_used]
    exact (by decide : ∀ b : Bool, (b.toNat : ZMod 2) = packetBit b) _
  change syndromeRawPackets raw = _
  apply Prod.ext <;> funext i j p
  · rw [show (syndromeRawPackets raw).1 i j p = _ from hBit (syndromeReadIndex (.inr (i,j))) p]
    change (ambientPacketBasis place x).1 (syndromeReadSite (syndromeReadIndex (.inr (i,j)))) p =
      (ambientPacketBasis place x).1 (syndromeZSite i j) p
    simp [syndromeReadSite]
  · rw [show (syndromeRawPackets raw).2 i j p = _ from hBit (syndromeReadIndex (.inl (i,j))) p]
    change (ambientPacketBasis place x).1 (syndromeReadSite (syndromeReadIndex (.inl (i,j)))) p =
      (ambientPacketBasis place x).1 (syndromeXSite i j) p
    simp [syndromeReadSite]

/-- A fixed syndrome report leaves the full coherent 42-packet output
and the original spectator assignment. -/
theorem nativeSyndromeEval_atReport {v ambient : ℕ} (place : Fin 78 × Fin (3*7^v) ↪ Fin ambient)
    (φ : RegisterBasis v 78 → AmbientPacketReference place → ℂ) (raw : SyndromeRegisters (Report v))
    (payload : RegisterBasis v 42) (r : AmbientPacketReference place) :
    let x := (ambientPacketBasis place).symm ((syndromeRegisterBasis (Report v)).symm (payload,raw.2,raw.1),r)
    runLayered (nativeSyndromeEval place).circ (ambientPacketState place φ) x =
      physicalSyndromeRead (runSyndromeCipher φ) raw payload r := by
  intro x
  simpa only [x,Equiv.apply_symm_apply,Prod.eta] using nativeSyndromeEval_run place φ x

end QSampVerif.TriorthogonalCCZ

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolCCZStaticPadPatch


set_option autoImplicit false
set_option maxHeartbeats 2300000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode PauliBinary HonestSourceEval UnaryTupleArithmetic

/-- The decoder receives just the original 42 data keys after the syndrome
CNOTs. The keys of the measured syndrome ancillas are retired. -/
private theorem cvqcPrivate9_nativeSyndromeDataKeyTable_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {v : ℕ} (keys : RegisterKeys v 78),
      f (nativePacketKeys keys) = nativePacketKeys (syndromeDataKeys keys) := by
  let select (r : Fin 42) : Fin 78 :=
    let a := (finProdFinEquiv : Fin 3 × Fin 14 ≃ Fin 42).symm r
    syndromeDataSite a.1 a.2
  choose field hField hF using (fun r : Fin 42 => tupField_polytime (select r))
  refine ⟨fun w => tup ((List.ofFn field).map fun f => f w),tuple_polytime (List.ofFn field) ?_,?_⟩
  · intro f hf
    obtain ⟨r,rfl⟩ := List.mem_ofFn.mp hf
    exact hField r
  intro v keys
  change tup ((List.ofFn field).map fun f => f (nativePacketKeys keys)) = _
  rw [List.map_ofFn]
  apply congrArg (tup ∘ List.ofFn)
  funext r
  exact hF r (fun j : Fin 78 => nativePacketKey (keys j))

open Classical in
/-- A passing original syndrome reply commits the surviving data-pad map.
A malformed or rejected reply has no update. -/
theorem nativeCCZSyndromePadPatch_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {v : ℕ} (π : Equiv.Perm (Positions v)) (keys : RegisterKeys v 78) (raw : Str),
      f (tup [unary (7^v),wireList (List.ofFn (flatTrapPermutation π)),nativePacketKeys keys,raw]) =
        if 36*(3*7^v) ≤ raw.length ∧ zeroSyndromeAccepted v π (syndromeReportKeys (runSyndromeKeys keys))
            (syndromeRawPackets (fun i => raw.getD i.val false)) then
          encOpt (some (nativePacketKeys (syndromeDataKeys (runSyndromeKeys keys)))) else [false] := by
  obtain ⟨check,hCheck,hc⟩ := nativeSyndromeClippedReply_polytime
  obtain ⟨update,hUpdate,hu⟩ := nativeSyndromeKeys_polytime
  obtain ⟨data,hData,hd⟩ := cvqcPrivate9_nativeSyndromeDataKeyTable_polytime
  obtain ⟨lookup,hLookup,hl⟩ := unaryTupleLookup_polytime
  obtain ⟨index,hIndex,hi⟩ := FiniteStateReadout.bounded_polytime 1 (fun w : Str => unary (w.getD 0 false).toNat)
  obtain ⟨width,hWidth,hw⟩ := mul (constant 3) (argument (0 : Fin 1))
  choose field hField hF using (fun j : Fin 4 => tupField_polytime j)
  let padWidth := width ∘ selfDelim ∘ field 0
  have hPadWidth : PolyTimeComputable padWidth := hWidth.comp (StringTransducers.selfDelim_polytime.comp (hField 0))
  let keyArgs (w : Str) := tup [padWidth w,field 2 w]
  have hKeyArgs : PolyTimeComputable keyArgs := hPadWidth.tup2 (hField 2)
  let accept := (fun w : Str => true :: w) ∘ data ∘ update ∘ keyArgs
  have hAccept : PolyTimeComputable accept := (StringTransducers.prepend_polytime [true]).comp
    (hData.comp (hUpdate.comp hKeyArgs))
  let reject := StringTransducers.rewriteBits [false] [] (fun _ => [])
  have hReject : PolyTimeComputable reject := StringTransducers.rewriteBits_polytime ..
  refine ⟨fun w => lookup (tup [index (check w),tup [reject w,accept w]]),
    hLookup.comp ((hIndex.comp hCheck).tup2 (hReject.tup2 hAccept)),?_⟩
  intro v π keys raw
  let a : Fin 4 → Str := ![unary (7^v),wireList (List.ofFn (flatTrapPermutation π)),nativePacketKeys keys,raw]
  let w := tup (List.ofFn a)
  let n := 36*(3*7^v)
  let good := zeroSyndromeAccepted v π (syndromeReportKeys (runSyndromeKeys keys))
    (syndromeRawPackets (fun i => raw.getD i.val false))
  have hA (j : Fin 4) : field j w = a j := hF j a
  have hCheck' : check w = if n ≤ raw.length then [decide good] else [false] := hc π keys raw
  have hReject' : reject w = [false] := by simp [reject,StringTransducers.rewriteBits]
  change lookup (tup [index (check w),tup [reject w,accept w]]) =
    if n ≤ raw.length ∧ good then encOpt (some (nativePacketKeys (syndromeDataKeys (runSyndromeKeys keys)))) else [false]
  rw [hCheck',hReject']
  by_cases h : n ≤ raw.length ∧ good
  · rw [if_pos h.1,if_pos h,decide_eq_true h.2,hi _ (by simp)]
    change lookup (tup [unary 1,tup [[false],accept w]]) = _
    rw [hl _ _ (by simp)]
    have hWidth' : padWidth w = unary (3*7^v) := by
      change width (selfDelim (field 0 w)) = _
      rw [hA]
      change width (selfDelim (unary (7^v))) = _
      have hInput : selfDelim (unary (7^v)) = input (![7^v] : Fin 1 → ℕ) := by simp [input,tup]
      rw [hInput,hw]
      rfl
    change true :: data (update (tup [padWidth w,field 2 w])) = _
    rw [hWidth',show field 2 w = nativePacketKeys keys from hA 2]
    rw [show update (tup [unary (3*7^v),nativePacketKeys keys]) = _ from hu keys,hd]
    rfl
  · rw [if_neg h]
    have hBit : (if n ≤ raw.length then [decide good] else [false]) = [false] := by
      by_cases hw : n ≤ raw.length
      · rw [if_pos hw,decide_eq_false (fun hg => h ⟨hw,hg⟩)]
      · rw [if_neg hw]
    rw [hBit,hi _ (by simp)]
    change lookup (tup [unary 0,tup [[false],accept w]]) = _
    rw [hl _ _ (by simp)]
    rfl

/-- The decoder's authenticated Hadamard commits only the key of the
surviving endpoint. Short replies reject before that update can be used. -/
theorem nativeCCZDecoderHadamardPatch_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {v : ℕ} (π : Equiv.Perm (Positions v)) (p h₀ h₁ : Pad (Positions v)) (raw : Str),
      f (tup [unary (7^v),wireList (List.ofFn (flatTrapPermutation π)),nativePacketKeys ![p,h₀],nativePacketKey h₁,raw]) =
        if 2*(3*7^v) ≤ raw.length then
          encOpt ((decodeBell v π p h₀ (nativeBellRawPair (pairs := 1) (fun j => raw.getD j.val false) 0)).map
            fun b => nativePacketKey (absorbLogicalFrame π h₁ b.1 b.2))
        else [false] := by
  obtain ⟨answer,hAnswer,ha⟩ := nativeHadamardReadReply_polytime
  obtain ⟨guard,hGuard,hg⟩ := nativeAuthenticatedReplyGuard_polytime 2
  choose field hField hF using (fun j : Fin 5 => tupField_polytime j)
  refine ⟨fun w => guard (tup [field 0 w,field 4 w,answer w]),hGuard.comp (tuple_polytime [field 0,field 4,answer] ?_),?_⟩
  · intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hField 0
    · exact hField 4
    · exact hAnswer
  intro v π p h₀ h₁ raw
  let a : Fin 5 → Str := ![unary (7^v),wireList (List.ofFn (flatTrapPermutation π)),nativePacketKeys ![p,h₀],nativePacketKey h₁,raw]
  let w := tup (List.ofFn a)
  change guard (tup [field 0 w,field 4 w,answer w]) = _
  rw [show field 0 w = unary (7^v) from hF 0 a,show field 4 w = raw from hF 4 a,hg]
  by_cases h : 2*(3*7^v) ≤ raw.length
  · rw [if_pos h,if_pos h]
    let packet (i : Fin (2*(3*7^v))) := raw.getD i.val false
    have hSplit : List.ofFn packet ++ raw.drop (2*(3*7^v)) = raw := nativeReply_take_ofFn _ _ h
    have hAnswer' := ha π p h₀ h₁ packet (raw.drop (2*(3*7^v)))
    rw [hSplit] at hAnswer'
    exact hAnswer'
  · rw [if_neg h,if_neg h]

end QSampVerif.TriorthogonalCCZ

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolCCZControlledPadPatch


set_option autoImplicit false
set_option maxHeartbeats 2100000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity TrapCode PauliBinary GardenHose TriorthogonalCCZ
  HonestSourceEval UnaryTupleArithmetic

/-- In the literal CCZ use the first decoded bit controls a Z correction;
the second and third decoded bits each control one X correction. -/
def nativeCCZPauliCorrection (g : Fin 3) (c : Bool) : Bool × Bool :=
  (c && decide (g ≠ 0),c && decide (g = 0))

private theorem cvqcPrivate10_appendAcceptedPacketKey_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (keys : Option Str) (key : Str),
      f (tup [encOpt keys,key]) = encOpt (keys.map fun data => data ++ selfDelim key) := by
  obtain ⟨lookup,hLookup,hl⟩ := unaryTupleLookup_polytime
  choose field hField hF using (fun j : Fin 2 => tupField_polytime j)
  let keep (state : Option Bool) (b : Bool) := state.or (some b)
  let index (w : Str) := unary ((w.foldl keep none).getD false).toNat
  have hIndex : PolyTimeComputable index := FiniteStateReadout.polytime keep (fun s => unary (s.getD false).toNat) none
  have hHead (w : Str) (s : Option Bool) : w.foldl keep s = s.or w.head? := by
    induction w generalizing s with
    | nil => cases s <;> rfl
    | cons b w ih => rw [List.foldl_cons,ih]; cases s <;> rfl
  let reject := StringTransducers.rewriteBits [false] [] (fun _ => [])
  have hReject : PolyTimeComputable reject := StringTransducers.rewriteBits_polytime ..
  let accept (w : Str) := field 0 w ++ selfDelim (field 1 w)
  have hAccept : PolyTimeComputable accept := (hField 0).append (StringTransducers.selfDelim_polytime.comp (hField 1))
  refine ⟨fun w => lookup (tup [index (field 0 w),tup [reject w,accept w]]),
    hLookup.comp ((hIndex.comp (hField 0)).tup2 (hReject.tup2 hAccept)),?_⟩
  intro keys key
  let w := tup [encOpt keys,key]
  have h0 : field 0 w = encOpt keys := hF 0 ![encOpt keys,key]
  have h1 : field 1 w = key := hF 1 ![encOpt keys,key]
  have hIndex' : index (field 0 w) = unary keys.isSome.toNat := by
    change unary (((field 0 w).foldl keep none).getD false).toNat = _
    rw [h0,hHead]
    cases keys <;> rfl
  have hReject' : reject w = [false] := by simp [reject,StringTransducers.rewriteBits]
  have hAccept' : accept w = encOpt keys ++ selfDelim key := by
    change field 0 w ++ selfDelim (field 1 w) = _
    rw [h0,h1]
  change lookup (tup [index (field 0 w),tup [reject w,accept w]]) = _
  rw [hIndex',hReject',hAccept']
  cases keys with
  | none =>
    change lookup (tup [unary 0,tup [[false],encOpt none ++ selfDelim key]]) = _
    rw [hl _ _ (by simp)]
    rfl
  | some data =>
    change lookup (tup [unary 1,tup [[false],encOpt (some data) ++ selfDelim key]]) = _
    rw [hl _ _ (by simp)]
    rfl

/-- One controlled use returns the four chosen member output keys in
track order followed by the key of the additional Pauli-corrected wire.
The clipped reply must contain all sixteen physical packet reads. -/
theorem nativeCCZControlledPadPatch_polytime (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (track : Fin 4 ≃ Bool × Fin 2) (g : Fin 3) : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {v : ℕ} (π : Equiv.Perm (Positions v)) (c : Bool) (keys : RegisterKeys v (8*2))
      (output : RegisterKeys v 4) (other : Pad (Positions v)) (raw : Str),
      f (tup [[c],unary (7^v),wireList (List.ofFn (flatTrapPermutation π)),nativePacketKeys keys,
        nativePacketKeys output,nativePacketKey other,raw]) =
        if (8*2)*(3*7^v) ≤ raw.length then
          let bits := nativeCCZPauliCorrection g c
          encOpt ((nativeControlledCNOTResult split track π c keys output (fun i => raw.getD i.val false)).map
            fun out => out ++ selfDelim (nativePacketKey (absorbLogicalFrame π other bits.1 bits.2)))
        else [false] := by
  obtain ⟨controlled,hControlled,hc⟩ := nativeControlledCNOTReply_polytime split track
  obtain ⟨applyFrame,hFrame,hf⟩ := nativeAbsorbLogicalFrame_polytime
  obtain ⟨append,hAppend,ha⟩ := cvqcPrivate10_appendAcceptedPacketKey_polytime
  obtain ⟨guard,hGuard,hg⟩ := nativeAuthenticatedReplyGuard_polytime (8*2)
  choose field hField hF using (fun j : Fin 7 => tupField_polytime j)
  let payload (w : Str) := tup [field 1 w,field 2 w,field 3 w,field 4 w,field 6 w]
  have hPayload : PolyTimeComputable payload := by
    apply tuple_polytime [field 1,field 2,field 3,field 4,field 6]
    intro f hf'
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf'
    rcases hf' with rfl | rfl | rfl | rfl | rfl <;> exact hField _
  let labelKeys (w : Str) := controlled (tup [field 0 w,payload w])
  have hLabelKeys : PolyTimeComputable labelKeys := hControlled.comp ((hField 0).tup2 hPayload)
  let readX (w : Str) := [(nativeCCZPauliCorrection g (w.getD 0 false)).1]
  let readZ (w : Str) := [(nativeCCZPauliCorrection g (w.getD 0 false)).2]
  obtain ⟨bitX,hBitX,hx⟩ := FiniteStateReadout.bounded_polytime 1 readX
  obtain ⟨bitZ,hBitZ,hz⟩ := FiniteStateReadout.bounded_polytime 1 readZ
  let xorArgs (w : Str) := tup [field 1 w,field 2 w,field 5 w,bitX (field 0 w),bitZ (field 0 w)]
  have hXorArgs : PolyTimeComputable xorArgs := by
    apply tuple_polytime [field 1,field 2,field 5,bitX ∘ field 0,bitZ ∘ field 0]
    intro f hf'
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf'
    rcases hf' with rfl | rfl | rfl | rfl | rfl
    · exact hField 1
    · exact hField 2
    · exact hField 5
    · exact hBitX.comp (hField 0)
    · exact hBitZ.comp (hField 0)
  let result (w : Str) := append (tup [labelKeys w,applyFrame (xorArgs w)])
  have hResult : PolyTimeComputable result := hAppend.comp (hLabelKeys.tup2 (hFrame.comp hXorArgs))
  refine ⟨fun w => guard (tup [field 1 w,field 6 w,result w]),hGuard.comp (tuple_polytime [field 1,field 6,result] ?_),?_⟩
  · intro f hf'
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf'
    rcases hf' with rfl | rfl | rfl
    · exact hField 1
    · exact hField 6
    · exact hResult
  intro v π c keys output other raw
  let perm := wireList (List.ofFn (flatTrapPermutation π))
  let a : Fin 7 → Str := ![[c],unary (7^v),perm,nativePacketKeys keys,nativePacketKeys output,nativePacketKey other,raw]
  let w := tup (List.ofFn a)
  let n := (8*2)*(3*7^v)
  have hA (j : Fin 7) : field j w = a j := hF j a
  have h0 : field 0 w = [c] := hA 0
  change guard (tup [field 1 w,field 6 w,result w]) = _
  rw [show field 1 w = unary (7^v) from hA 1,show field 6 w = raw from hA 6,hg]
  by_cases h : n ≤ raw.length
  · rw [if_pos h,if_pos h]
    let data (i : Fin n) := raw.getD i.val false
    have hRaw : List.ofFn data ++ raw.drop n = raw := nativeReply_take_ofFn _ _ h
    have hKeys : labelKeys w = encOpt (nativeControlledCNOTResult split track π c keys output data) := by
      change controlled (tup [field 0 w,tup [field 1 w,field 2 w,field 3 w,field 4 w,field 6 w]]) = _
      rw [h0,hA,hA,hA,hA,hA]
      have hl := hc π c keys output data (raw.drop n)
      rw [hRaw] at hl
      exact hl
    have hPauli : applyFrame (xorArgs w) = nativePacketKey (absorbLogicalFrame π other
        (nativeCCZPauliCorrection g c).1 (nativeCCZPauliCorrection g c).2) := by
      change applyFrame (tup [field 1 w,field 2 w,field 5 w,bitX (field 0 w),bitZ (field 0 w)]) = _
      rw [h0,hA,hA,hA,hx _ (by simp),hz _ (by simp)]
      exact hf π other _ _
    change append (tup [labelKeys w,applyFrame (xorArgs w)]) = _
    rw [hKeys,hPauli,ha]
  · rw [if_neg h,if_neg h]

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolCCZReplayCapacity


set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval TrapCode PauliBinary TriorthogonalCCZ UnaryTupleArithmetic

def NativeCCZVerifierState.Fits (wires nodes packetWidth : ℕ) (s : NativeCCZVerifierState) : Prop :=
  s.pads.length = wires ∧ s.controls.length = 42*nodes ∧
    (∀ k ∈ s.pads, k.length ≤ 4*packetWidth+2) ∧ (∀ c ∈ s.controls, c.length ≤ 2)

theorem nativePacketKey_length {v : ℕ} (k : Pad (Positions v)) :
    (nativePacketKey k).length = 4*(3*7^v)+2 := by
  unfold nativePacketKey wordStr tup
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,List.length_append,selfDelim_length,List.length_ofFn]
  omega

theorem NativeCCZVerifierState.initial_fits (wires nodes width : ℕ) :
    (initial wires nodes).Fits wires nodes width := by
  simp [Fits,initial]

private theorem cvqcPrivate11_nativePadStoreFold_rows {roles : ℕ} (rs : List (Fin roles)) (indices : Fin roles → ℕ)
    (keys : Fin roles → Str) (table : List Str) (width : ℕ)
    (hTable : ∀ k ∈ table, k.length ≤ width) (hKeys : ∀ r, (keys r).length ≤ width) :
    let next := rs.foldl (fun state r => state.set (indices r) (keys r)) table
    next.length = table.length ∧ ∀ k ∈ next, k.length ≤ width := by
  induction rs generalizing table with
  | nil => exact ⟨rfl,hTable⟩
  | cons r rs ih =>
    let next := table.set (indices r) (keys r)
    have hNext (k : Str) (hk : k ∈ next) : k.length ≤ width := by
      rcases List.mem_or_eq_of_mem_set hk with h | h
      · exact hTable k h
      · exact h ▸ hKeys r
    obtain ⟨hL,hW⟩ := ih next hNext
    exact ⟨hL.trans List.length_set,hW⟩

theorem NativeCCZVerifierState.writePads_fits {wires nodes width roles : ℕ} {s : NativeCCZVerifierState}
    (h : s.Fits wires nodes width) (indices : Fin roles → ℕ) (keys : Fin roles → Str)
    (hKeys : ∀ r, (keys r).length ≤ 4*width+2) :
    ({s with pads := nativePadStoreWrite indices keys s.pads}).Fits wires nodes width := by
  obtain ⟨hPad,hControl,hPadWidth,hControlWidth⟩ := h
  obtain ⟨hCount,hWidth⟩ := cvqcPrivate11_nativePadStoreFold_rows (List.finRange roles) indices keys s.pads _ hPadWidth hKeys
  exact ⟨hCount.trans hPad,hControl,hWidth,hControlWidth⟩

theorem NativeCCZVerifierState.writeControl_fits {wires nodes width : ℕ} {s : NativeCCZVerifierState}
    (h : s.Fits wires nodes width) (index : ℕ) (control : Str) (hControl : control.length ≤ 2) :
    ({s with controls := s.controls.set index control}).Fits wires nodes width := by
  obtain ⟨hPad,hCount,hPadWidth,hWidth⟩ := h
  refine ⟨hPad,List.length_set.trans hCount,hPadWidth,?_⟩
  intro c hc
  rcases List.mem_or_eq_of_mem_set hc with h | h
  · exact hWidth c h
  · exact h ▸ hControl

/-- Width for the serialized Option state throughout the CCZ suffix. It
accounts for the physical pad table, all control cells and the framing. -/
def nativeCCZReplayCapacity (wires nodes width : ℕ) : ℕ := 2*(wires*(8*width+5)+42*nodes*5)+3

private theorem cvqcPrivate11_framedList_length_le (records : List Str) (width : ℕ) (hWidth : ∀ r ∈ records, r.length ≤ width) :
    (tup records).length ≤ records.length*(2*width+1) := by
  induction records with
  | nil => simp [tup]
  | cons r rs ih =>
    change (selfDelim r ++ tup rs).length ≤ (rs.length+1)*(2*width+1)
    rw [List.length_append,selfDelim_length,Nat.add_mul,one_mul]
    have hr := hWidth r List.mem_cons_self
    have hs := ih (fun x hx => hWidth x (List.mem_cons_of_mem _ hx))
    omega

theorem NativeCCZVerifierState.code_fits {wires nodes width : ℕ} {s : NativeCCZVerifierState}
    (h : s.Fits wires nodes width) : (encOpt (some s.code)).length ≤ nativeCCZReplayCapacity wires nodes width := by
  obtain ⟨hPads,hControls,hPadWidth,hControlWidth⟩ := h
  have hP := cvqcPrivate11_framedList_length_le s.pads (4*width+2) hPadWidth
  have hC := cvqcPrivate11_framedList_length_le s.controls 2 hControlWidth
  rw [hPads,show 2*(4*width+2)+1 = 8*width+5 by omega] at hP
  rw [hControls] at hC
  simp only [tup] at hP hC
  simp only [encOpt,code,tup,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.length_cons,
    List.length_append,selfDelim_length] at ⊢
  unfold nativeCCZReplayCapacity
  omega

theorem nativeCCZReplayCapacity_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ wires nodes width : ℕ, f (tup [unary wires,unary nodes,unary width]) = unary (nativeCCZReplayCapacity wires nodes width) := by
  obtain ⟨f,hf,h⟩ := add (mul (constant 2)
    (add (mul (argument (0 : Fin 3)) (add (mul (constant 8) (argument 2)) (constant 5)))
      (mul (mul (constant 42) (argument 1)) (constant 5)))) (constant 3)
  refine ⟨f,hf,?_⟩
  intro wires nodes width
  have hAt := h ![wires,nodes,width]
  change f (tup [unary wires,unary nodes,unary width]) = unary (nativeCCZReplayCapacity wires nodes width) at hAt
  exact hAt

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolCCZStaticReplies


set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic TrapCode PauliBinary

/-- The static response checks use a common sizing and permutation context.
Gate-only rounds use the same field order and leave the reply unread. -/
def cczStaticReplyContext {v : ℕ} (π : Equiv.Perm (Positions v)) (raw : Str) : Str :=
  tup [unary (3*7^v),unary (7^v),wireList (List.ofFn (flatTrapPermutation π)),raw]

theorem nativeCCZStaticCliffordReply_polytime {update : ∀ v, RegisterKeys v 42 → RegisterKeys v 42}
    (hUpdate : ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ {v : ℕ} (keys : RegisterKeys v 42),
      f (tup [unary (3*7^v),nativePacketKeys keys]) = nativePacketKeys (update v keys)) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ {v : ℕ} (π : Equiv.Perm (Positions v)) (keys : RegisterKeys v 42) (raw : Str),
        f (tup [cczStaticReplyContext π raw,nativePacketKeys keys]) = encOpt (some (nativePacketKeys (update v keys))) := by
  obtain ⟨updateKeys,hKeys,hk⟩ := hUpdate
  obtain ⟨width,hWidth,hw⟩ := tupField_polytime (0 : Fin 4)
  choose pair hPair hp using (fun j : Fin 2 => tupField_polytime j)
  refine ⟨fun w => true :: updateKeys (tup [width (pair 0 w),pair 1 w]),
    (StringTransducers.prepend_polytime [true]).comp (hKeys.comp ((hWidth.comp (hPair 0)).tup2 (hPair 1))),?_⟩
  intro v π keys raw
  let context := cczStaticReplyContext π raw
  let w := tup [context,nativePacketKeys keys]
  have h0 : pair 0 w = context := hp 0 ![context,nativePacketKeys keys]
  have h1 : pair 1 w = nativePacketKeys keys := hp 1 ![context,nativePacketKeys keys]
  have hWidthAt : width context = unary (3*7^v) := hw ![unary (3*7^v),unary (7^v),
    wireList (List.ofFn (flatTrapPermutation π)),raw]
  change true :: updateKeys (tup [width (pair 0 w),pair 1 w]) = _
  rw [h0,h1,hWidthAt,hk]
  rfl

open Classical in
theorem nativeCCZStaticSyndromeReply_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {v : ℕ} (π : Equiv.Perm (Positions v)) (keys : RegisterKeys v 78) (raw : Str),
      f (tup [cczStaticReplyContext π raw,nativePacketKeys keys]) =
        if 36*(3*7^v) ≤ raw.length ∧ zeroSyndromeAccepted v π (syndromeReportKeys (runSyndromeKeys keys))
            (syndromeRawPackets (fun i => raw.getD i.val false)) then
          encOpt (some (nativePacketKeys (syndromeDataKeys (runSyndromeKeys keys)))) else [false] := by
  obtain ⟨check,hCheck,hc⟩ := nativeCCZSyndromePadPatch_polytime
  choose pair hPair hp using (fun j : Fin 2 => tupField_polytime j)
  choose field hField hF using (fun j : Fin 4 => tupField_polytime j)
  let context (j : Fin 4) := field j ∘ pair 0
  have hContext (j : Fin 4) : PolyTimeComputable (context j) := (hField j).comp (hPair 0)
  refine ⟨fun w => check (tup [context 1 w,context 2 w,pair 1 w,context 3 w]),
    hCheck.comp (tuple_polytime [context 1,context 2,pair 1,context 3] ?_),?_⟩
  · intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact hContext 1
    · exact hContext 2
    · exact hPair 1
    · exact hContext 3
  intro v π keys raw
  let a : Fin 4 → Str := ![unary (3*7^v),unary (7^v),wireList (List.ofFn (flatTrapPermutation π)),raw]
  let w := tup [tup (List.ofFn a),nativePacketKeys keys]
  have h0 : pair 0 w = tup (List.ofFn a) := hp 0 ![tup (List.ofFn a),nativePacketKeys keys]
  have h1 : pair 1 w = nativePacketKeys keys := hp 1 ![tup (List.ofFn a),nativePacketKeys keys]
  have hCtx (j : Fin 4) : context j w = a j := (congrArg (field j) h0).trans (hF j a)
  change check (tup [context 1 w,context 2 w,pair 1 w,context 3 w]) = _
  rw [hCtx,hCtx,h1,hCtx]
  exact hc π keys raw

/-- Encode a single successful authenticated H key as a one-row patch,
with the same acceptance flag as its literal Bell decoder. -/
theorem nativeOnePacketPatch_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ p : Option Str, f (encOpt p) = encOpt (p.map fun key => tup [key]) := by
  let pack (w : Str) := true :: selfDelim w
  have hPack : PolyTimeComputable pack := (StringTransducers.prepend_polytime [true]).comp StringTransducers.selfDelim_polytime
  obtain ⟨project,hProject,hp⟩ := tupField_polytime (1 : Fin 2)
  obtain ⟨bind,hBind,hb⟩ := nativeVerifierStateBind_polytime (hPack.comp hProject)
  let empty := StringTransducers.rewriteBits [] [] (fun _ => [])
  let identity := StringTransducers.rewriteBits [] [] (fun b => [b])
  have hEmpty : PolyTimeComputable empty := StringTransducers.rewriteBits_polytime ..
  have hIdentity : PolyTimeComputable identity := StringTransducers.rewriteBits_polytime ..
  refine ⟨fun w => bind (tup [empty w,identity w]),hBind.comp (hEmpty.tup2 hIdentity),?_⟩
  intro p
  have hE : empty (encOpt p) = [] := by simp [empty,StringTransducers.rewriteBits]
  have hI : identity (encOpt p) = encOpt p := by simp [identity,StringTransducers.rewriteBits]
  change bind (tup [empty (encOpt p),identity (encOpt p)]) = _
  rw [hE,hI,hb]
  cases p with
  | none => rfl
  | some key =>
    change true :: selfDelim (project (tup [[],key])) = _
    rw [show project (tup [[],key]) = key from hp ![[],key]]
    simp [encOpt,tup]

/-- The compiler accepts the actual two Bell-read keys followed by the
key of the retained second resource endpoint. -/
theorem nativeCCZStaticHadamardReply_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {v : ℕ} (π : Equiv.Perm (Positions v)) (keys : RegisterKeys v 3) (raw : Str),
      f (tup [cczStaticReplyContext π raw,nativePacketKeys keys]) =
        if 2*(3*7^v) ≤ raw.length then
          encOpt ((decodeBell v π (keys 0) (keys 1) (nativeBellRawPair (pairs := 1)
            (fun j => raw.getD j.val false) 0)).map fun b =>
              tup [nativePacketKey (absorbLogicalFrame π (keys 2) b.1 b.2)]) else [false] := by
  obtain ⟨check,hCheck,hc⟩ := nativeCCZDecoderHadamardPatch_polytime
  obtain ⟨pack,hPack,hp⟩ := nativeOnePacketPatch_polytime
  choose pair hPair hP using (fun j : Fin 2 => tupField_polytime j)
  choose field hField hF using (fun j : Fin 4 => tupField_polytime j)
  choose row hRow hR using (fun j : Fin 3 => tupField_polytime j)
  let context (j : Fin 4) := field j ∘ pair 0
  let key (j : Fin 3) := row j ∘ pair 1
  have hContext (j : Fin 4) : PolyTimeComputable (context j) := (hField j).comp (hPair 0)
  have hKey (j : Fin 3) : PolyTimeComputable (key j) := (hRow j).comp (hPair 1)
  let measured (w : Str) := tup [key 0 w,key 1 w]
  have hMeasured : PolyTimeComputable measured := (hKey 0).tup2 (hKey 1)
  refine ⟨fun w => pack (check (tup [context 1 w,context 2 w,measured w,key 2 w,context 3 w])),
    hPack.comp (hCheck.comp (tuple_polytime [context 1,context 2,measured,key 2,context 3] ?_)),?_⟩
  · intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact hContext 1
    · exact hContext 2
    · exact hMeasured
    · exact hKey 2
    · exact hContext 3
  intro v π keys raw
  let a : Fin 4 → Str := ![unary (3*7^v),unary (7^v),wireList (List.ofFn (flatTrapPermutation π)),raw]
  let w := tup [tup (List.ofFn a),nativePacketKeys keys]
  have h0 : pair 0 w = tup (List.ofFn a) := hP 0 ![tup (List.ofFn a),nativePacketKeys keys]
  have h1 : pair 1 w = nativePacketKeys keys := hP 1 ![tup (List.ofFn a),nativePacketKeys keys]
  have hCtx (j : Fin 4) : context j w = a j := (congrArg (field j) h0).trans (hF j a)
  have hk (j : Fin 3) : key j w = nativePacketKey (keys j) :=
    (congrArg (row j) h1).trans (hR j (fun r => nativePacketKey (keys r)))
  change pack (check (tup [context 1 w,context 2 w,tup [key 0 w,key 1 w],key 2 w,context 3 w])) = _
  rw [hCtx,hCtx,hk,hk,hk,hCtx]
  change pack (check (tup [unary (7^v),wireList (List.ofFn (flatTrapPermutation π)),
    nativePacketKeys ![keys 0,keys 1],nativePacketKey (keys 2),raw])) = _
  rw [hc]
  split
  · rw [hp,Option.map_map]
    rfl
  · exact hp none

end QSampVerif.TriorthogonalCCZ

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolCCZUseReplies


set_option autoImplicit false
set_option maxHeartbeats 1450000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic TrapCode PauliBinary GardenHose

/-- The original direct result and the original private roster order are
separate from the permutation and the literal clipped reply. -/
def cczUseReplyContext {v : ℕ} (π : Equiv.Perm (Positions v)) (raw : Str) (decoded order : Bool) : Str :=
  tup [cczStaticReplyContext π raw,[decoded],[order]]

/-- Recover a single authenticated H output from the actual Bell operands
and its own live recipient key. The two other read prefixes have already
propagated the CNOT masks before invoking this compiler. -/
theorem nativeCCZUseHadamardReply_polytime (n : ℕ) (a b : Fin n) : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {v : ℕ} (π : Equiv.Perm (Positions v)) (keys : RegisterKeys v n) (output : Pad (Positions v))
      (raw : Str) (decoded order : Bool),
      f (tup [cczUseReplyContext π raw decoded order,nativePacketKeys keys,nativePacketKeys ![output]]) =
        if 2*(3*7^v) ≤ raw.length then
          encOpt ((decodeBell v π (keys a) (keys b) (nativeBellRawPair (pairs := 1)
            (fun j => raw.getD j.val false) 0)).map fun k =>
              tup [nativePacketKey (absorbLogicalFrame π output k.1 k.2)]) else [false] := by
  obtain ⟨check,hCheck,hc⟩ := nativeCCZStaticHadamardReply_polytime
  choose field hField hF using (fun j : Fin 3 => tupField_polytime j)
  obtain ⟨p,hP,hp⟩ := tupField_polytime (0 : Fin 3)
  choose inputRow hInputRow hR using (fun j : Fin n => tupField_polytime j)
  obtain ⟨outputRow,hOutputRow,ho⟩ := tupField_polytime (0 : Fin 1)
  let context := p ∘ field 0
  let left := inputRow a ∘ field 1
  let right := inputRow b ∘ field 1
  let target := outputRow ∘ field 2
  have hContext : PolyTimeComputable context := hP.comp (hField 0)
  have hLeft : PolyTimeComputable left := (hInputRow a).comp (hField 1)
  have hRight : PolyTimeComputable right := (hInputRow b).comp (hField 1)
  have hTarget : PolyTimeComputable target := hOutputRow.comp (hField 2)
  let keys (w : Str) := tup [left w,right w,target w]
  have hKeys : PolyTimeComputable keys := by
    apply tuple_polytime [left,right,target]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hLeft
    · exact hRight
    · exact hTarget
  refine ⟨fun w => check (tup [context w,keys w]),hCheck.comp (hContext.tup2 hKeys),?_⟩
  intro v π input output raw decoded order
  let ctx := cczUseReplyContext π raw decoded order
  let w := tup [ctx,nativePacketKeys input,nativePacketKeys ![output]]
  let fields : Fin 3 → Str := ![ctx,nativePacketKeys input,nativePacketKeys ![output]]
  have hContext' : context w = cczStaticReplyContext π raw :=
    (congrArg p (hF 0 fields)).trans (hp ![cczStaticReplyContext π raw,[decoded],[order]])
  have hA : left w = nativePacketKey (input a) := (congrArg (inputRow a) (hF 1 fields)).trans
    (hR a (fun j => nativePacketKey (input j)))
  have hB : right w = nativePacketKey (input b) := (congrArg (inputRow b) (hF 1 fields)).trans
    (hR b (fun j => nativePacketKey (input j)))
  have hO : target w = nativePacketKey output := (congrArg outputRow (hF 2 fields)).trans
    (ho (fun j => nativePacketKey ((![output] : Fin 1 → Pad (Positions v)) j)))
  change check (tup [context w,tup [left w,right w,target w]]) = _
  rw [hContext',hA,hB,hO]
  exact hc π ![input a,input b,output] raw

/-- The controlled CNOT and its later Pauli correction form one pad patch
on the exact four gadget endpoints and the separate third live packet. -/
theorem nativeCCZUseControlledReply_polytime (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tracks : Fin 4 ≃ Bool × Fin 2) (g : Fin 3) : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {v : ℕ} (π : Equiv.Perm (Positions v)) (keys : RegisterKeys v 16) (outputs : RegisterKeys v 5)
      (raw : Str) (decoded order : Bool),
      f (tup [cczUseReplyContext π raw decoded order,nativePacketKeys keys,nativePacketKeys outputs]) =
        if 16*(3*7^v) ≤ raw.length then
          let bits := nativeCCZPauliCorrection g decoded
          encOpt ((nativeControlledCNOTResult split tracks π decoded keys (fun j : Fin 4 => outputs (Fin.castLE (by decide) j))
            (fun i => raw.getD i.val false)).map fun ready =>
              ready ++ selfDelim (nativePacketKey (absorbLogicalFrame π (outputs 4) bits.1 bits.2)))
        else [false] := by
  obtain ⟨check,hCheck,hc⟩ := nativeCCZControlledPadPatch_polytime split tracks g
  choose field hField hF using (fun j : Fin 3 => tupField_polytime j)
  choose ctx hCtx hC using (fun j : Fin 3 => tupField_polytime j)
  choose static hStatic hS using (fun j : Fin 4 => tupField_polytime j)
  choose outputRow hOutputRow hR using (fun j : Fin 5 => tupField_polytime j)
  let getCtx (j : Fin 3) := ctx j ∘ field 0
  have hGet (j : Fin 3) : PolyTimeComputable (getCtx j) := (hCtx j).comp (hField 0)
  let prep (j : Fin 4) := static j ∘ getCtx 0
  have hPrep (j : Fin 4) : PolyTimeComputable (prep j) := (hStatic j).comp (hGet 0)
  let key (j : Fin 5) := outputRow j ∘ field 2
  have hKey (j : Fin 5) : PolyTimeComputable (key j) := (hOutputRow j).comp (hField 2)
  let endpoints (w : Str) := tup [key 0 w,key 1 w,key 2 w,key 3 w]
  have hEndpoints : PolyTimeComputable endpoints := by
    apply tuple_polytime [key 0,key 1,key 2,key 3]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> exact hKey _
  refine ⟨fun w => check (tup [getCtx 1 w,prep 1 w,prep 2 w,field 1 w,endpoints w,key 4 w,prep 3 w]),
    hCheck.comp (tuple_polytime [getCtx 1,prep 1,prep 2,field 1,endpoints,key 4,prep 3] ?_),?_⟩
  · intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hGet 1
    · exact hPrep 1
    · exact hPrep 2
    · exact hField 1
    · exact hEndpoints
    · exact hKey 4
    · exact hPrep 3
  intro v π keys outputs raw decoded order
  let st := cczStaticReplyContext π raw
  let con := cczUseReplyContext π raw decoded order
  let a : Fin 3 → Str := ![con,nativePacketKeys keys,nativePacketKeys outputs]
  let w := tup (List.ofFn a)
  let s : Fin 4 → Str := ![unary (3*7^v),unary (7^v),wireList (List.ofFn (flatTrapPermutation π)),raw]
  have hCon (j : Fin 3) : getCtx j w = (![st,[decoded],[order]] : Fin 3 → Str) j :=
    (congrArg (ctx j) (hF 0 a)).trans (hC j ![st,[decoded],[order]])
  have hS' (j : Fin 4) : prep j w = s j := (congrArg (static j) (hCon 0)).trans (hS j s)
  have hK (j : Fin 5) : key j w = nativePacketKey (outputs j) :=
    (congrArg (outputRow j) (hF 2 a)).trans (hR j (fun j => nativePacketKey (outputs j)))
  let out (j : Fin 4) := outputs (Fin.castLE (by decide) j)
  have hOut : endpoints w = nativePacketKeys out := by
    change tup [key 0 w,key 1 w,key 2 w,key 3 w] = _
    rw [hK,hK,hK,hK]
    rfl
  change check (tup [getCtx 1 w,prep 1 w,prep 2 w,field 1 w,endpoints w,key 4 w,prep 3 w]) = _
  rw [hCon,hS',hS',show field 1 w = nativePacketKeys keys from hF 1 a,hOut,hK,hS']
  exact hc π decoded keys out (outputs 4) raw

/-- The direct report uses the current key of its measured row and the
original secret order of the gadget loaded immediately after that report. -/
theorem nativeCCZUseControlReply_polytime (B : MeasurementBasis) (n : ℕ) (measured : Fin n) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {v : ℕ} (π : Equiv.Perm (Positions v)) (keys : RegisterKeys v n) (raw : Str) (decoded order : Bool),
      f (tup [cczUseReplyContext π raw decoded order,nativePacketKeys keys]) =
        if 3*7^v ≤ raw.length then
          nativeCCZControlCode order (B.decode v π (keys measured)
            (nativeRawPacket (reports := 1) (fun i => raw.getD i.val false) 0))
        else [false] := by
  obtain ⟨check,hCheck,hc⟩ := nativeCCZControlReadPatch_polytime B
  choose pair hPair hP using (fun j : Fin 2 => tupField_polytime j)
  choose ctx hCtx hC using (fun j : Fin 3 => tupField_polytime j)
  choose static hStatic hS using (fun j : Fin 4 => tupField_polytime j)
  obtain ⟨row,hRow,hr⟩ := tupField_polytime measured
  let getCtx (j : Fin 3) := ctx j ∘ pair 0
  have hGet (j : Fin 3) : PolyTimeComputable (getCtx j) := (hCtx j).comp (hPair 0)
  let prep (j : Fin 4) := static j ∘ getCtx 0
  have hPrep (j : Fin 4) : PolyTimeComputable (prep j) := (hStatic j).comp (hGet 0)
  let key := row ∘ pair 1
  have hKey : PolyTimeComputable key := hRow.comp (hPair 1)
  let args (w : Str) := tup [prep 1 w,prep 2 w,key w,prep 3 w]
  have hArgs : PolyTimeComputable args := by
    apply tuple_polytime [prep 1,prep 2,key,prep 3]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact hPrep 1
    · exact hPrep 2
    · exact hKey
    · exact hPrep 3
  refine ⟨fun w => check (tup [getCtx 2 w,args w]),hCheck.comp ((hGet 2).tup2 hArgs),?_⟩
  intro v π keys raw decoded order
  let st := cczStaticReplyContext π raw
  let con := cczUseReplyContext π raw decoded order
  let w := tup [con,nativePacketKeys keys]
  let s : Fin 4 → Str := ![unary (3*7^v),unary (7^v),wireList (List.ofFn (flatTrapPermutation π)),raw]
  have hCon (j : Fin 3) : getCtx j w = (![st,[decoded],[order]] : Fin 3 → Str) j :=
    (congrArg (ctx j) (hP 0 ![con,nativePacketKeys keys])).trans (hC j ![st,[decoded],[order]])
  have hS' (j : Fin 4) : prep j w = s j := (congrArg (static j) (hCon 0)).trans (hS j s)
  have hK : key w = nativePacketKey (keys measured) :=
    (congrArg row (hP 1 ![con,nativePacketKeys keys])).trans (hr (fun j => nativePacketKey (keys j)))
  change check (tup [getCtx 2 w,tup [prep 1 w,prep 2 w,key w,prep 3 w]]) = _
  rw [hCon,hS',hS',hK,hS']
  exact hc π order (keys measured) raw

end QSampVerif.TriorthogonalCCZ

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolCCZControlLookup


set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic

/-- Absolute original ordered-gadget job for one of a child's controls.
Both members are endpoints of this same job and have the same hidden order. -/
def cczUseControlJob (base : ℕ) (i : Fin 14) (g : Fin 3) : ℕ :=
  base+229+(finProdFinEquiv : Fin 14 × Fin 3 ≃ Fin 42) (i,g)

theorem cczUseControlJob_eq (base height : ℕ) (i : Fin 14) (g : Fin 3)
    (endpoint : Distillation.GadgetEndpoint 2) :
    (cczUseAuxKeyId base height (CCZNodeAuxPacket.gadget i g endpoint)).job = cczUseControlJob base i g := by
  unfold cczUseAuxKeyId cczUseControlJob
  change base+(229+((finProdFinEquiv : Fin 14 × Fin 3 ≃ Fin 42) (i,g)).val) = _
  omega

theorem nativeCCZControlLocations_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (node base : ℕ) (i : Fin 14) (g : Fin 3),
      f (tup [unary node,unary base,unary i.val,unary g.val]) =
        tup [unary (NativeCCZVerifierState.controlIndex node i g),unary (cczUseControlJob base i g)] := by
  let offset := add (mul (constant 3) (argument (2 : Fin 4))) (argument 3)
  let cell := add (mul (constant 42) (argument (0 : Fin 4))) offset
  let job := add (add (argument (1 : Fin 4)) (constant 229)) offset
  obtain ⟨f,hf,h⟩ := repack_polytime
    (![fun a : Fin 4 → ℕ => 42*a 0+(3*a 2+a 3),fun a => a 1+229+(3*a 2+a 3)] : Fin 2 → (Fin 4 → ℕ) → ℕ)
    (by intro j; fin_cases j; exact cell; exact job)
  refine ⟨f,hf,?_⟩
  intro node base i g
  change f (input (![node,base,i.val,g.val] : Fin 4 → ℕ)) = _
  rw [h]
  change tup [unary (42*node+(3*i.val+g.val)),unary (base+229+(3*i.val+g.val))] = _
  have hIndex : ((finProdFinEquiv : Fin 14 × Fin 3 ≃ Fin 42) (i,g)).val = 3*i.val+g.val := by
    change g.val+3*i.val = _
    omega
  simp only [NativeCCZVerifierState.controlIndex,cczUseControlJob,hIndex]

/-- Read the private decoded control and the hidden member order without
revealing either. The order comes from the original run tape at that job. -/
theorem nativeCCZControlInputs_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (node base : ℕ) (i : Fin 14) (g : Fin 3) (state : NativeCCZVerifierState) (orders : List Bool),
      NativeCCZVerifierState.controlIndex node i g < state.controls.length →
      cczUseControlJob base i g < orders.length →
      (∀ k ∈ state.controls,k.length ≤ 2) →
      f (tup [tup [unary node,unary base,unary i.val,unary g.val],state.code,tup (orders.map fun b => [b])]) =
        tup [unary (NativeCCZVerifierState.controlIndex node i g),[state.privateControl node i g],
          [orders.getD (cczUseControlJob base i g) false]] := by
  obtain ⟨places,hPlaces,hp⟩ := nativeCCZControlLocations_polytime
  obtain ⟨lookup,hLookup,hl⟩ := unaryTupleLookup_polytime
  obtain ⟨bit,hBit,hb⟩ := FiniteStateReadout.bounded_polytime 2 (fun w => [w.getD 0 false])
  choose field hField hF using (fun j : Fin 3 => tupField_polytime j)
  choose pair hPair hP using (fun j : Fin 2 => tupField_polytime j)
  let whereAt (j : Fin 2) := pair j ∘ places ∘ field 0
  have hWhere (j : Fin 2) : PolyTimeComputable (whereAt j) := (hPair j).comp (hPlaces.comp (hField 0))
  let controls := pair 1 ∘ field 1
  have hControls : PolyTimeComputable controls := (hPair 1).comp (hField 1)
  let decoded (w : Str) := bit (lookup (tup [whereAt 0 w,controls w]))
  have hDecoded : PolyTimeComputable decoded := hBit.comp (hLookup.comp ((hWhere 0).tup2 hControls))
  let order (w : Str) := lookup (tup [whereAt 1 w,field 2 w])
  have hOrder : PolyTimeComputable order := hLookup.comp ((hWhere 1).tup2 (hField 2))
  refine ⟨fun w => tup [whereAt 0 w,decoded w,order w],tuple_polytime [whereAt 0,decoded,order] ?_,?_⟩
  · intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hWhere 0
    · exact hDecoded
    · exact hOrder
  intro node base i g state orders hIndex hOrder hWidth
  let cell := NativeCCZVerifierState.controlIndex node i g
  let job := cczUseControlJob base i g
  let addr := tup [unary node,unary base,unary i.val,unary g.val]
  let entries := orders.map fun b => [b]
  let args : Fin 3 → Str := ![addr,state.code,tup entries]
  let w := tup (List.ofFn args)
  have hA (j : Fin 3) : field j w = args j := hF j args
  have he : places (field 0 w) = tup [unary cell,unary job] := by
    rw [show field 0 w = addr from hA 0]
    exact hp node base i g
  have hB (j : Fin 2) : whereAt j w = (![unary cell,unary job] : Fin 2 → Str) j :=
    (congrArg (pair j) he).trans (hP j ![unary cell,unary job])
  have hTable : controls w = tup state.controls := (congrArg (pair 1) (hA 1)).trans (hP 1 ![tup state.pads,tup state.controls])
  have hDecoded' : decoded w = [state.privateControl node i g] := by
    change bit (lookup (tup [whereAt 0 w,controls w])) = _
    rw [show whereAt 0 w = unary cell from hB 0,hTable,hl _ _ hIndex,hb _ (hWidth _ (List.getElem_mem hIndex))]
    simp only [NativeCCZVerifierState.privateControl,List.getElem?_eq_getElem hIndex,Option.getD_some]
  have hOrder' : order w = [orders.getD job false] := by
    change lookup (tup [whereAt 1 w,field 2 w]) = _
    rw [show whereAt 1 w = unary job from hB 1,show field 2 w = tup entries from hA 2,hl _ _ (by
      simpa only [entries,List.length_map] using hOrder),List.getElem_map,List.getD_eq_getElem _ _ hOrder]
  change tup [whereAt 0 w,decoded w,order w] = _
  rw [show whereAt 0 w = unary cell from hB 0,hDecoded',hOrder']

end QSampVerif.TriorthogonalCCZ

end


