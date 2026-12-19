-- Prove2me | Definitions.hex_f6.hex_43.Def_CVQC_FourState_2b70cda43e
-- name    : CVQC_FourState_2b70cda43e
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T20:53:22.946623+00:00
-- url     : https://prove2.me/theorems/f643f9c2-fd5d-57cc-8300-eaee56ff5aa0
-- title:
--   Four Original Roster Replay Keys
-- statement:
--   - **Four Original Roster Replay Keys.** The original verifier reads just the measured prefix of the clipped reply. Every physical reply bit remains in the prover transcript.
--   - **Four Original Roster Leaf Input.** The original strict check and its honest column share one normalized CSS description at every selected mixed-width Four job.
--   - **Four Original Roster Read Path.** The complete literal path and the actual clipped projection for the original Four window of an arbitrary prover, including missing rounds.
--   - **Four Original Roster Public Path.** An already recorded Four verdict depends only on that raw reply and the original private book at every later transcript prefix.
--
--   The corresponding formal source files are [Lem_QSampVerif_ProtocolFourOriginalRosterReplayKeys](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolFourOriginalRosterReplayKeys.lean), [Lem_QSampVerif_ProtocolFourOriginalRosterLeafInput](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolFourOriginalRosterLeafInput.lean), [Lem_QSampVerif_ProtocolFourOriginalRosterReadPath](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolFourOriginalRosterReadPath.lean), [Lem_QSampVerif_ProtocolFourOriginalRosterPublicPath](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolFourOriginalRosterPublicPath.lean), [Lem_QSampVerif_ProtocolFourOriginalRosterRejection](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolFourOriginalRosterRejection.lean), [Lem_QSampVerif_ProtocolFourOriginalGraphColumns](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolFourOriginalGraphColumns.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolFourOriginalRosterReplayKeys.lean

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

import Definitions.hex_31.hex_95.Def_CVQC_Cryptography_9ae98a2153
import Definitions.hex_bc.hex_26.Def_CVQC_FourState_ab156ad244
import Definitions.hex_59.hex_6a.Def_CVQC_QuantumCircuits_3b7f762f12
import Definitions.hex_8a.hex_15.Def_CVQC_QuantumCircuits_0cae396bcb
import Definitions.hex_f5.hex_cf.Def_CVQC_QuantumCircuits_0911e200bc
import Definitions.hex_00.hex_a7.Def_CVQC_QuantumCircuits_614c81a42b


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolFourOriginalRosterReplayKeys


set_option autoImplicit false
set_option maxRecDepth 9900
set_option maxHeartbeats 2800000
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement.FourRosterReplay

open QAlgorithms QAlgorithms.Complexity HonestSourceEval Distillation TrapCode PauliBinary NativeFixedTranscript
open FourOriginalClearFrontier
open scoped Classical

private abbrev cvqcPrivate1_Word (n : ℕ) := Fin n → ZMod 2
private abbrev cvqcPrivate1_Key (n : ℕ) := cvqcPrivate1_Word n × cvqcPrivate1_Word n
private abbrev cvqcPrivate1_FourJobs (jobs : List PreparationTreeKind) := Fin (fourPreparationJobIndices jobs).length

variable {v d bits base ambient sourceRounds gates reports : ℕ}
    {π : Equiv.Perm (Fin (3*7^v))} {jobs : List PreparationTreeKind} {tapes keys : List Str}
    (R : FourRosterReplay v d bits base ambient sourceRounds gates reports π jobs tapes keys)

private abbrev cvqcPrivate1_pattern (j : cvqcPrivate1_FourJobs jobs) := jobs[originalRosterJobIndex jobs j].distillationOrientation v
private abbrev cvqcPrivate1_N := (fourPreparationJobIndices jobs).length*(fourTreeNodeOrder d).length

/-- The original verifier reads just the measured prefix of the clipped
reply. Every physical reply bit remains in the prover transcript. -/
def originalRosterReplyWord (n : ℕ) (reply : Str) : cvqcPrivate1_Word (3*n) :=
  (bitsEquiv (3*n)).symm (fun i => reply.getD i.val false)

private theorem cvqcPrivate1_replyWord_cast {m n : ℕ} (e : m = n) (reply : Str) :
    cast (congrArg (fun u => cvqcPrivate1_Word (3*u)) e) (originalRosterReplyWord m reply) =
      originalRosterReplyWord n reply := by
  subst n
  rfl

private theorem cvqcPrivate1_rosterWord_cast_add {a b : ℕ} (e : a = b) (x y : cvqcPrivate1_Word (3*a)) :
    cast (congrArg (fun u => cvqcPrivate1_Word (3*u)) e) (x+y) =
      cast (congrArg (fun u => cvqcPrivate1_Word (3*u)) e) x + cast (congrArg (fun u => cvqcPrivate1_Word (3*u)) e) y := by
  subst b
  rfl

private theorem cvqcPrivate1_rosterKey_cast_fst {a b : ℕ} (e : a = b) (p : cvqcPrivate1_Key (3*a)) :
    (cast (congrArg (fun u => cvqcPrivate1_Key (3*u)) e) p).1 = cast (congrArg (fun u => cvqcPrivate1_Word (3*u)) e) p.1 := by
  subst b
  rfl

/-- The measured key removed from the independent Four tape is exactly
the original verifier's key for this job, node and physical width. -/
theorem originalRosterMeasuredRow_eq (r : Fin (rounds jobs d)) (hr : r.val < cvqcPrivate1_N (jobs := jobs) (d := d)) :
    cast (congrArg (fun u => cvqcPrivate1_Key (3*u)) (originalRosterWidth_eq v r hr))
      (fourOriginalRosterMeasuredRow (originalRosterWidth jobs v) R.originalRosterKeyTape.2 r.val) =
      (distillationMixedKeySplit (jobs[job r].distillationOrientation v) (R.replayKeys r)).2 := by
  let j := fourOriginalRosterJob hr
  let i : Fin (fourTreeNodeOrder d).length := ⟨r.val%(fourTreeNodeOrder d).length,fourOriginalRosterNodeRange hr⟩
  have hJob : originalRosterJobIndex jobs j = job r := originalRosterJob_eq r hr
  have hNode : i = nodeIndex r := Fin.ext (originalRosterNodeIndex_eq r).symm
  have hNative (a b : Fin jobs.length) (e : a = b) (s t : Fin (fourTreeNodeOrder d).length) (h : s = t) :
      cast (congrArg (fun j : Fin jobs.length => cvqcPrivate1_Key (3*jobs[j].resourceRows v)) e)
        (distillationMixedKeySplit (jobs[a].distillationOrientation v)
          ((fourTreeNodeOrder d)[s].replayedKeys (jobs[a].distillationOrientation v) (R.originalLeafPads a))).2 =
        (distillationMixedKeySplit (jobs[b].distillationOrientation v)
          ((fourTreeNodeOrder d)[t].replayedKeys (jobs[b].distillationOrientation v) (R.originalLeafPads b))).2 := by
    subst b
    subst t
    rfl
  have hExact := hNative _ _ hJob _ _ hNode
  have hWidth : fourOriginalRosterWidth d (originalRosterWidth jobs v) r.val = originalRosterWidth jobs v j :=
    dif_pos hr
  rw [fourOriginalRosterMeasuredRow,dif_pos hr]
  change cast (congrArg (fun u => cvqcPrivate1_Key (3*u)) (originalRosterWidth_eq v r hr))
    (cast (congrArg (fun u => cvqcPrivate1_Key (3*u)) hWidth.symm) (R.originalRosterKeyTape.2 j i)) = _
  rw [cast_cast, R.originalRosterKeyTape_consumed j i]
  exact hExact

/-- Pulling back the complete original tape with its kept root keys
gives the actual pad on every selected original source leaf. -/
theorem originalRosterKeySuffix_eq :
    let N := cvqcPrivate1_N (jobs := jobs) (d := d)
    let W := originalRosterWidth jobs v
    let p := cvqcPrivate1_pattern (jobs := jobs) (v := v)
    fourOriginalRosterKeySuffix p (fun _ j _ => R.originalRosterKeyTape.1 j) 0 N
      (fourOriginalRosterMeasuredEquiv W R.originalRosterKeyTape.2) =
      fun j i => R.originalRosterLeafPads j i.val := by
  intro N W p
  rw [fourOriginalRosterMeasuredEquiv_apply]
  exact (fourOriginalRosterKeySuffix_replay W p R.originalRosterLeafPads 0 N (Nat.zero_add N)).trans
    (fourOriginalRosterReplayKeys_zero W p R.originalRosterLeafPads)

/-- A clipped reply passes the actual private Four verifier exactly
when its measured ciphertext word shifts into the analytic CSS fiber. -/
theorem originalRosterReply_iff
    (V : ∀ j : cvqcPrivate1_FourJobs jobs, AddSubgroup (cvqcPrivate1_Word (originalRosterWidth jobs v j)))
    (hCSS : ∀ (j : cvqcPrivate1_FourJobs jobs) (y : Fin 3 → cvqcPrivate1_Word (originalRosterWidth jobs v j)),
      let a := originalRosterJobIndex jobs j
      preparationDistillationDecodedChecks jobs[a] (R.originalJobSecret a) (PreparationTreeKind.reportPerm v π) y ↔
        supportedCSSReport (V j) y)
    (r : Fin (rounds jobs d)) (hr : r.val < cvqcPrivate1_N (jobs := jobs) (d := d)) (reply : Str) :
    let W := originalRosterWidth jobs v
    let m := fourOriginalRosterWidth d W r.val
    let n := jobs[job r].resourceRows v
    let pad := fourOriginalRosterMeasuredRow W R.originalRosterKeyTape.2 r.val
    let ready : ℕ → Bool := fun _ => decide (3*m ≤ reply.length)
    (3*n ≤ reply.length ∧ R.ValidReport r ((distillationRawEquiv n).symm (fun i => reply.getD i.val false))) ↔
      originalRosterReplyWord m reply + pad.1 ∈ fourOriginalRosterAccept V ready r.val := by
  intro W m n pad ready
  let j := fourOriginalRosterJob hr
  have hJob : originalRosterJobIndex jobs j = job r := originalRosterJob_eq r hr
  have hWidth : m = W j := dif_pos hr
  have hWidthActual : m = n := originalRosterWidth_eq v r hr
  have hSize : (3*n ≤ reply.length) ↔ (3*m ≤ reply.length) := by rw [hWidthActual]
  have hCheck {a b : Fin jobs.length} (e : a = b) (y : cvqcPrivate1_Word (3*jobs[a].resourceRows v)) :
      preparationDistillationDecodedChecks jobs[b] (R.originalJobSecret b) (PreparationTreeKind.reportPerm v π)
        (trapBlock (cast (congrArg (fun j : Fin jobs.length => cvqcPrivate1_Word (3*jobs[j].resourceRows v)) e) y)) ↔
        preparationDistillationDecodedChecks jobs[a] (R.originalJobSecret a) (PreparationTreeKind.reportPerm v π)
          (trapBlock y) := by
    subst b
    rfl
  let shifted := originalRosterReplyWord m reply + pad.1
  have hDecoded : R.ValidReport r ((distillationRawEquiv n).symm (fun i => reply.getD i.val false)) ↔
      supportedCSSReport (V j) (trapBlock (cast (congrArg (fun u => cvqcPrivate1_Word (3*u)) hWidth) shifted)) := by
    unfold ValidReport decodedCheck
    rw [distillationRaw_decodeWord]
    have hSecret : secret R.rows r = R.originalJobSecret (job r) := rfl
    rw [hSecret]
    have hShift : cast (congrArg (fun a : Fin jobs.length => cvqcPrivate1_Word (3*jobs[a].resourceRows v)) hJob)
        (cast (congrArg (fun u => cvqcPrivate1_Word (3*u)) hWidth) shifted) =
        originalRosterReplyWord n reply +
          (distillationMixedKeySplit (jobs[job r].distillationOrientation v) (R.replayKeys r)).2.1 := by
      rw [cast_cast]
      change cast (congrArg (fun u => cvqcPrivate1_Word (3*u)) hWidthActual) (originalRosterReplyWord m reply + pad.1) = _
      refine (cvqcPrivate1_rosterWord_cast_add hWidthActual _ _).trans (congrArg₂ (· + ·) (cvqcPrivate1_replyWord_cast hWidthActual reply) ?_)
      exact (cvqcPrivate1_rosterKey_cast_fst hWidthActual pad).symm.trans (congrArg Prod.fst (R.originalRosterMeasuredRow_eq r hr))
    have h := hCheck hJob (cast (congrArg (fun u => cvqcPrivate1_Word (3*u)) hWidth) shifted)
    rw [hShift] at h
    exact h.trans (hCSS j _)
  change (_ ∧ _) ↔ shifted ∈ fourOriginalRosterAccept V ready r.val
  rw [fourOriginalRosterAccept,dif_pos hr]
  by_cases hw : 3*m ≤ reply.length
  · have hReady : ready r.val = true := decide_eq_true hw
    simp only [hReady,if_true,Finset.mem_filter,Finset.mem_univ,true_and,hSize.mpr hw]
    exact hDecoded
  · have hReady : ready r.val = false := decide_eq_false hw
    simp only [hReady,Bool.false_eq_true,if_false,Finset.notMem_empty,hSize.not.mpr hw,false_and]

/-- On the original transcript, the actual literal Four verdict has the
same guard and accepted-word fiber used by the native density replay. -/
theorem literalVerdicts_iff_originalRosterAccept {front Vfy : ClassicalVerifier}
    (V : ∀ j : cvqcPrivate1_FourJobs jobs, AddSubgroup (cvqcPrivate1_Word (originalRosterWidth jobs v j)))
    (hCSS : ∀ (j : cvqcPrivate1_FourJobs jobs) (y : Fin 3 → cvqcPrivate1_Word (originalRosterWidth jobs v j)),
      let a := originalRosterJobIndex jobs j
      preparationDistillationDecodedChecks jobs[a] (R.originalJobSecret a) (PreparationTreeKind.reportPerm v π) y ↔
        supportedCSSReport (V j) y)
    (x : Str) (tr : Transcript) (r : Fin (rounds jobs d))
    (hAt : front.rounds x+1+r.val < tr.length) (hr : r.val < cvqcPrivate1_N (jobs := jobs) (d := d)) :
    let reply := (tr[front.rounds x+1+r.val]'hAt).2.take (Vfy.msgBound x)
    let W := originalRosterWidth jobs v
    let m := fourOriginalRosterWidth d W r.val
    let pad := fourOriginalRosterMeasuredRow W R.originalRosterKeyTape.2 r.val
    let ready : ℕ → Bool := fun _ => decide (3*m ≤ reply.length)
    R.literalVerdicts (front := front) (V := Vfy) x tr r.val = true ↔
      originalRosterReplyWord m reply + pad.1 ∈ fourOriginalRosterAccept V ready r.val := by
  intro reply W m pad ready
  rw [literalVerdicts,dif_pos ⟨r.isLt,hAt⟩,decide_eq_true_eq]
  exact R.originalRosterReply_iff V hCSS r hr reply

end QSampVerif.HNTest.NativeMeasurement.FourRosterReplay

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolFourOriginalRosterLeafInput


set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option maxRecDepth 9800
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement.FourRosterReplay

open QAlgorithms QAlgorithms.Complexity HonestSourceEval Distillation TrapCode PauliBinary
open FourOriginalClearFrontier
open scoped Classical Matrix

noncomputable section

private abbrev cvqcPrivate2_FourJobs (jobs : List PreparationTreeKind) := Fin (fourPreparationJobIndices jobs).length
private abbrev cvqcPrivate2_Word (n : ℕ) := Fin n → ZMod 2
private abbrev cvqcPrivate2_Key (n : ℕ) := cvqcPrivate2_Word n × cvqcPrivate2_Word n
private abbrev cvqcPrivate2_RosterLeaves (jobs : List PreparationTreeKind) (d : ℕ) :=
  Σ j : Fin jobs.length, Fin (jobs[j].realCopies d)

def fourLeafIndex {jobs : List PreparationTreeKind} (d : ℕ) (i : cvqcPrivate2_FourJobs jobs) :
    Fin (4^d) ≃ Fin (jobs[originalRosterJobIndex jobs i].realCopies d) :=
  finCongr ((jobs[originalRosterJobIndex jobs i].realCopies_of_four d (originalRosterJobIndex_four i)).symm)

def fourRosterInitialLive {jobs : List PreparationTreeKind} (d : ℕ) (i : cvqcPrivate2_FourJobs jobs) :
    FourOriginalLiveLeaf ((fourTreeNodeOrder d).take (fourOriginalRosterProgress d 0 i)) ≃ Fin (4^d) :=
  { toFun := Subtype.val
    invFun := fun l => ⟨l,by
      have h : fourOriginalRosterProgress d 0 i = 0 := by simp [fourOriginalRosterProgress]
      rw [h,List.take_zero]
      exact fun _ h => by cases h⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

def fourRosterLeafEquiv (jobs : List PreparationTreeKind) (d : ℕ) :
    (Σ _ : cvqcPrivate2_FourJobs jobs, Fin (4^d)) ≃ {a : cvqcPrivate2_RosterLeaves jobs d // jobs[a.1] ≠ .ccz} :=
  Equiv.ofBijective (fun a => ⟨⟨originalRosterJobIndex jobs a.1,fourLeafIndex d a.1 a.2⟩,
    originalRosterJobIndex_four a.1⟩) (by
    constructor
    · rintro ⟨i,l⟩ ⟨j,m⟩ h
      have he : originalRosterJobIndex jobs i = originalRosterJobIndex jobs j :=
        congrArg (fun a : {a : cvqcPrivate2_RosterLeaves jobs d // jobs[a.1] ≠ .ccz} => a.val.1) h
      have hij : i = j := (originalRosterJobEquiv jobs).injective (Subtype.ext he)
      subst j
      exact congrArg (Sigma.mk i) (Fin.ext (congrArg
        (fun a : {a : cvqcPrivate2_RosterLeaves jobs d // jobs[a.1] ≠ .ccz} => a.val.2.val) h))
    · rintro ⟨⟨j,l⟩,hKind⟩
      obtain ⟨i,hi⟩ := (originalRosterJobEquiv jobs).surjective ⟨j,hKind⟩
      have hj : originalRosterJobIndex jobs i = j := congrArg Subtype.val hi
      subst j
      refine ⟨⟨i,(fourLeafIndex d i).symm l⟩,Subtype.ext ?_⟩
      exact congrArg (Sigma.mk (originalRosterJobIndex jobs i)) ((fourLeafIndex d i).apply_symm_apply l))

variable {v d bits base ambient sourceRounds gates reports : ℕ}
    {π : Equiv.Perm (Fin (3*7^v))} {jobs : List PreparationTreeKind} {tapes keys : List Str}
    (R : FourRosterReplay v d bits base ambient sourceRounds gates reports π jobs tapes keys)

/-- The original strict check and its honest column share one normalized
CSS description at every selected mixed-width Four job. -/
theorem originalRosterCSS_normalized :
    let width := originalRosterWidth jobs v
    let pattern (i : cvqcPrivate2_FourJobs jobs) := jobs[originalRosterJobIndex jobs i].distillationOrientation v
    ∃ (V : ∀ i, AddSubgroup (cvqcPrivate2_Word (width i))) (s : cvqcPrivate2_FourJobs jobs → ℂ),
      (∀ i, s i ≠ 0) ∧
      (∀ i, vectorWeight (mixedSingleWalsh (publicFrameSplit (pattern i)) (cssAmplitudes (V i) (s i))) = 1) ∧
      ∀ i, let j := originalRosterJobIndex jobs i
        mixedSingleWalsh (publicFrameSplit (pattern i))
          (jobs[j].plainResourceColumn v (R.originalJobSecret j) π) = cssAmplitudes (V i) (s i) ∧
        ∀ r : Fin 3 → cvqcPrivate2_Word (width i),
          preparationDistillationDecodedChecks jobs[j] (R.originalJobSecret j) (PreparationTreeKind.reportPerm v π) r ↔
            supportedCSSReport (V i) r := by
  intro width pattern
  obtain ⟨V,s,hFrame⟩ := R.originalRosterCSS_exists
  have hUnit (i : cvqcPrivate2_FourJobs jobs) :
      vectorWeight (mixedSingleWalsh (publicFrameSplit (pattern i)) (cssAmplitudes (V i) (s i))) = 1 := by
    let W : (cvqcPrivate2_Word (width i) → ℂ) → cvqcPrivate2_Word (width i) → ℂ := mixedSingleWalsh (publicFrameSplit (pattern i))
    let u := jobs[originalRosterJobIndex jobs i].plainResourceColumn v (R.originalJobSecret (originalRosterJobIndex jobs i)) π
    have he : W (W u) = W (cssAmplitudes (V i) (s i)) := congrArg W (hFrame i).1
    have hu : W (cssAmplitudes (V i) (s i)) = u := he.symm.trans (mixedSingleWalsh_involutive _ u)
    exact (congrArg (fun u : cvqcPrivate2_Word (width i) → ℂ => vectorWeight u) hu).trans
      ((jobs[originalRosterJobIndex jobs i]).plainResourceColumn_weight v (R.originalJobSecret (originalRosterJobIndex jobs i)) π)
  refine ⟨V,s,?_,hUnit,hFrame⟩
  intro i hi
  have hZero : cssAmplitudes (V i) (s i) = 0 := by funext z; simp [cssAmplitudes,hi]
  have h := (mixedSingleWalsh_weight (publicFrameSplit (pattern i)) (cssAmplitudes (V i) (s i))).symm.trans (hUnit i)
  have hh := (congrArg (fun u : cvqcPrivate2_Word (width i) → ℂ => vectorWeight u) hZero).symm.trans h
  simp only [vectorWeight,Pi.zero_apply,norm_zero,zero_pow (by decide : 2 ≠ 0),Finset.sum_const_zero,zero_ne_one] at hh

/-- The entering Four words occupy their actual selected physical
prepared-copy wires. CCZ leaves remain in the outside reference. -/
def originalRosterLeafPlace :
    (Σ j : cvqcPrivate2_FourJobs jobs, Fin (4^d) × Fin (originalRosterWidth jobs v j)) ↪ Fin ambient where
  toFun a := R.originalWirePlacement
    ⟨originalRosterJobIndex jobs a.1,fourLeafIndex d a.1 a.2.1,a.2.2⟩
  inj' := by
    rintro ⟨i,l,u⟩ ⟨j,m,w⟩ h
    have he := R.originalWirePlacement.injective h
    have hij : i = j := (originalRosterJobEquiv jobs).injective (Subtype.ext (congrArg Sigma.fst he))
    subst j
    have hl : l = m := Fin.ext (congrArg (fun a => a.2.1.val) he)
    have hw : u = w := Fin.ext (congrArg (fun a => a.2.2.val) he)
    exact congrArg (Sigma.mk i) (Prod.ext hl hw)

theorem originalRosterLeafPlace_range :
    Set.range R.originalRosterLeafPlace = forestSelectedWires R.originalWirePlacement (fun a => jobs[a.1] ≠ .ccz) := by
  ext x
  constructor
  · rintro ⟨⟨i,l,u⟩,rfl⟩
    exact ⟨⟨originalRosterJobIndex jobs i,fourLeafIndex d i l,u⟩,originalRosterJobIndex_four i,rfl⟩
  · rintro ⟨⟨j,l,u⟩,hKind,rfl⟩
    obtain ⟨i,hi⟩ := (originalRosterJobEquiv jobs).surjective ⟨j,hKind⟩
    have hj : originalRosterJobIndex jobs i = j := congrArg Subtype.val hi
    subst j
    exact ⟨⟨i,(fourLeafIndex d i).symm l,u⟩,congrArg (fun l => R.originalWirePlacement
      ⟨originalRosterJobIndex jobs i,l,u⟩) ((fourLeafIndex d i).apply_symm_apply l)⟩

def fourRosterLeafWords (jobs : List PreparationTreeKind) (v d : ℕ) :
    ((Σ j : cvqcPrivate2_FourJobs jobs, Fin (4^d) × Fin (originalRosterWidth jobs v j)) → Bool) ≃
      FourOriginalRosterWords d (originalRosterWidth jobs v) 0 where
  toFun b j l := (bitsEquiv _).symm (fun w => b ⟨j,l.val,w⟩)
  invFun z a := bitsEquiv _ (z a.1 ((fourRosterInitialLive d a.1).symm a.2.1)) a.2.2
  left_inv b := by
    funext ⟨j,l,u⟩
    change bitsEquiv _ ((bitsEquiv _).symm (fun w => b ⟨j,l,w⟩)) u = _
    exact congrFun ((bitsEquiv (originalRosterWidth jobs v j)).apply_symm_apply _) u
  right_inv z := by
    funext j l
    have h : (fourRosterInitialLive d j).symm l.val = l := (fourRosterInitialLive d j).symm_apply_apply l
    change (bitsEquiv _).symm (bitsEquiv _ (z j ((fourRosterInitialLive d j).symm l.val))) = _
    rw [Equiv.symm_apply_apply]
    exact congrArg (z j) h

/-- The exact entering mixed-width Four chart and the complete
unopened complement in the original preparation prover register. -/
def originalRosterLeafPhysicalBasis :
    Qubits ambient ≃ FourOriginalRosterWords d (originalRosterWidth jobs v) 0 ×
      ({w : Fin ambient // w ∉ Set.range R.originalRosterLeafPlace} → Bool) :=
  (targetLoadedBasis R.originalRosterLeafPlace).trans
    ((fourRosterLeafWords jobs v d).prodCongr (Equiv.refl _))

/-- The padded original Four input product equals the selected graph
columns on their actual physical basis, with an arbitrary carried ket. -/
theorem originalRosterLeafInput_onPhysicalBasis
    (V : ∀ i : cvqcPrivate2_FourJobs jobs, AddSubgroup (cvqcPrivate2_Word (originalRosterWidth jobs v i))) (s : cvqcPrivate2_FourJobs jobs → ℂ)
    (columns : ∀ j : Fin jobs.length, Fin (jobs[j].realCopies d) → cvqcPrivate2_Word (jobs[j].resourceRows v) → ℂ)
    (x : Qubits ambient) {S : Type*} (aux : S → ℂ) (a : S) :
    let width := originalRosterWidth jobs v
    let pattern (j : cvqcPrivate2_FourJobs jobs) := jobs[originalRosterJobIndex jobs j].distillationOrientation v
    ∀ (F : FourOriginalRosterClear d width pattern V s 0)
      (_hColumns : ∀ i l, (F i).columns l = columns (originalRosterJobIndex jobs i) (fourLeafIndex d i l.val))
      (pad : ∀ i, Fin (4^d) → cvqcPrivate2_Key (width i)),
    F.padded (fun i l => pad i l.val) aux ((R.originalRosterLeafPhysicalBasis x).1,a) =
      (∏ i : cvqcPrivate2_FourJobs jobs, ∏ l : Fin (4^d),
        (wordPadMatrix (pad i l) *ᵥ columns (originalRosterJobIndex jobs i) (fourLeafIndex d i l))
          ((bitsEquiv _).symm (fun w => x (R.originalRosterLeafPlace ⟨i,l,w⟩)))) * aux a := by
  intro width pattern F hColumns pad
  unfold FourOriginalRosterClear.padded
  apply congrArg (· * aux a)
  apply Finset.prod_congr rfl
  intro i _
  let E := fourRosterInitialLive d i
  unfold FourOriginalClearFrontier.padded
  simp only [mul_one]
  rw [← E.symm.prod_comp]
  apply Finset.prod_congr rfl
  intro l _
  rw [hColumns]
  rfl

/-- The actual selected graph product on the entering Four wires uses
the same factorization as the analytic original leaf chart. -/
theorem originalRosterLeafInput_eq_selectedProduct
    (V : ∀ i : cvqcPrivate2_FourJobs jobs, AddSubgroup (cvqcPrivate2_Word (originalRosterWidth jobs v i))) (s : cvqcPrivate2_FourJobs jobs → ℂ)
    (columns : ∀ j : Fin jobs.length, Fin (jobs[j].realCopies d) → cvqcPrivate2_Word (jobs[j].resourceRows v) → ℂ)
    (x : Qubits ambient) {S : Type*} (aux : S → ℂ) (a : S) :
    let width := originalRosterWidth jobs v
    let pattern (j : cvqcPrivate2_FourJobs jobs) := jobs[originalRosterJobIndex jobs j].distillationOrientation v
    ∀ (F : FourOriginalRosterClear d width pattern V s 0),
      (∀ i l, wordPadMatrix (R.originalRosterLeafPads i l.val) *ᵥ (F i).columns l =
        columns (originalRosterJobIndex jobs i) (fourLeafIndex d i l.val)) →
      F.padded (fun i l => R.originalRosterLeafPads i l.val) aux ((R.originalRosterLeafPhysicalBasis x).1,a) =
        forestSelectedProduct R.originalWirePlacement (fun u => jobs[u.1] ≠ .ccz) columns x * aux a := by
  intro width pattern F hColumns
  unfold FourOriginalRosterClear.padded
  apply congrArg (· * aux a)
  let e := fourRosterLeafEquiv jobs d
  let value (u : {u : cvqcPrivate2_RosterLeaves jobs d // jobs[u.1] ≠ .ccz}) :=
    forestColumn R.originalWirePlacement columns u.val x
  have hProduct (i : cvqcPrivate2_FourJobs jobs) :
      (F i).padded (fun l => R.originalRosterLeafPads i l.val) (fun _ : Unit => 1)
        ((R.originalRosterLeafPhysicalBasis x).1 i,()) = ∏ l : Fin (4^d), value (e ⟨i,l⟩) := by
    unfold FourOriginalClearFrontier.padded
    simp only [mul_one]
    rw [← (fourRosterInitialLive d i).symm.prod_comp]
    apply Finset.prod_congr rfl
    intro l _
    rw [hColumns]
    rfl
  change (∏ i, (F i).padded (fun l => R.originalRosterLeafPads i l.val) (fun _ : Unit => 1)
    ((R.originalRosterLeafPhysicalBasis x).1 i,())) = _
  simp only [hProduct]
  rw [← Fintype.prod_sigma (fun t => value (e t)),e.prod_comp value]
  exact (Finset.prod_subtype _ (by simp) (fun u : cvqcPrivate2_RosterLeaves jobs d =>
    forestColumn R.originalWirePlacement columns u x)).symm

end

end QSampVerif.HNTest.NativeMeasurement.FourRosterReplay

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolFourOriginalRosterReadPath


set_option autoImplicit false
set_option maxRecDepth 9900
set_option maxHeartbeats 2850000
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement.FourRosterReplay

open QAlgorithms QAlgorithms.Complexity HonestSourceEval Distillation TrapCode PauliBinary NativeFixedTranscript CCZInjection
open FourOriginalClearFrontier
open scoped Classical Matrix

private abbrev cvqcPrivate3_Word (n : ℕ) := Fin n → ZMod 2
private abbrev cvqcPrivate3_FourJobs (jobs : List PreparationTreeKind) := Fin (fourPreparationJobIndices jobs).length
private abbrev cvqcPrivate3_Cuts (jobs : List PreparationTreeKind) (d : ℕ) := (fourPreparationJobIndices jobs).length*(fourTreeNodeOrder d).length
private abbrev cvqcPrivate3_width (jobs : List PreparationTreeKind) (v d k : ℕ) := fourOriginalRosterWidth d (originalRosterWidth jobs v) k

/-- The complete literal path and the actual clipped projection for the
original Four window of an arbitrary prover, including missing rounds. -/
noncomputable def originalRosterReadPath {jobs : List PreparationTreeKind} {v d : ℕ}
    (P : Prover) (next : Transcript → Str) (start cap : ℕ) (initial : Transcript)
    (a : Path P start (cvqcPrivate3_Cuts jobs d)) (V : ∀ j : cvqcPrivate3_FourJobs jobs, AddSubgroup (cvqcPrivate3_Word (originalRosterWidth jobs v j))) :
    NativePacketReadPath P.n (fun k => 3*cvqcPrivate3_width jobs v d k) :=
  let step k := nativePacketProverStep P (start+k)
  let records := adaptiveRecords P next start (cvqcPrivate3_Cuts jobs d) a initial
  let raw := nativePacketLiteralRaw P start records
  let ready (k : ℕ) := decide (3*cvqcPrivate3_width jobs v d k ≤ ((List.ofFn (raw k)).take cap).length)
  ⟨step,fun k => next (nativePacketTranscriptFromRows step next initial raw k),raw,
    fun k b => originalRosterReplyWord (cvqcPrivate3_width jobs v d k) ((List.ofFn b).take cap),fourOriginalRosterAccept V ready⟩

variable {v d bits base ambient sourceRounds gates reports : ℕ} {π : Equiv.Perm (Fin (3*7^v))}
    {jobs : List PreparationTreeKind} {tapes keys : List Str}
    {front Vfy : ClassicalVerifier}
    (P : Prover) (R : FourRosterReplay v d bits base ambient sourceRounds gates reports π jobs tapes keys)

/-- The normalized read-path representation retains every original raw
reply and message. Padding a missing step leaves its identity response. -/
theorem originalRosterReadPath_records
    (next : Transcript → Str) (start cap : ℕ) (initial : Transcript) (a : Path P start (cvqcPrivate3_Cuts jobs d))
    (V : ∀ j : cvqcPrivate3_FourJobs jobs, AddSubgroup (cvqcPrivate3_Word (originalRosterWidth jobs v j))) :
    (originalRosterReadPath P next start cap initial a V).records 0 (cvqcPrivate3_Cuts jobs d) =
      (adaptiveRecords P next start (cvqcPrivate3_Cuts jobs d) a initial).map nativePacketNormalizeRecord := by
  let N := cvqcPrivate3_Cuts jobs d
  let Q := originalRosterReadPath P next start cap initial a V
  let raw := nativePacketLiteralRaw P start (adaptiveRecords P next start N a initial)
  let step k := nativePacketProverStep P (start+k)
  have hTranscript : nativePacketTranscriptFromRows step next initial raw N =
      adaptiveResourceHistory P next start N a initial :=
    nativePacketTranscriptFromRows_eq_actual P next start N initial a raw
      (nativePacketLiteralRaw_eq_proverPathArray P next start N initial a)
  refine NativePacketReadPath.records_eq_normalized_adaptive P next start N initial a Q rfl (fun _ _ => rfl) ?_
  intro k hk
  change next (nativePacketTranscriptFromRows step next initial raw k) =
    next ((adaptiveResourceHistory P next start N a initial).take (initial.length+k))
  rw [← hTranscript,nativePacketTranscriptFromRows_take step next initial raw k N hk.le]

/-- The original packet chart uses exactly the chronological raw rows
that index the full adaptive Four reference. -/
theorem originalRosterReadPath_rawRows
    (next : Transcript → Str) (start cap : ℕ) (initial : Transcript) (a : Path P start (cvqcPrivate3_Cuts jobs d))
    (V : ∀ j : cvqcPrivate3_FourJobs jobs, AddSubgroup (cvqcPrivate3_Word (originalRosterWidth jobs v j))) :
    let Q := originalRosterReadPath P next start cap initial a V
    Q.raw = fourOriginalRosterRawRow (nativePacketProverPathArray P start (cvqcPrivate3_Cuts jobs d) a) := by
  intro Q
  funext k
  change nativePacketLiteralRaw P start (adaptiveRecords P next start (cvqcPrivate3_Cuts jobs d) a initial) k =
    if hk : k < cvqcPrivate3_Cuts jobs d then nativePacketProverPathArray P start (cvqcPrivate3_Cuts jobs d) a ⟨k,hk⟩ else fun _ => false
  by_cases hk : k < cvqcPrivate3_Cuts jobs d
  · rw [dif_pos hk]
    exact nativePacketLiteralRaw_eq_proverPathArray P next start (cvqcPrivate3_Cuts jobs d) initial a ⟨k,hk⟩
  · rw [dif_neg hk]
    exact nativePacketLiteralRaw_eq_zero_of_ge P next start (cvqcPrivate3_Cuts jobs d) initial a k (Nat.le_of_not_gt hk)

/-- On a common public Four policy, the same original raw path gives the
same physical instrument across different private prefixes of equal length. -/
theorem originalRosterReadPath_eq_of_length (left right : Transcript → Str) (start cap : ℕ)
    (past past' : Transcript) (a : Path P start (cvqcPrivate3_Cuts jobs d))
    (V : ∀ j : cvqcPrivate3_FourJobs jobs, AddSubgroup (cvqcPrivate3_Word (originalRosterWidth jobs v j)))
    (hLength : past.length = past'.length)
    (hNext : ∀ u w : Transcript, u.length = w.length → left u = right w) :
    originalRosterReadPath P left start cap past a V = originalRosterReadPath P right start cap past' a V := by
  let N := cvqcPrivate3_Cuts jobs d
  let step k := nativePacketProverStep P (start+k)
  let raw := nativePacketLiteralRaw P start (adaptiveRecords P left start N a past)
  let raw' := nativePacketLiteralRaw P start (adaptiveRecords P right start N a past')
  have hRaw : raw = raw' := (originalRosterReadPath_rawRows P left start cap past a V).trans
    (originalRosterReadPath_rawRows P right start cap past' a V).symm
  have hMessage : (fun k => left (nativePacketTranscriptFromRows step left past raw k)) =
      fun k => right (nativePacketTranscriptFromRows step right past' raw' k) := by
    funext k
    apply hNext
    rw [nativePacketTranscriptFromRows_length,nativePacketTranscriptFromRows_length,hLength]
  let packet (raw : ∀ k, Qubits (step k).outW.length) (msg : ℕ → Str) :
      NativePacketReadPath P.n (fun k => 3*cvqcPrivate3_width jobs v d k) :=
    ⟨step,msg,raw,fun k b => originalRosterReplyWord (cvqcPrivate3_width jobs v d k) ((List.ofFn b).take cap),
      fourOriginalRosterAccept V (fun k => decide (3*cvqcPrivate3_width jobs v d k ≤ ((List.ofFn (raw k)).take cap).length))⟩
  exact congrArg₂ packet hRaw hMessage

/-- The complete Four read path with the original measured pad tape
passes exactly when every actual clipped verifier verdict passes. -/
theorem originalRosterReadPath_passes (next : Transcript → Str)
    (x : Str) (initial : Transcript) (a : Path P (front.rounds x+1) (cvqcPrivate3_Cuts jobs d))
    (V : ∀ j : cvqcPrivate3_FourJobs jobs, AddSubgroup (cvqcPrivate3_Word (originalRosterWidth jobs v j)))
    (hCSS : ∀ (j : cvqcPrivate3_FourJobs jobs) (y : Fin 3 → cvqcPrivate3_Word (originalRosterWidth jobs v j)),
      let u := originalRosterJobIndex jobs j
      preparationDistillationDecodedChecks jobs[u] (R.originalJobSecret u) (PreparationTreeKind.reportPerm v π) y ↔
        supportedCSSReport (V j) y)
    (hLen : initial.length = front.rounds x+1) :
    let start := front.rounds x+1
    let N := cvqcPrivate3_Cuts jobs d
    let Q := originalRosterReadPath P next start (Vfy.msgBound x) initial a V
    let t := adaptiveResourceHistory P next start N a initial
    Q.passes 0 N (fourOriginalRosterMeasuredEquiv (originalRosterWidth jobs v) R.originalRosterKeyTape.2) ↔
      ∀ i : Fin N, R.literalVerdicts (front := front) (V := Vfy) x t i.val = true := by
  intro start N Q t
  rw [fourOriginalRosterMeasuredEquiv_apply,← fourOriginalRosterMeasuredTape_eq,Q.passes_table]
  refine forall_congr' (fun i => ?_)
  have hRound : i.val < rounds jobs d := by rw [originalRosterCount]; exact i.isLt
  let r : Fin (rounds jobs d) := ⟨i.val,hRound⟩
  have hAt : start+i.val < t.length := by
    rw [adaptiveResourceHistory_length,hLen]
    exact Nat.add_lt_add_left i.isLt start
  let L := adaptiveRecords P next start N a initial
  have hRec : i.val < L.length := (adaptiveRecords_length P next start N a initial).symm ▸ i.isLt
  let packet := L[i.val]
  have hCell : t[start+i.val]? = some packet.2 := by
    change (initial ++ L.map Prod.snd)[start+i.val]? = _
    rw [List.getElem?_append_right (by rw [hLen]; omega),hLen,Nat.add_sub_cancel_left,List.getElem?_map,
      List.getElem?_eq_getElem hRec]
    rfl
  have hReport : (t[start+i.val]'hAt).2 = List.ofFn (Q.raw i.val) := by
    rw [List.getElem?_eq_getElem hAt] at hCell
    exact (congrArg Prod.snd (Option.some.inj hCell)).trans
      (nativePacketLiteralRaw_at P next start N initial a i.val packet (List.getElem?_eq_getElem hRec)).symm
  let pad (k : ℕ) := fourOriginalRosterMeasuredRow (originalRosterWidth jobs v) R.originalRosterKeyTape.2 k
  let accepts (k : ℕ) := Q.select k (Q.raw k) + (pad k).1 ∈ Q.accept k
  change accepts (0+i.val) ↔ R.literalVerdicts (front := front) (V := Vfy) x t i.val = true
  rw [Nat.zero_add]
  let clipped := (List.ofFn (Q.raw i.val)).take (Vfy.msgBound x)
  let ready : ℕ → Bool := fun _ => decide (3*cvqcPrivate3_width jobs v d i.val ≤ clipped.length)
  have hAccept : Q.accept i.val = fourOriginalRosterAccept V ready i.val := by
    change fourOriginalRosterAccept V (fun k => decide
      (3*cvqcPrivate3_width jobs v d k ≤ ((List.ofFn (Q.raw k)).take (Vfy.msgBound x)).length)) i.val = _
    unfold fourOriginalRosterAccept
    rfl
  have hCheck := R.literalVerdicts_iff_originalRosterAccept (front := front) (Vfy := Vfy) V hCSS x t r hAt i.isLt
  change (R.literalVerdicts (front := front) (V := Vfy) x t i.val = true ↔
    originalRosterReplyWord (cvqcPrivate3_width jobs v d i.val) ((t[start+i.val]'hAt).2.take (Vfy.msgBound x)) + (pad i.val).1 ∈
      fourOriginalRosterAccept V (fun _ => decide
        (3*cvqcPrivate3_width jobs v d i.val ≤ ((t[start+i.val]'hAt).2.take (Vfy.msgBound x)).length)) i.val) at hCheck
  rw [hReport] at hCheck
  change (Q.select i.val (Q.raw i.val) + (pad i.val).1 ∈ Q.accept i.val) ↔ _
  rw [hAccept]
  exact hCheck.symm

/-- The path instrument acts on the same original pure entering vector and
makes exactly the original controller's complete Four acceptance test. -/
theorem originalRosterReadPath_density (next : Transcript → Str)
    (x : Str) (initial : Transcript) (a : Path P (front.rounds x+1) (cvqcPrivate3_Cuts jobs d))
    (V : ∀ j : cvqcPrivate3_FourJobs jobs, AddSubgroup (cvqcPrivate3_Word (originalRosterWidth jobs v j)))
    (hCSS : ∀ (j : cvqcPrivate3_FourJobs jobs) (y : Fin 3 → cvqcPrivate3_Word (originalRosterWidth jobs v j)),
      let u := originalRosterJobIndex jobs j
      preparationDistillationDecodedChecks jobs[u] (R.originalJobSecret u) (PreparationTreeKind.reportPerm v π) y ↔
        supportedCSSReport (V j) y)
    (hLen : initial.length = front.rounds x+1) (ψ : QState P.n) :
    let start := front.rounds x+1
    let N := cvqcPrivate3_Cuts jobs d
    let Q := originalRosterReadPath P next start (Vfy.msgBound x) initial a V
    let t := adaptiveResourceHistory P next start N a initial
    let K := adaptivePathKraus P next start N a initial
    nativePacketPhysicalSuffix (fun k => 3*cvqcPrivate3_width jobs v d k) Q.step Q.msg Q.raw Q.select Q.accept 0 N
      (fourOriginalRosterMeasuredEquiv (originalRosterWidth jobs v) R.originalRosterKeyTape.2) (amplitudeDensity ψ) =
      if ∀ i : Fin N, R.literalVerdicts (front := front) (V := Vfy) x t i.val = true
      then amplitudeDensity (K *ᵥ ψ) else 0 := by
  intro start N Q t K
  change nativePacketPhysicalSuffix _ Q.step Q.msg Q.raw Q.select Q.accept 0 N _
    (Matrix.vecMulVec ψ (star ψ)) = _
  rw [Q.physicalSuffix_eq_replay,
    originalRosterReadPath_records P next start (Vfy.msgBound x) initial a V,nativePacketNormalizeRecords_replay,
    if_congr (R.originalRosterReadPath_passes P next x initial a V hCSS hLen) rfl rfl]
  rw [show K *ᵥ ψ = _ from adaptivePathKraus_apply P next start N a initial ψ,adaptivePath_eq_replay]
  rfl

end QSampVerif.HNTest.NativeMeasurement.FourRosterReplay

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolFourOriginalRosterPublicPath


set_option autoImplicit false
set_option maxRecDepth 10200
set_option maxHeartbeats 2700000
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement.FourRosterReplay

open QAlgorithms QAlgorithms.Complexity HonestSourceEval Distillation NativeFixedTranscript NativeProgramEncoding
open FourOriginalClearFrontier _root_.QSampVerif.NativeEvalProgram
open scoped Classical Matrix

private abbrev cvqcPrivate4_Word (n : ℕ) := Fin n → ZMod 2
private abbrev cvqcPrivate4_FourJobs (jobs : List PreparationTreeKind) := Fin (fourPreparationJobIndices jobs).length
private abbrev cvqcPrivate4_Cuts (jobs : List PreparationTreeKind) (d : ℕ) := (fourPreparationJobIndices jobs).length*(fourTreeNodeOrder d).length

variable {v d bits base ambient sourceRounds gates reports : ℕ}
    {π : Equiv.Perm (Fin (3*7^v))} {jobs : List PreparationTreeKind} {tapes keys : List Str}
    {front Vfy : ClassicalVerifier}
    (R : FourRosterReplay v d bits base ambient sourceRounds gates reports π jobs tapes keys)

/-- An already recorded Four verdict depends only on that raw reply
and the original private book at every later transcript prefix. -/
theorem literalVerdicts_take (x : Str) (tr : Transcript) (k cut : ℕ)
    (hk : k < rounds jobs d) (hAt : front.rounds x+1+k < (tr.take cut).length) :
    R.literalVerdicts (front := front) (V := Vfy) x (tr.take cut) k =
      R.literalVerdicts (front := front) (V := Vfy) x tr k := by
  have hTake : (tr.take cut).length ≤ tr.length := by rw [List.length_take]; exact Nat.min_le_right _ _
  have hFull : front.rounds x+1+k < tr.length := hAt.trans_le hTake
  rw [literalVerdicts,dif_pos ⟨hk,hAt⟩,literalVerdicts,dif_pos ⟨hk,hFull⟩]
  simp only [List.getElem_take]

/-- The public Four policy sends the original program on the selected
physical leaves at each absolute clock. -/
noncomputable def originalRosterPublicNext (start : ℕ) (tr : Transcript) : Str :=
  if h : tr.length-start < rounds jobs d then
    evalProgram ambient gates reports (R.eval ⟨tr.length-start,h⟩) le_rfl
  else []

variable {π' : Equiv.Perm (Fin (3*7^v))} {tapes' keys' : List Str}
    (R' : FourRosterReplay v d bits base ambient sourceRounds gates reports π' jobs tapes' keys')

/-- At any complete accepted original Four prefix, the clipped literal
command agrees with the public controller on the same selected leaves. -/
theorem originalRosterPublicNext_eq {context bounds reveal send check fourSend fourCheck : Str → Str}
    (hCB : ProtocolFourTypedCallbacks front context bounds fourSend fourCheck)
    (hState : ProtocolFourStageState front Vfy reveal send check)
    (hRoute : ProtocolFourRosterRouteSpec Vfy send fourSend check fourCheck)
    (lam : ℕ) (C : TargetCircuit) (tape : Str) (tr : Transcript) (r : Fin (rounds jobs d))
    (hSelection : (R.leaves r).selected = (R'.leaves r).selected)
    (hClock : rounds jobs d = protocolFourDistillationRounds lam C) :
    let x := commonInput lam C
    let cut := front.rounds x
    tr.length = cut+1+r.val →
    (front.output (front.view x tape (tr.take cut))).isSome = true →
    context (Vfy.view x tape tr) = contextWord v d bits base sourceRounds π jobs tapes keys →
    bounds x = tup [unary ambient,unary gates,unary reports] →
    sharedEvalInputSize ambient gates reports ≤ Vfy.msgBound x →
    (∀ i : Fin r.val, R.literalVerdicts (front := front) (V := Vfy) x tr i.val = true) →
    (Vfy.next (Vfy.view x tape tr)).take (Vfy.msgBound x) = R'.originalRosterPublicNext (cut+1) tr := by
  intro x cut hLength hFront hContext hBounds hCap hPass
  have hRound : r.val < protocolFourDistillationRounds lam C := hClock ▸ r.isLt
  have hTotal : r.val < protocolFourAndGadgetRounds lam C := hRound.trans_le (Nat.le_add_right _ _)
  have hNext := (R.literalPrefix_original hCB hState hRoute lam C tape tr r.val hLength hTotal.le hClock hFront hContext).2
  change Vfy.next (Vfy.view x tape tr) =
    (if r.val < protocolFourAndGadgetRounds lam C ∧ (∀ i : Fin r.val,
      R.literalVerdicts (front := front) (V := Vfy) x tr i.val = true)
      then send (tup [Vfy.view x tape tr,unary r.val]) else []) at hNext
  rw [hNext,if_pos ⟨hTotal,hPass⟩,(hRoute lam C tape tr r.val).1 hRound,R.send_eq hCB x tape tr r hContext hBounds]
  unfold originalRosterPublicNext
  simp only [hLength,Nat.add_sub_cancel_left,dif_pos r.isLt,Fin.eta]
  let word (E : {E : EvalCircuit // E.N ≤ ambient}) := evalProgram ambient gates reports E.val E.property
  have hProgram := congrArg word
    (Subtype.ext (R.eval_of_publicSelection R' r hSelection) :
      (⟨R.eval r,le_rfl⟩ : {E : EvalCircuit // E.N ≤ ambient}) = ⟨R'.eval r,le_rfl⟩)
  exact (List.take_of_length_le ((evalProgram_inputLength ambient gates reports (R.eval r) le_rfl).le.trans hCap)).trans hProgram

/-- Once the disclosed selected geometry is fixed, the guarded native
Four density can use a single public command policy for all original
private leaf key tables, including histories with short replies. -/
theorem originalRosterReadPath_apply_public {A : Type*} [AddCommMonoid A] [Module ℂ A]
    {context bounds reveal send check fourSend fourCheck : Str → Str}
    (hCB : ProtocolFourTypedCallbacks front context bounds fourSend fourCheck)
    (hState : ProtocolFourStageState front Vfy reveal send check)
    (hRoute : ProtocolFourRosterRouteSpec Vfy send fourSend check fourCheck)
    (lam : ℕ) (C : TargetCircuit) (tape : Str) (initial : Transcript) (P : Prover)
    (a : Path P (front.rounds (commonInput lam C)+1) (cvqcPrivate4_Cuts jobs d))
    (V : ∀ j : cvqcPrivate4_FourJobs jobs, AddSubgroup (cvqcPrivate4_Word (originalRosterWidth jobs v j)))
    (hCSS : ∀ (j : cvqcPrivate4_FourJobs jobs) (y : Fin 3 → cvqcPrivate4_Word (originalRosterWidth jobs v j)),
      let u := originalRosterJobIndex jobs j
      preparationDistillationDecodedChecks jobs[u] (R.originalJobSecret u) (PreparationTreeKind.reportPerm v π) y ↔
        supportedCSSReport (V j) y)
    (hSelection : ∀ r : Fin (rounds jobs d), (R.leaves r).selected = (R'.leaves r).selected)
    (hClock : rounds jobs d = protocolFourDistillationRounds lam C) (ψ : QState P.n)
    (actual : Transcript → Str)
    (readout : Transcript → Matrix (Qubits P.n) (Qubits P.n) ℂ →ₗ[ℂ] A) :
    let x := commonInput lam C
    let cut := front.rounds x
    let start := cut+1
    let N := cvqcPrivate4_Cuts jobs d
    let fixedNext := R'.originalRosterPublicNext start
    let Q := originalRosterReadPath P fixedNext start (Vfy.msgBound x) initial a V
    let t := adaptiveResourceHistory P actual start N a initial
    let K := adaptivePathKraus P actual start N a initial
    initial.length = start →
    (front.output (front.view x tape (initial.take cut))).isSome = true →
    (∀ tr, tr.take start = initial →
      context (Vfy.view x tape tr) = contextWord v d bits base sourceRounds π jobs tapes keys) →
    (∀ tr, start ≤ tr.length → tr.length < start+N →
      actual tr = (Vfy.next (Vfy.view x tape tr)).take (Vfy.msgBound x)) →
    bounds x = tup [unary ambient,unary gates,unary reports] →
    sharedEvalInputSize ambient gates reports ≤ Vfy.msgBound x →
    readout (adaptiveResourceHistory P fixedNext start N a initial)
      (nativePacketPhysicalSuffix (fun k => 3*fourOriginalRosterWidth d (originalRosterWidth jobs v) k)
      Q.step Q.msg Q.raw Q.select Q.accept 0 N
      (fourOriginalRosterMeasuredEquiv (originalRosterWidth jobs v) R.originalRosterKeyTape.2) (amplitudeDensity ψ)) =
      readout t (if ∀ i : Fin N, R.literalVerdicts (front := front) (V := Vfy) x t i.val = true
        then amplitudeDensity (K *ᵥ ψ) else 0) := by
  intro x cut start N fixedNext Q t K hInitial hFront hContext hActual hBounds hCap
  rw [R.originalRosterReadPath_density P fixedNext x initial a V hCSS hInitial ψ]
  let accept (tr : Transcript) := ∀ i : Fin N, R.literalVerdicts (front := front) (V := Vfy) x tr i.val = true
  have hAgree (next : Transcript → Str) :
      let full := (adaptivePath P next start N a initial ψ).1
      accept full → ∀ j < N, actual (full.take (initial.length+j)) = fixedNext (full.take (initial.length+j)) := by
    intro full hPass j hj
    have hFull : full = adaptiveResourceHistory P next start N a initial :=
      congrArg Prod.fst (adaptivePath_eq_replay P next start N a initial ψ)
    have hLen : full.length = start+N := by rw [hFull,adaptiveResourceHistory_length,hInitial]
    have hjRound : j < rounds jobs d := by rw [originalRosterCount]; exact hj
    let r : Fin (rounds jobs d) := ⟨j,hjRound⟩
    let tr := full.take (initial.length+j)
    have hTrLen : tr.length = start+r.val :=
      (List.length_take_of_le (by rw [hLen,hInitial]; exact Nat.add_le_add_left hj.le _)).trans
        (congrArg (· + j) hInitial)
    have hPrefix : tr.take start = initial := by
      unfold tr
      rw [List.take_take,Nat.min_eq_left (by rw [hInitial]; exact Nat.le_add_right _ _),hFull]
      let row := initial ++ (adaptiveRecords P next start N a initial).map Prod.snd
      exact (congrArg (fun k => row.take k) hInitial.symm).trans List.take_append_length
    have hTrFront : tr.take cut = initial.take cut := by
      have hTake : (tr.take start).take cut = tr.take cut := by
        rw [List.take_take,Nat.min_eq_left (Nat.le_succ cut)]
      exact hTake.symm.trans (congrArg (List.take cut) hPrefix)
    change actual tr = fixedNext tr
    rw [hActual tr (by rw [hTrLen]; exact Nat.le_add_right _ _)
      (by rw [hTrLen]; exact Nat.add_lt_add_left hj _)]
    apply R.originalRosterPublicNext_eq R' hCB hState hRoute lam C tape tr r (hSelection r) hClock
      hTrLen (by rwa [hTrFront]) (hContext tr hPrefix) hBounds hCap
    intro i
    have hAt : front.rounds x+1+i.val < tr.length := by rw [hTrLen]; exact Nat.add_lt_add_left i.isLt _
    have his := hPass ⟨i.val,i.isLt.trans hj⟩
    rw [R.literalVerdicts_take x full i.val (initial.length+j) (i.isLt.trans hjRound) hAt]
    exact his
  have hPath := adaptivePath_accepted_eq_of_prefixCommand P fixedNext actual start N a initial ψ accept
    (fun row => readout row.1 (amplitudeDensity row.2))
    (fun h j hj => (hAgree fixedNext h j hj).symm) (fun h j hj => (hAgree actual h j hj).symm)
  simp only [adaptivePath_eq_replay] at hPath
  change (if accept (adaptiveResourceHistory P fixedNext start N a initial)
    then readout (adaptiveResourceHistory P fixedNext start N a initial)
      (amplitudeDensity ((adaptiveRecords P fixedNext start N a initial).foldl replayRecord ψ)) else 0) =
    (if accept t then readout t (amplitudeDensity ((adaptiveRecords P actual start N a initial).foldl replayRecord ψ)) else 0) at hPath
  have hStateEq (next : Transcript → Str) :
      adaptivePathKraus P next start N a initial *ᵥ ψ =
        (adaptiveRecords P next start N a initial).foldl replayRecord ψ :=
    (adaptivePathKraus_apply P next start N a initial ψ).trans
      (congrArg Prod.snd (adaptivePath_eq_replay P next start N a initial ψ))
  change readout (adaptiveResourceHistory P fixedNext start N a initial)
    (if accept (adaptiveResourceHistory P fixedNext start N a initial)
      then amplitudeDensity (adaptivePathKraus P fixedNext start N a initial *ᵥ ψ) else 0) =
    readout t (if accept t then amplitudeDensity (adaptivePathKraus P actual start N a initial *ᵥ ψ) else 0)
  rw [hStateEq fixedNext,hStateEq actual]
  simpa only [apply_ite,map_zero] using hPath

end QSampVerif.HNTest.NativeMeasurement.FourRosterReplay

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolFourOriginalRosterRejection


set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 10100
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement.FourRosterReplay

open QAlgorithms QAlgorithms.Complexity HonestSourceEval Distillation NativeFixedTranscript
open scoped Classical

variable {v d bits base ambient sourceRounds gates reports : ℕ}
    {π : Equiv.Perm (Fin (3*7^v))} {jobs : List PreparationTreeKind} {tapes keys : List Str}
    {front beforeCCZ V : ClassicalVerifier}
    (R : FourRosterReplay v d bits base ambient sourceRounds gates reports π jobs tapes keys)

include R in
/-- A literal post-disclosure prefix with the original roster context
can emit only the empty success word. -/
theorem literalPrefix_output_of_isSome {context bounds reveal send check fourSend fourCheck : Str → Str}
    (hCB : ProtocolFourTypedCallbacks front context bounds fourSend fourCheck)
    (hState : ProtocolFourStageState front beforeCCZ reveal send check)
    (hRoute : ProtocolFourRosterRouteSpec beforeCCZ send fourSend check fourCheck)
    (lam : ℕ) (C : TargetCircuit) (tape : Str) (tr : Transcript)
    (hClock : rounds jobs d = protocolFourDistillationRounds lam C) :
    let x := commonInput lam C
    context (beforeCCZ.view x tape tr) = contextWord v d bits base sourceRounds π jobs tapes keys →
    (beforeCCZ.output (beforeCCZ.view x tape tr)).isSome = true →
    beforeCCZ.output (beforeCCZ.view x tape tr) = some [] := by
  intro x hContext hOut
  let cut := front.rounds x
  let total := protocolFourAndGadgetRounds lam C
  let accept := R.literalVerdicts (front := front) (V := beforeCCZ) x tr
  have hCheck (j : ℕ) (hj : j < min (tr.length-(cut+1)) total) :
      check (tup [beforeCCZ.view x tape tr,unary j]) = [accept j] := by
    rw [(hRoute lam C tape tr j).2]
    by_cases hRound : j < rounds jobs d
    · have hAt : front.rounds x+1+j < tr.length := by
        have hj' := hj.trans_le (Nat.min_le_left _ _)
        change cut+1+j < _
        omega
      let r : Fin (rounds jobs d) := ⟨j,hRound⟩
      rw [if_pos (hClock ▸ hRound),show accept j = _ from dif_pos ⟨hRound,hAt⟩]
      exact R.check_originalRaw_bit hCB x tape tr r hAt hContext
    · have hNo : ¬j < protocolFourDistillationRounds lam C := hClock ▸ hRound
      rw [if_neg hNo,show accept j = true from dif_neg (fun h => hRound h.1)]
  have H := (hState lam C tape tr accept hCheck).2
  change beforeCCZ.output (beforeCCZ.view x tape tr) = _ at H
  rw [H] at hOut ⊢
  split at hOut
  · rename_i hPass
    exact if_pos hPass
  · contradiction

/-- A rejected raw Four record remains rejected through the actual
decorations and every later accepted-output continuation. -/
theorem literalFourReject_noExtension {O : Type*}
    {context bounds reveal send check fourSend fourCheck : Str → Str}
    (hCB : ProtocolFourTypedCallbacks front context bounds fourSend fourCheck)
    (hState : ProtocolFourStageState front beforeCCZ reveal send check)
    (hRoute : ProtocolFourRosterRouteSpec beforeCCZ send fourSend check fourCheck)
    (lam : ℕ) (C : TargetCircuit) (tape : Str) (tr : Transcript) (decode : Str → Option O)
    (hClock : rounds jobs d = protocolFourDistillationRounds lam C) :
    let x := commonInput lam C
    let cut := front.rounds x
    let endFour := cut+1+rounds jobs d
    let endDecoration := beforeCCZ.rounds x
    let total := protocolFourAndGadgetRounds lam C
    endDecoration = cut+1+total → tr.length = endFour →
    (front.output (front.view x tape (tr.take cut))).isSome = true →
    beforeCCZ.msgBound x = V.msgBound x →
    (∀ τ, tr <+: τ →
      context (beforeCCZ.view x tape τ) = contextWord v d bits base sourceRounds π jobs tapes keys) →
    (∀ τ, (V.output (V.view x tape τ)).isSome = true →
      (beforeCCZ.output (beforeCCZ.view x tape (τ.take endDecoration))).isSome = true) →
    (¬∀ r : Fin (rounds jobs d), R.literalVerdicts (front := front) (V := V) x tr r.val = true) →
    ∀ τ, tr <+: τ → (V.output (V.view x tape τ)).bind decode = none := by
  intro x cut endFour endDecoration total hDecoration hLen hFront hCap hContext hV hReject τ hPrefix
  cases hOutput : V.output (V.view x tape τ) with
  | none => rfl
  | some y =>
    have hAccepted := hV τ (by rw [hOutput]; rfl)
    let u := τ.take endDecoration
    let k := u.length-(cut+1)
    have hFourTotal : rounds jobs d ≤ total := by
      rw [hClock]
      exact Nat.le_add_right _ _
    have hTakeTr : u.take tr.length = tr := by
      obtain ⟨tail,rfl⟩ := hPrefix
      change ((tr++tail).take endDecoration).take tr.length = tr
      rw [List.take_take,Nat.min_eq_left (by rw [hLen,hDecoration]; exact Nat.add_le_add_left hFourTotal _),
        List.take_append_length]
    have hPref : tr <+: u := by rw [← hTakeTr]; exact List.take_prefix _ _
    have hStart : cut+1 ≤ u.length := by have h := hPref.length_le; rw [hLen] at h; omega
    have hkLen : u.length = cut+1+k := (Nat.add_sub_of_le hStart).symm
    have hk : k ≤ total := by
      have h := List.length_take_le endDecoration τ
      change u.length ≤ endDecoration at h
      rw [hDecoration] at h
      unfold k
      omega
    have hFrontU : (front.output (front.view x tape (u.take cut))).isSome = true := by
      have hTakeFront : (u.take tr.length).take cut = u.take cut := by
        rw [List.take_take,Nat.min_eq_left (by rw [hLen]; unfold endFour; omega)]
      rw [← hTakeFront,hTakeTr]
      exact hFront
    have hContextU := hContext u hPref
    have hGood := R.literalPrefix_output_of_isSome hCB hState hRoute lam C tape u hClock hContextU hAccepted
    have hAll := (R.literalPrefix_original hCB hState hRoute lam C tape u k hkLen hk hClock hFrontU hContextU).1.mp hGood
    exfalso
    apply hReject
    intro r
    have hLocal : r.val < k := by
      have hu := hPref.length_le
      rw [hLen,hkLen] at hu
      change cut+1+rounds jobs d ≤ cut+1+k at hu
      exact r.isLt.trans_le (Nat.le_of_add_le_add_left hu)
    have hAt : front.rounds x+1+r.val < (u.take tr.length).length := by
      rw [hTakeTr,hLen]
      exact Nat.add_lt_add_left r.isLt (cut+1)
    have h := hAll ⟨r.val,hLocal⟩
    rw [← R.literalVerdicts_take (Vfy := beforeCCZ) x u r.val tr.length r.isLt hAt,hTakeTr] at h
    simpa only [literalVerdicts,hCap] using h

end QSampVerif.HNTest.NativeMeasurement.FourRosterReplay

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolFourOriginalGraphColumns


set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 11000

namespace QSampVerif.HNTest.NativeMeasurement.FourRosterReplay

open QAlgorithms QAlgorithms.Complexity HonestSourceEval Distillation TrapCode PauliBinary
open FourOriginalClearFrontier
open scoped Classical Matrix

noncomputable section

private abbrev cvqcPrivate6_FourJobs (jobs : List PreparationTreeKind) := Fin (fourPreparationJobIndices jobs).length
private abbrev cvqcPrivate6_Word (n : ℕ) := Fin n → ZMod 2

variable {v d bits base ambient sourceRounds gates reports : ℕ}
    {π : Equiv.Perm (Fin (3*7^v))} {jobs : List PreparationTreeKind} {tapes keys : List Str}
    (R : FourRosterReplay v d bits base ambient sourceRounds gates reports π jobs tapes keys)

/-- The ideal graph columns and any coherent exceptional columns give
the supported clean frontier for every original Four job. All three
normalization and support conditions use the same authenticated roster. -/
theorem originalRosterInitialClear_of_graphColumns
    (columns : ∀ j : Fin jobs.length, Fin (jobs[j].realCopies d) → cvqcPrivate6_Word (jobs[j].resourceRows v) → ℂ)
    (fault : cvqcPrivate6_FourJobs jobs → Fin (4^d) → Bool) :
    let width := originalRosterWidth jobs v
    let job := originalRosterJobIndex jobs
    let leaf (i : cvqcPrivate6_FourJobs jobs) := finCongr ((jobs[job i].realCopies_of_four d (originalRosterJobIndex_four i)).symm)
    let pattern (i : cvqcPrivate6_FourJobs jobs) := jobs[job i].distillationOrientation v
    (∀ i l, fault i l = false → ∃ c : ℂ,
      columns (job i) (leaf i l) = c • jobs[job i].plainResourceColumn v (R.originalJobSecret (job i)) π) →
    ∃ (V : ∀ i, AddSubgroup (cvqcPrivate6_Word (width i))) (s : cvqcPrivate6_FourJobs jobs → ℂ)
      (F : FourOriginalRosterClear d width pattern V s 0),
      (∀ i, s i ≠ 0) ∧
      (∀ i, vectorWeight (mixedSingleWalsh (publicFrameSplit (pattern i)) (cssAmplitudes (V i) (s i))) = 1) ∧
      (∀ i (r : Fin 3 → cvqcPrivate6_Word (width i)),
        preparationDistillationDecodedChecks jobs[job i] (R.originalJobSecret (job i)) (PreparationTreeKind.reportPerm v π) r ↔
          supportedCSSReport (V i) r) ∧
      (∀ i, (F i).SupportBound (fault i)) ∧
      (∀ i l, (F i).columns l = columns (job i) (leaf i l.val)) ∧
      (∀ i, mixedSingleWalsh (publicFrameSplit (pattern i))
        (jobs[job i].plainResourceColumn v (R.originalJobSecret (job i)) π) = cssAmplitudes (V i) (s i)) ∧
      (∀ i l, (F i).bad l = fault i l.val) := by
  intro width job leaf pattern hClean
  obtain ⟨V,s,hScale,hUnit,hCSS⟩ := R.originalRosterCSS_normalized
  let F : FourOriginalRosterClear d width pattern V s 0 := fun i =>
    { columns := fun l => columns (job i) (leaf i l.val)
      bad := fun l => fault i l.val
      clean := by
        intro l hl
        obtain ⟨c,hColumn⟩ := hClean i l.val hl
        let ideal : cvqcPrivate6_Word (jobs[job i].resourceRows v) → ℂ :=
          jobs[job i].plainResourceColumn v (R.originalJobSecret (job i)) π
        let E := publicFrameSplit (pattern i)
        have hWalsh : mixedSingleWalsh E ideal = cssAmplitudes (V i) (s i) := (hCSS i).1
        refine ⟨c,?_⟩
        exact (congrArg (mixedSingleWalsh E) hColumn).trans ((mixedSingleWalsh_smul E c ideal).trans
          ((congrArg (fun u : cvqcPrivate6_Word (jobs[job i].resourceRows v) → ℂ => c • u) hWalsh).trans
            (funext fun x => mul_comm c (cssAmplitudes (V i) (s i) x)))) }
  refine ⟨V,s,F,hScale,hUnit,fun i => (hCSS i).2,?_,fun _ _ => rfl,fun i => (hCSS i).1,fun _ _ => rfl⟩
  intro i l hl
  have hZero : fourOriginalRosterProgress d 0 i = 0 := by simp [fourOriginalRosterProgress]
  have hHeight : fourOriginalLeafHeight ((fourTreeNodeOrder d).take (fourOriginalRosterProgress d 0 i)) l.val = 0 := by
    simp only [hZero,List.take_zero,fourOriginalLeafHeight,List.foldl_nil]
  rw [hHeight]
  change 1 ≤ (originalFourIntervalFaults (fault i) l.val.val 0).card
  exact Finset.card_pos.mpr ⟨l.val,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hl,le_rfl,by simp⟩⟩

end

end QSampVerif.HNTest.NativeMeasurement.FourRosterReplay

end


