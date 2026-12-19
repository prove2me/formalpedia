-- Prove2me | Definitions.hex_cb.hex_fd.Def_CVQC_Authentication_f32d006b1a
-- name    : CVQC_Authentication_f32d006b1a
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T18:59:32.543995+00:00
-- url     : https://prove2.me/theorems/cbfdb495-8cdb-5eb8-91f9-bd7cc743359b
-- title:
--   Packet Pauli Path History
-- statement:
--   - **Packet Pauli Path History.** The original prover clock, including its unique empty-response type where the prover has no step.
--
--   The corresponding formal source files are [Lem_QSampVerif_NativePacketPauliPathHistory](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativePacketPauliPathHistory.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativePacketPauliPathHistory.lean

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

import Definitions.hex_41.hex_8f.Def_CVQC_Authentication_b07e5253ce
import Definitions.hex_86.hex_3d.Def_CVQC_QuantumCircuits_24f3c66b91
import Definitions.hex_f5.hex_cf.Def_CVQC_QuantumCircuits_0911e200bc



set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity CCZInjection
open scoped Matrix

private abbrev Label (m : ℕ → ℕ) (k : ℕ) := NativeMeasuredWord (m k) × NativeMeasuredWord (m k)

/-- The original prover clock, including its unique empty-response type
where the prover has no step. -/
def nativePacketProverStep (P : Prover) (k : ℕ) : RoundStep P.n :=
  P.steps[k]?.getD ⟨[],[],[]⟩

private def nativePacketOutcomeEquiv {n : ℕ} :
    (s : Option (RoundStep n)) → Outcome s ≃ Qubits (s.getD ⟨[],[],[]⟩).outW.length
  | some _ => Equiv.refl _
  | none => ⟨fun _ i => i.elim0,fun _ => (),fun _ => rfl,fun _ => funext fun i => i.elim0⟩

private theorem nativePacketOutcomeEquiv_reply {n : ℕ} (s : Option (RoundStep n)) (a : Outcome s) :
    List.ofFn (nativePacketOutcomeEquiv s a) = reply s a := by
  cases s <;> rfl

private def emptyTableEquiv (α : Fin 0 → Type) : Unit ≃ (∀ i, α i) :=
  ⟨fun _ i => i.elim0,fun _ => (),fun _ => rfl,fun _ => funext fun i => i.elim0⟩

/-- The complete original outcome path as a chronological table of
native raw replies, with the unique empty word at missing rounds. -/
def nativePacketProverPathArray (P : Prover) :
    (start h : ℕ) → Path P start h ≃ (∀ i : Fin h, Qubits (nativePacketProverStep P (start+i.val)).outW.length)
  | _,0 => emptyTableEquiv _
  | start,h+1 =>
    let α (k : ℕ) := Qubits (nativePacketProverStep P k).outW.length
    let E := Equiv.piCongrRight fun i : Fin h =>
      Equiv.cast (congrArg α (show start+1+i.val = start+i.succ.val by simp only [Fin.val_succ]; omega))
    ((nativePacketOutcomeEquiv P.steps[start]?).prodCongr ((nativePacketProverPathArray P (start+1) h).trans E)).trans
      (Fin.consEquiv fun i : Fin (h+1) => α (start+i.val))

private def nativePacketPauliHistoryArray {n : ℕ} (m : ℕ → ℕ) (step : ℕ → RoundStep n) :
    (h : ℕ) → NativePacketPauliHistory m step h ≃ (∀ i : Fin h, Qubits (step i.val).outW.length × Label m i.val)
  | 0 => emptyTableEquiv _
  | h+1 =>
    ((nativePacketPauliHistoryArray m step h).prodCongr (Equiv.refl _)).trans
      ((Equiv.prodComm _ _).trans (Fin.snocEquiv fun i : Fin (h+1) => Qubits (step i.val).outW.length × Label m i.val))

private def pairingTables {ι : Type} (A B : ι → Type) :
    ((∀ i, A i) × (∀ i, B i)) ≃ (∀ i, A i × B i) where
  toFun f i := (f.1 i,f.2 i)
  invFun f := (fun i => (f i).1,fun i => (f i).2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Reindex one literal prover path and its measured Pauli label tape
as one chronological reference-budget history. All full raw replies are
retained, including their unselected bits. -/
def nativePacketProverPauliPathEquiv (P : Prover) (m : ℕ → ℕ) (start h : ℕ) :
    (Path P start h × FutureUseMasks m 0 h) ≃
      NativePacketPauliHistory m (fun k => nativePacketProverStep P (start+k)) h :=
  let step (k : ℕ) := nativePacketProverStep P (start+k)
  let pad := (futureUseMasksEquiv m 0 h).symm.trans (Equiv.piCongrRight fun i : Fin h =>
    Equiv.cast (congrArg (Label m) (Nat.zero_add i.val)))
  ((nativePacketProverPathArray P start h).prodCongr pad).trans
    ((pairingTables (fun i : Fin h => Qubits (step i.val).outW.length) (fun i : Fin h => Label m i.val)).trans
      (nativePacketPauliHistoryArray m step h).symm)

/-- This reindexing keeps the full original raw reply in every row. -/
theorem nativePacketProverPathArray_replies (P : Prover) (start h : ℕ) (a : Path P start h)
    (next : Transcript → Str) (initial : Transcript) :
    (adaptiveRecords P next start h a initial).map (fun r => r.2.2) =
      List.ofFn (fun i => List.ofFn (nativePacketProverPathArray P start h a i)) := by
  induction h generalizing start initial with
  | zero => rfl
  | succ h ih =>
    obtain ⟨head,tail⟩ := a
    let drop := initial ++ [(next initial,reply P.steps[start]? head)]
    rw [adaptiveRecords,List.map_cons,ih (start+1) tail drop,List.ofFn_succ]
    apply congrArg₂ List.cons
    · exact (nativePacketOutcomeEquiv_reply P.steps[start]? head).symm
    · apply congrArg List.ofFn
      funext i
      have e : start+1+i.val = start+i.succ.val := by simp only [Fin.val_succ]; omega
      change List.ofFn (nativePacketProverPathArray P (start+1) h tail i) =
        List.ofFn ((Equiv.cast (congrArg (fun k => Qubits (nativePacketProverStep P k).outW.length) e))
          (nativePacketProverPathArray P (start+1) h tail i))
      have hCast {k j : ℕ} (e : k = j) (word : Qubits (nativePacketProverStep P k).outW.length) :
          List.ofFn word = List.ofFn ((Equiv.cast (congrArg (fun k => Qubits (nativePacketProverStep P k).outW.length) e)) word) := by
        cases e
        rfl
      exact hCast e _

private theorem nativePacketPauliTranscript_eq_foldl {n : ℕ} (m : ℕ → ℕ) (step : ℕ → RoundStep n)
    (next : Transcript → Str) (initial : Transcript) (h : ℕ) (q : NativePacketPauliHistory m step h) :
    nativePacketPauliTranscript m step next initial h q =
      (List.ofFn (fun i => List.ofFn (nativePacketPauliHistoryArray m step h q i).1)).foldl
        (fun tr raw => tr ++ [(next tr,raw)]) initial := by
  induction h with
  | zero => rfl
  | succ h ih =>
    obtain ⟨prev,raw,label⟩ := q
    rw [nativePacketPauliTranscript,ih prev]
    have hAt : nativePacketPauliHistoryArray m step (h+1) (prev,raw,label) =
        Fin.snoc (nativePacketPauliHistoryArray m step h prev) (raw,label) := rfl
    rw [hAt,List.ofFn_succ_last,List.foldl_append,List.foldl_cons,List.foldl_nil]
    simp only [Fin.snoc_castSucc,Fin.snoc_last]

/-- Append the original raw replies using the same adaptive callback
to obtain the original complete transcript. -/
theorem adaptiveRecords_replies_foldl (P : Prover) (next : Transcript → Str)
    (start h : ℕ) (a : Path P start h) (initial : Transcript) :
    ((adaptiveRecords P next start h a initial).map (fun r => r.2.2)).foldl
      (fun tr raw => tr ++ [(next tr,raw)]) initial = initial ++ (adaptiveRecords P next start h a initial).map Prod.snd := by
  induction h generalizing start initial with
  | zero => simp [adaptiveRecords]
  | succ h ih =>
    obtain ⟨head,tail⟩ := a
    rw [adaptiveRecords,List.map_cons,List.map_cons,List.foldl_cons,ih]
    rw [List.append_assoc,List.singleton_append]

/-- The reference-budget history recovers the literal adaptive original
transcript, with no dependence on its internal Pauli labels. -/
theorem nativePacketProverPauliPathEquiv_transcript (P : Prover) (m : ℕ → ℕ) (start h : ℕ)
    (next : Transcript → Str) (initial : Transcript) (a : Path P start h) (q : FutureUseMasks m 0 h) :
    let step (k : ℕ) := nativePacketProverStep P (start+k)
    nativePacketPauliTranscript m step next initial h (nativePacketProverPauliPathEquiv P m start h (a,q)) =
      initial ++ (adaptiveRecords P next start h a initial).map Prod.snd := by
  intro step
  rw [nativePacketPauliTranscript_eq_foldl,← adaptiveRecords_replies_foldl P next start h a initial,
    nativePacketProverPathArray_replies]
  have hArray : nativePacketPauliHistoryArray m step h (nativePacketProverPauliPathEquiv P m start h (a,q)) = _ :=
    (nativePacketPauliHistoryArray m step h).apply_symm_apply _
  rw [hArray]
  rfl

/-- The chronological prefix keeps the original raw replies and Pauli labels. -/
def nativePacketHistoryPrefix {n : ℕ} (m : ℕ → ℕ) (step : ℕ → RoundStep n)
    {total : ℕ} (H : NativePacketPauliHistory m step total) (k : ℕ) (hk : k ≤ total) :
    NativePacketPauliHistory m step k :=
  (nativePacketPauliHistoryArray m step k).symm fun i => nativePacketPauliHistoryArray m step total H (i.castLE hk)

private theorem nativePacketHistoryPrefix_succ {n : ℕ} (m : ℕ → ℕ) (step : ℕ → RoundStep n)
    {total k : ℕ} (H : NativePacketPauliHistory m step total) (hk : k < total) :
    nativePacketHistoryPrefix m step H (k+1) hk =
      (nativePacketHistoryPrefix m step H k hk.le,nativePacketPauliHistoryArray m step total H ⟨k,hk⟩) := by
  let E := nativePacketPauliHistoryArray m step (k+1)
  apply E.injective
  have hEnd : E (nativePacketHistoryPrefix m step H (k+1) hk) =
      fun i : Fin (k+1) => nativePacketPauliHistoryArray m step total H (i.castLE hk) := E.apply_symm_apply _
  have hBefore : nativePacketPauliHistoryArray m step k (nativePacketHistoryPrefix m step H k hk.le) =
      fun i : Fin k => nativePacketPauliHistoryArray m step total H (i.castLE hk.le) := (nativePacketPauliHistoryArray m step k).apply_symm_apply _
  rw [hEnd]
  change (fun i => _) = Fin.snoc (α := fun i : Fin (k+1) => Qubits (step i.val).outW.length × Label m i.val)
    (nativePacketPauliHistoryArray m step k (nativePacketHistoryPrefix m step H k hk.le))
    (nativePacketPauliHistoryArray m step total H ⟨k,hk⟩)
  rw [hBefore]
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [Fin.snoc_last]
    rfl
  · rw [Fin.snoc_castSucc]
    rfl

/-- Read the literal complete reply and private Pauli label of a history
at one native cut. The empty fallback is only used outside the history. -/
def nativePacketHistoryCut {n : ℕ} (m : ℕ → ℕ) (step : ℕ → RoundStep n)
    {total : ℕ} (H : NativePacketPauliHistory m step total) (k : ℕ) :
    Qubits (step k).outW.length × Label m k :=
  if hk : k < total then nativePacketPauliHistoryArray m step total H ⟨k,hk⟩ else (fun _ => false,(0,0))

/-- Appending a native response extends its cut table with precisely
the new physical report and label. -/
theorem nativePacketHistoryCut_snoc {n : ℕ} (m : ℕ → ℕ) (step : ℕ → RoundStep n)
    {h : ℕ} (prev : NativePacketPauliHistory m step h)
    (raw : Qubits (step h).outW.length) (q : Label m h) (i : Fin (h+1)) :
    nativePacketHistoryCut m step (total := h+1) (prev,raw,q) i.val =
      Fin.snoc (α := fun j : Fin (h+1) => Qubits (step j.val).outW.length × Label m j.val)
        (fun j : Fin h => nativePacketHistoryCut m step prev j.val) (raw,q) i := by
  rw [nativePacketHistoryCut,dif_pos i.isLt]
  have hBefore : (fun j : Fin h => nativePacketHistoryCut m step prev j.val) =
      nativePacketPauliHistoryArray m step h prev := by
    funext j
    exact dif_pos j.isLt
  rw [hBefore]
  rfl

/-- The native history reindex preserves the original Fourier label
at every valid cut, including the width transport from the zero clock. -/
theorem nativePacketProverPauliPathEquiv_label (P : Prover) (m : ℕ → ℕ) (start h : ℕ)
    (a : Path P start h) (q : FutureUseMasks m 0 h) (i : Fin h) :
    let step (j : ℕ) := nativePacketProverStep P (start+j)
    (nativePacketHistoryCut m step (nativePacketProverPauliPathEquiv P m start h (a,q)) i.val).2 =
      Equiv.cast (congrArg (Label m) (Nat.zero_add i.val)) ((futureUseMasksEquiv m 0 h).symm q i) := by
  intro step
  rw [nativePacketHistoryCut,dif_pos i.isLt]
  have hArray : nativePacketPauliHistoryArray m step h (nativePacketProverPauliPathEquiv P m start h (a,q)) = _ :=
    (nativePacketPauliHistoryArray m step h).apply_symm_apply _
  rw [hArray]
  rfl

/-- The complete native adaptive history retains exactly its original
chronological Fourier tape. -/
theorem nativePacketProverPauliPathEquiv_masks (P : Prover) (m : ℕ → ℕ) (start h : ℕ)
    (a : Path P start h) (q : FutureUseMasks m 0 h) :
    let step (j : ℕ) := nativePacketProverStep P (start+j)
    let H := nativePacketProverPauliPathEquiv P m start h (a,q)
    futureUseMasksEquiv m 0 h (fun j => (nativePacketHistoryCut m step H (0+j.val)).2) = q := by
  intro step H
  apply (futureUseMasksEquiv m 0 h).symm.injective
  rw [Equiv.symm_apply_apply]
  funext j
  let E := Equiv.cast (congrArg (Label m) (Nat.zero_add j.val))
  apply E.injective
  have castLabel (x : ∀ k, Label m k) {a b : ℕ} (e : a = b) :
      (Equiv.cast (congrArg (Label m) e)) (x a) = x b := by
    cases e
    rfl
  exact (castLabel (fun k => (nativePacketHistoryCut m step H k).2) (Nat.zero_add j.val)).trans
    (nativePacketProverPauliPathEquiv_label P m start h a q j)

private theorem nativePacketHistoryPrefix_self {n : ℕ} (m : ℕ → ℕ) (step : ℕ → RoundStep n)
    (total : ℕ) (H : NativePacketPauliHistory m step total) : nativePacketHistoryPrefix m step H total le_rfl = H :=
  (nativePacketPauliHistoryArray m step total).symm_apply_apply H

private theorem adaptiveRecords_take_replies_foldl (P : Prover) (next : Transcript → Str)
    (start h : ℕ) (a : Path P start h) (initial : Transcript) (k : ℕ) :
    (((adaptiveRecords P next start h a initial).take k).map (fun r => r.2.2)).foldl
      (fun tr raw => tr ++ [(next tr,raw)]) initial =
      initial ++ ((adaptiveRecords P next start h a initial).take k).map Prod.snd := by
  induction h generalizing start initial k with
  | zero => simp [adaptiveRecords]
  | succ h ih =>
    cases k with
    | zero => simp
    | succ k =>
      obtain ⟨head,tail⟩ := a
      rw [adaptiveRecords,List.take_succ_cons,List.map_cons,List.map_cons,List.foldl_cons,ih]
      rw [List.append_assoc,List.singleton_append]

private theorem nativePacketProverPauliPathEquiv_array_replies (P : Prover) (m : ℕ → ℕ) (start h : ℕ)
    (next : Transcript → Str) (initial : Transcript) (a : Path P start h) (q : FutureUseMasks m 0 h) :
    let step (k : ℕ) := nativePacketProverStep P (start+k)
    let H := nativePacketProverPauliPathEquiv P m start h (a,q)
    List.ofFn (fun i => List.ofFn (nativePacketPauliHistoryArray m step h H i).1) =
      (adaptiveRecords P next start h a initial).map (fun r => r.2.2) := by
  intro step H
  rw [nativePacketProverPathArray_replies]
  have hArray : nativePacketPauliHistoryArray m step h H = _ :=
    (nativePacketPauliHistoryArray m step h).apply_symm_apply _
  rw [hArray]
  rfl

/-- Every prefix of the Pauli history sees exactly the same public
verifier announcements and full prover replies as the original record. -/
theorem nativePacketProverPauliPathEquiv_prefix (P : Prover) (m : ℕ → ℕ) (start h : ℕ)
    (next : Transcript → Str) (initial : Transcript) (a : Path P start h) (q : FutureUseMasks m 0 h)
    (k : ℕ) (hk : k ≤ h) :
    let step (j : ℕ) := nativePacketProverStep P (start+j)
    let H := nativePacketProverPauliPathEquiv P m start h (a,q)
    nativePacketPauliTranscript m step next initial k (nativePacketHistoryPrefix m step H k hk) =
      initial ++ ((adaptiveRecords P next start h a initial).take k).map Prod.snd := by
  intro step H
  rw [nativePacketPauliTranscript_eq_foldl,← adaptiveRecords_take_replies_foldl]
  have hArray : nativePacketPauliHistoryArray m step k (nativePacketHistoryPrefix m step H k hk) =
      fun i : Fin k => nativePacketPauliHistoryArray m step h H (i.castLE hk) :=
    (nativePacketPauliHistoryArray m step k).apply_symm_apply _
  rw [hArray,List.map_take,← nativePacketProverPauliPathEquiv_array_replies _ m _ _ _ _ _ q]
  apply congrArg (fun raws : List (List Bool) => raws.foldl (fun tr raw => tr ++ [(next tr,raw)]) initial)
  apply List.ext_getElem
  · simp only [List.length_ofFn,List.length_take,Nat.min_eq_left hk]
  · intro j hj hj'
    rw [List.getElem_ofFn,List.getElem_take,List.getElem_ofFn]
    rfl

/-- The original announcements and replies of a single chronological
history, with its strict acceptance fibers attached only on the clear side. -/
noncomputable def nativePacketHistoryReadPath {n : ℕ} (m : ℕ → ℕ) (step : ℕ → RoundStep n)
    (next : Transcript → Str) (initial : Transcript) {total : ℕ} (H : NativePacketPauliHistory m step total)
    (select : ∀ k, Transcript → Qubits (step k).outW.length → NativeMeasuredWord (m k))
    (accept : ∀ k, Finset (NativeMeasuredWord (m k))) : NativePacketReadPath n m :=
  let logAt (k : ℕ) := if hk : k ≤ total then
    nativePacketPauliTranscript m step next initial k (nativePacketHistoryPrefix m step H k hk) else initial
  ⟨step,fun k => next (logAt k), fun k => (nativePacketHistoryCut m step H k).1,
    fun k => select k (logAt k),accept⟩

/-- The fixed ciphertext operator attached to an adaptive Pauli history
sees all the fields of the original complete prover path. -/
theorem nativePacketHistoryReadPath_adaptive_records (P : Prover) (m : ℕ → ℕ) (start h : ℕ)
    (next : Transcript → Str) (initial : Transcript) (a : Path P start h) (q : FutureUseMasks m 0 h)
    (hLen : start+h ≤ P.steps.length)
    (select : ∀ k, Transcript → Qubits (nativePacketProverStep P (start+k)).outW.length → NativeMeasuredWord (m k))
    (accept : ∀ k, Finset (NativeMeasuredWord (m k))) :
    let step (k : ℕ) := nativePacketProverStep P (start+k)
    let H := nativePacketProverPauliPathEquiv P m start h (a,q)
    (nativePacketHistoryReadPath m step next initial H select accept).records 0 h =
      adaptiveRecords P next start h a initial := by
  intro step H
  let original := adaptiveRecords P next start h a initial
  let R := nativePacketHistoryReadPath m step next initial H select accept
  change R.records 0 h = original
  let record (k : ℕ) : RoundRecord P.n := (some (R.step k),R.msg k,List.ofFn (R.raw k))
  rw [R.records_ofFn]
  change List.ofFn (fun i : Fin h => record (0+i.val)) = original
  simp only [Nat.zero_add]
  have hOriginal : original.length = h := adaptiveRecords_length P next start h a initial
  apply List.ext_getElem
  · rw [List.length_ofFn,hOriginal]
  · intro k hRecorded hk
    rw [List.getElem_ofFn]
    let rawRecord := original[k]
    have hk' : k < h := hOriginal ▸ hk
    obtain ⟨hStep,hMsg,_⟩ := adaptiveRecords_at P next start h a initial k rawRecord (List.getElem?_eq_getElem hk)
    have hs : start+k < P.steps.length := by omega
    have hr : some (R.step k) = rawRecord.1 := by
      rw [hStep,List.getElem?_eq_getElem hs]
      simp only [R,nativePacketHistoryReadPath,step,nativePacketProverStep,List.getElem?_eq_getElem hs,Option.getD_some]
    have hm : R.msg k = rawRecord.2.1 := by
      simp only [R,nativePacketHistoryReadPath,dif_pos hk'.le]
      rw [nativePacketProverPauliPathEquiv_prefix,hMsg]
      apply congrArg next
      rw [List.take_append,List.take_of_length_le (by omega : initial.length ≤ initial.length+k),
        Nat.add_sub_cancel_left,List.map_take]
    have hL := nativePacketProverPauliPathEquiv_array_replies P m start h next initial a q
    have hRaw : List.ofFn (R.raw k) = rawRecord.2.2 := by
      have he := congrArg (fun l : List (List Bool) => l[k]?) hL
      rw [List.getElem?_map,List.getElem?_eq_getElem hk,Option.map_some] at he
      rw [List.getElem?_eq_getElem (by simpa only [List.length_ofFn] using hk' : k < (List.ofFn
        (fun i => List.ofFn (nativePacketPauliHistoryArray m step h H i).1)).length),List.getElem_ofFn] at he
      change List.ofFn (nativePacketHistoryCut m step H k).1 = rawRecord.2.2
      have hCut : nativePacketHistoryCut m step H k = nativePacketPauliHistoryArray m step h H ⟨k,hk'⟩ := dif_pos hk'
      rw [hCut]
      exact Option.some.inj he
    exact Prod.ext hr (Prod.ext hm hRaw)

private theorem nativePacketPhysicalReadPathEnd_zero (h : ℕ) : physicalReadPathEnd 0 h = h := by
  rw [physicalReadPathEnd_eq_add,Nat.zero_add]

private theorem nativePacketMatrixCols_atEq {n : ℕ} {C : ℕ → Type}
    (K : ∀ k, Matrix (Qubits n) (C k) ℂ) {r s : ℕ} (e : r = s) :
    K r = (K s).submatrix id (Equiv.cast (congrArg C e)) := by
  cases e
  rfl

/-- The fixed original raw reply/Pauli operator used by the Born
expansion is the exact same ciphertext operator as the adaptive
reference-budget history. Strict outcomes are absent on both sides. -/
theorem nativePacketHistoryReadPath_directOperator {n : ℕ} {C : ℕ → Type}
    [∀ k, Fintype (C k)]
    (m : ℕ → ℕ) (step : ℕ → RoundStep n) (next : Transcript → Str) (initial : Transcript)
    (select : ∀ k, Transcript → Qubits (step k).outW.length → NativeMeasuredWord (m k))
    (accept : ∀ k, Finset (NativeMeasuredWord (m k)))
    (W : ∀ k, Transcript → Matrix (NativeMeasuredWord (m k) × C (k+1)) (C k) ℂ)
    (initialOperator : Matrix (Qubits n) (C 0) ℂ)
    (total : ℕ) (H : NativePacketPauliHistory m step total) :
    let logAt (k : ℕ) := if hk : k ≤ total then
      nativePacketPauliTranscript m step next initial k (nativePacketHistoryPrefix m step H k hk) else initial
    let R := nativePacketHistoryReadPath m step next initial H select accept
    let q (k : ℕ) := (nativePacketHistoryCut m step H k).2
    R.fixedDirectPauliOperator (fun k => W k (logAt k)) 0 total
        (futureUseMasksEquiv m 0 total (fun j => q (0+j.val))) initialOperator =
      (nativePreparedPacketDirectHistoryOperator m step select next initial W initialOperator total H).submatrix id
        (Equiv.cast (congrArg C (nativePacketPhysicalReadPathEnd_zero total))) := by
  intro logAt R q
  let K (k : ℕ) : Matrix (Qubits n) (C k) ℂ := if hk : k ≤ total then
      nativePreparedPacketDirectHistoryOperator m step select next initial W initialOperator k (nativePacketHistoryPrefix m step H k hk)
    else 0
  have hInit : K 0 = initialOperator := by simp only [K,dif_pos (Nat.zero_le _),nativePreparedPacketDirectHistoryOperator]
  have hStep (k : ℕ) (_ : 0 ≤ k) (hk : k < 0+total) : K (k+1) =
      nativePacketResponsePauli (R.step k) (R.select k) (R.msg k) (K k * (W k (logAt k))ᴴ) (R.raw k) (q k) := by
    have ht : k < total := by simpa only [Nat.zero_add] using hk
    simp only [K,dif_pos ht.le,dif_pos (Nat.succ_le_of_lt ht),nativePacketHistoryPrefix_succ _ _ H ht,
      nativePreparedPacketDirectHistoryOperator,R,nativePacketHistoryReadPath,nativePacketHistoryCut,dif_pos ht,logAt,q]
  let operator := R.fixedDirectPauliOperator (fun k => W k (logAt k)) 0 total
    (futureUseMasksEquiv m 0 total (fun j => q (0+j.val)))
  let e := nativePacketPhysicalReadPathEnd_zero total
  calc
    _ = operator (K 0) := congrArg operator hInit.symm
    _ = K (physicalReadPathEnd 0 total) := R.fixedDirectPauliOperator_eq_prefix _ q K 0 total hStep
    _ = (K total).submatrix id (Equiv.cast (congrArg C e)) := nativePacketMatrixCols_atEq K e
    _ = _ := by
      unfold K
      rw [dif_pos (le_refl _),nativePacketHistoryPrefix_self]

/-- The fixed original raw reply/Pauli operator used by the Born
expansion is the exact same ciphertext operator as the adaptive
reference-budget history. Strict outcomes are absent on both sides. -/
theorem nativePacketHistoryReadPath_operator {n : ℕ} {A C : ℕ → Type}
    [∀ k, Fintype (A k)] [∀ k, Fintype (C k)]
    (m : ℕ → ℕ) (step : ℕ → RoundStep n) (next : Transcript → Str) (initial : Transcript)
    (select : ∀ k, Transcript → Qubits (step k).outW.length → NativeMeasuredWord (m k))
    (accept : ∀ k, Finset (NativeMeasuredWord (m k)))
    (physical : ∀ k, Transcript → NativeMeasuredWord (m k) × A k ≃ Qubits n)
    (W : ∀ k, Transcript → Matrix (NativeMeasuredWord (m k) × C (k+1)) (C k) ℂ)
    (initialOperator : Matrix (Qubits n) (C 0) ℂ)
    (total : ℕ) (H : NativePacketPauliHistory m step total) :
    let logAt (k : ℕ) := if hk : k ≤ total then
      nativePacketPauliTranscript m step next initial k (nativePacketHistoryPrefix m step H k hk) else initial
    let R := nativePacketHistoryReadPath m step next initial H select accept
    let q (k : ℕ) := (nativePacketHistoryCut m step H k).2
    R.fixedPauliOperator (fun k => physical k (logAt k)) (fun k => W k (logAt k)) 0 total
        (futureUseMasksEquiv m 0 total (fun j => q (0+j.val))) initialOperator =
      (nativePreparedPacketHistoryOperator m step select next initial physical W initialOperator total H).submatrix id
        (Equiv.cast (congrArg C (nativePacketPhysicalReadPathEnd_zero total))) := by
  intro logAt R q
  let K (k : ℕ) : Matrix (Qubits n) (C k) ℂ := if hk : k ≤ total then
      nativePreparedPacketHistoryOperator m step select next initial physical W initialOperator k (nativePacketHistoryPrefix m step H k hk)
    else 0
  have hInit : K 0 = initialOperator := by simp only [K,dif_pos (Nat.zero_le _),nativePreparedPacketHistoryOperator]
  have hStep (k : ℕ) (_ : 0 ≤ k) (hk : k < 0+total) : K (k+1) =
      nativePreparedPacketPauliBranch (R.step k) (R.select k) (R.msg k) (physical k (logAt k)) (W k (logAt k)) (K k) (R.raw k) (q k) := by
    have ht : k < total := by simpa only [Nat.zero_add] using hk
    simp only [K,dif_pos ht.le,dif_pos (Nat.succ_le_of_lt ht),nativePacketHistoryPrefix_succ _ _ H ht,
      nativePreparedPacketHistoryOperator,R,nativePacketHistoryReadPath,nativePacketHistoryCut,dif_pos ht,logAt,q]
  let operator := R.fixedPauliOperator (fun k => physical k (logAt k)) (fun k => W k (logAt k)) 0 total
    (futureUseMasksEquiv m 0 total (fun j => q (0+j.val)))
  let e := nativePacketPhysicalReadPathEnd_zero total
  calc
    _ = operator (K 0) := congrArg operator hInit.symm
    _ = K (physicalReadPathEnd 0 total) := R.fixedPauliOperator_eq_prefix _ _ q K 0 total hStep
    _ = (K total).submatrix id (Equiv.cast (congrArg C e)) := nativePacketMatrixCols_atEq K e
    _ = _ := by
      unfold K
      rw [dif_pos (le_refl _),nativePacketHistoryPrefix_self]

end QSampVerif.NativeFixedTranscript


