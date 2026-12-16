-- Prove2me | Definitions.hex_d8.hex_a0.Def_CVQC_Protocol_8de5c8fc2b
-- name    : CVQC_Protocol_8de5c8fc2b
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-16T21:38:25.509197+00:00
-- url     : https://prove2.me/theorems/d8a0e986-f7d0-564e-a136-dc5a11d6c6a8
-- title:
--   Verifier transcripts, first reports, and clipped replies
-- statement:
--   - **Verifier First Report.** Decode only the ciphertext prefix of the first measured report. On a short adversarial report all available bits are passed to the original decryption.
--   - **Verifier Transcript.** Access a reply in the published verifier view using one polynomial-time program for every transcript length. The returned data has the verifier's prescribed truncation.
--   - **Verifier Prefix View.** Keep the first requested fields of a framed tuple.
--   - **Verifier Clipped Reply.** The suffix verifier reads the prover's actual message at a specified round, with exactly the clipping applied by the original verifier view.
--
--   The corresponding formal source files are [Lem_QSampVerif_VerifierFirstReport](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_VerifierFirstReport.lean), [Lem_QSampVerif_VerifierTranscript](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_VerifierTranscript.lean), [Lem_QSampVerif_VerifierPrefixView](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_VerifierPrefixView.lean), [Lem_QSampVerif_VerifierClippedReply](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_VerifierClippedReply.lean), [Lem_QSampVerif_VerifierMonitoredSuffix](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_VerifierMonitoredSuffix.lean), [Lem_QSampVerif_VerifierPreparationHandoff](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_VerifierPreparationHandoff.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_VerifierFirstReport.lean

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

import Definitions.hex_26.hex_4d.Def_CVQC_StatePreparation_20e234b2c0
import Definitions.hex_60.hex_31.Def_CVQC_QuantumCircuits_0d10a08110
import Definitions.hex_03.hex_39.Def_QSampVerif_ClassicalVerifier
import Definitions.hex_63.hex_59.Def_CVQC_QuantumCircuits_0e8aa9c30b
import Definitions.hex_49.hex_0a.Def_CVQC_Compiler_26311c596a
import Definitions.hex_f6.hex_74.Def_CVQC_QuantumCircuits_f53b2eb1b3
import Definitions.hex_62.hex_17.Def_CVQC_QuantumCircuits_6d59aec5c0
import Definitions.hex_62.hex_9b.Def_CVQC_UnaryLength


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_VerifierFirstReport


set_option autoImplicit false

namespace QSampVerif.HonestSourceEval

open QAlgorithms.Complexity UnaryTupleArithmetic

/-- Decode only the ciphertext prefix of the first measured report. On a short
adversarial report all available bits are passed to the original decryption. -/
def firstCiphertext (S : QFHEScheme) (ek code ct raw : Str) : Str :=
  raw.take (S.eval ek code ct).outW.length

def decodeFirstReport (S : QFHEScheme) (sk ek code ct raw : Str) : Str :=
  S.dec sk (firstCiphertext S ek code ct raw)

theorem firstCiphertext_short (S : QFHEScheme) (ek code ct raw : Str)
    (h : raw.length ≤ (S.eval ek code ct).outW.length) :
    firstCiphertext S ek code ct raw = raw :=
  List.take_of_length_le h

theorem firstCiphertext_length (S : QFHEScheme) (ek code ct raw : Str) :
    (firstCiphertext S ek code ct raw).length = min (S.eval ek code ct).outW.length raw.length := by
  simp [firstCiphertext]

theorem firstCiphertext_range (S : QFHEScheme) (ek code ct word : Str) :
    (∃ raw, firstCiphertext S ek code ct raw = word) ↔ word.length ≤ (S.eval ek code ct).outW.length := by
  constructor
  · rintro ⟨raw, rfl⟩
    rw [firstCiphertext_length]
    exact Nat.min_le_left _ _
  · intro h
    exact ⟨word, firstCiphertext_short S ek code ct word h⟩

theorem decodeFirstReport_honest (S : QFHEScheme) (sk ek code ct : Str) (reports : ℕ)
    (h : (S.eval ek code ct).outW.length ≤ reports) (p : Fin (S.eval ek code ct).N → Bool) :
    decodeFirstReport S sk ek code ct
      (List.ofFn (fun i : Fin reports => ((S.eval ek code ct).outW[i.val]?.map p).getD false)) =
      S.dec sk ((S.eval ek code ct).outW.map p) := by
  unfold decodeFirstReport firstCiphertext
  rw [take_report _ reports h]

private def cvqcPrivate1_readField : Str → Str × Str
  | true :: bit :: rest => let p := cvqcPrivate1_readField rest; (bit :: p.1, p.2)
  | false :: rest => ([], rest)
  | _ => ([], [])

private theorem cvqcPrivate1_readField_selfDelim (s tail : Str) : cvqcPrivate1_readField (selfDelim s ++ tail) = (s, tail) := by
  induction s with
  | nil => rfl
  | cons b s ih =>
    change (b :: (cvqcPrivate1_readField (selfDelim s ++ tail)).1, (cvqcPrivate1_readField (selfDelim s ++ tail)).2) = _
    rw [ih]

/-- Read the ciphertext field of the first message the verifier itself sent. -/
def packetCiphertext (msg : Str) : Str := (cvqcPrivate1_readField (cvqcPrivate1_readField msg).2).1

/-- Read the evaluation key alongside that ciphertext. -/
def packetEvaluationKey (msg : Str) : Str := (cvqcPrivate1_readField msg).1

@[simp] theorem packetCiphertext_tup (ek ct : Str) : packetCiphertext (tup [ek, ct]) = ct := by
  change (cvqcPrivate1_readField (cvqcPrivate1_readField (selfDelim ek ++ (selfDelim ct ++ []))).2).1 = ct
  rw [cvqcPrivate1_readField_selfDelim, cvqcPrivate1_readField_selfDelim]

@[simp] theorem packetEvaluationKey_tup (ek ct : Str) : packetEvaluationKey (tup [ek, ct]) = ek := by
  change (cvqcPrivate1_readField (selfDelim ek ++ (selfDelim ct ++ []))).1 = ek
  rw [cvqcPrivate1_readField_selfDelim]

/-- A transcript-based verifier can recover its own ciphertext from the first
message and then apply the same total report decoder. -/
def decodeFirstReply (S : QFHEScheme) (sk code msg raw : Str) : Str :=
  decodeFirstReport S sk (packetEvaluationKey msg) code (packetCiphertext msg) raw

@[simp] theorem decodeFirstReply_tup (S : QFHEScheme) (sk ek code ct raw : Str) :
    decodeFirstReply S sk code (tup [ek, ct]) raw = decodeFirstReport S sk ek code ct raw := by
  simp [decodeFirstReply]

/-- Fix the evaluated circuit across both uses of the first response. -/
def sourceFirstDecoder (code : Str) (S : QFHEScheme) (sk _plaintext msg raw : Str) : Str :=
  decodeFirstReply S sk code msg raw



/-- A unary length and an arbitrary payload suffice to return its prefix in
polynomial time, including when the payload is shorter than requested. -/
theorem takePrefix_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ n (raw : Str), f (tup [unary n, raw]) = raw.take n := by
  choose field hField hF using (fun i : Fin 2 => tupField_polytime i)
  obtain ⟨select, hSelect, hs⟩ := TranscriptFieldSelector.extractFieldWithIndex_polytime
  let close := TicketWordAssembly.affineField 1 0
  have hClose : PolyTimeComputable close := TicketWordAssembly.affineField_polytime 1 0
  let row := fun w => select (close (field 1 w) ++ field 0 w)
  have hRow : PolyTimeComputable row := hSelect.comp ((hClose.comp (hField 1)).append (hField 0))
  obtain ⟨emit, hEmit, he⟩ := NativeTemplateStream.indexedRows_polytime hRow
  obtain ⟨clip, hClip, hc⟩ := min (argument (0 : Fin 2)) (argument 1)
  let pack := StringTransducers.rewriteBits [] [] (fun b => selfDelim [b])
  have hPack : PolyTimeComputable pack := StringTransducers.rewriteBits_polytime ..
  let len := fun w => unary (field 1 w).length
  have hL : PolyTimeComputable len := unaryLength_polytime.comp (hField 1)
  let capped := fun w => clip (tup [field 0 w, len w])
  have hCapped : PolyTimeComputable capped := hClip.comp ((hField 0).tup2 hL)
  refine ⟨fun w => emit (tup [pack (field 1 w), capped w]),
    hEmit.comp ((hPack.comp (hField 1)).tup2 hCapped), ?_⟩
  intro n raw
  let w := tup [unary n, raw]
  have hw : w = tup (List.ofFn (![unary n, raw] : Fin 2 → Str)) := rfl
  have hn : field 0 w = unary n := by rw [hw, hF]; rfl
  have hp : field 1 w = raw := by rw [hw, hF]; rfl
  have hClipped : capped w = unary (Min.min n raw.length) := by
    change clip (tup [field 0 w, unary (field 1 w).length]) = _
    rw [hn, hp]
    exact hc ![n, raw.length]
  have hPacked : pack raw = tup (raw.map fun b => [b]) := by
    simp [pack, StringTransducers.rewriteBits, tup, List.flatMap_map]
  change emit (tup [pack (field 1 w), capped w]) = _
  rw [hp, hClipped, hPacked, he]
  let bits := raw.map fun b => [b]
  have hRowSpec (i : ℕ) (hi : i < raw.length) : row (tup [tup bits, unary i]) = [raw[i]] := by
    let v := tup [tup bits, unary i]
    have hv : v = tup (List.ofFn (![tup bits, unary i] : Fin 2 → Str)) := rfl
    have hIdx : close (field 1 v) = encNat i := by rw [hv, hF]; simp [close, TicketWordAssembly.affineField_spec]
    have hStr : field 0 v = tup bits := by rw [hv, hF]; rfl
    change select (close (field 1 v) ++ field 0 v) = _
    rw [hIdx, hStr]
    have hi' : i < bits.length := by simpa [bits] using hi
    have hLen : (bits.take i).length = i := by simp [Nat.min_eq_left hi'.le]
    have hSplit : bits = bits.take i ++ bits[i] :: bits.drop (i + 1) := by
      rw [← List.drop_eq_getElem_cons hi', List.take_append_drop]
    conv_lhs => rw [hSplit]
    have hSpec := hs (bits.take i) bits[i] (tup (bits.drop (i + 1)))
    rw [hLen, List.append_assoc] at hSpec
    simpa only [tup, List.flatMap_append, List.flatMap_cons, bits, List.getElem_map] using hSpec
  have hLoop := List.flatMap_congr (l := List.range (Min.min n raw.length))
    (f := fun i => row (tup [tup bits, unary i])) (g := fun i => [raw.getD i false]) (by
      intro i hi
      have hLt := (List.mem_range.mp hi).trans_le (Nat.min_le_right n raw.length)
      rw [hRowSpec i hLt, List.getD_eq_getElem _ _ hLt])
  change (List.range (Min.min n raw.length)).flatMap (fun i => row (tup [tup bits, unary i])) = _
  rw [hLoop]
  have hMap : (List.range (Min.min n raw.length)).flatMap (fun i => [raw.getD i false]) =
      (List.range (Min.min n raw.length)).map (fun i => raw.getD i false) := by
    simpa only [List.flatMap_map, Function.comp_apply] using
      List.flatMap_singleton' ((List.range (Min.min n raw.length)).map (fun i => raw.getD i false))
  rw [hMap]
  apply List.ext_getElem
  · simp
  · intro i hi hj
    have hLt : i < raw.length := (by simpa using hj : i < Min.min n raw.length).trans_le (Nat.min_le_right _ _)
    simp only [List.getElem_map, List.getElem_range, List.getElem_take, List.getD_eq_getElem _ _ hLt]

/-- Implement the report length selection from the public Eval encoding and
apply decryption to the prefix. The specification covers every raw reply. -/
theorem decodeFirstReport_polytime {S : QFHEScheme} (hS : S.Efficient) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ sk ek code ct raw,
      f (tup [sk, ek, code, ct, raw]) = decodeFirstReport S sk ek code ct raw := by
  obtain ⟨_, _, _, _, _, _, ⟨eval, hEval, he⟩, ⟨dec, hDec, hd⟩, _⟩ := hS
  choose field hField hF using (fun i : Fin 5 => tupField_polytime i)
  obtain ⟨outputs, hOut, ho⟩ := tupField_polytime (n := 3) 2
  obtain ⟨count, hCount, hc⟩ := NativeProgramEncoding.count_rows_polytime
  obtain ⟨take, hTake, ht⟩ := takePrefix_polytime
  let evalArgs := fun w => tup [field 1 w, field 2 w, field 3 w]
  have hEvalArgs : PolyTimeComputable evalArgs := by
    apply tuple_polytime [field 1, field 2, field 3]
    intro f hf
    simp at hf
    rcases hf with rfl | rfl | rfl <;> apply hField
  let length := fun w => count (outputs (eval (evalArgs w)))
  have hLen := hCount.comp (hOut.comp (hEval.comp hEvalArgs))
  let limit := fun w => take (tup [length w, field 4 w])
  have hLimit := hTake.comp (hLen.tup2 (hField 4))
  refine ⟨fun w => dec (tup [field 0 w, limit w]), hDec.comp ((hField 0).tup2 hLimit), ?_⟩
  intro sk ek code ct raw
  let w := tup [sk, ek, code, ct, raw]
  let E := S.eval ek code ct
  have hw : w = tup (List.ofFn (![sk, ek, code, ct, raw] : Fin 5 → Str)) := rfl
  have ha : evalArgs w = tup [ek, code, ct] := by simp only [evalArgs, hw, hF]; rfl
  have hSecret : field 0 w = sk := by rw [hw, hF]; rfl
  have hRaw : field 4 w = raw := by rw [hw, hF]; rfl
  have hOutputs : outputs E.encode = wireList E.outW := by
    exact ho (![unary E.N, encCirc E.circ, wireList E.outW] : Fin 3 → Str)
  have hLength : length w = unary E.outW.length := by
    change count (outputs (eval (evalArgs w))) = _
    rw [ha, show eval (tup [ek, code, ct]) = E.encode from he .., hOutputs, wireList, hc, List.length_map]
  have hPrefix : limit w = firstCiphertext S ek code ct raw := by
    change take (tup [length w, field 4 w]) = _
    rw [hLength, hRaw, ht]
    rfl
  change dec (tup [field 0 w, limit w]) = _
  rw [hSecret, hPrefix, hd]
  rfl

/-- The transcript wrapper is polynomial time on the verifier's literal first
message and every raw report it may receive. -/
theorem decodeFirstReply_polytime {S : QFHEScheme} (hS : S.Efficient) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ sk code ek ct raw,
      f (tup [sk, code, tup [ek, ct], raw]) = decodeFirstReply S sk code (tup [ek, ct]) raw := by
  obtain ⟨decode, hDecode, hd⟩ := decodeFirstReport_polytime hS
  choose field hField hF using (fun i : Fin 4 => tupField_polytime i)
  choose packet hPacket hP using (fun i : Fin 2 => tupField_polytime i)
  let evalKey := packet 0 ∘ field 2
  let cipher := packet 1 ∘ field 2
  let packed := fun w => tup [field 0 w, evalKey w, field 1 w, cipher w, field 3 w]
  have hPacked : PolyTimeComputable packed := by
    apply tuple_polytime [field 0, evalKey, field 1, cipher, field 3]
    intro f hf
    simp at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact hField 0
    · exact (hPacket 0).comp (hField 2)
    · exact hField 1
    · exact (hPacket 1).comp (hField 2)
    · exact hField 3
  refine ⟨decode ∘ packed, hDecode.comp hPacked, ?_⟩
  intro sk code ek ct raw
  let msg := tup [ek, ct]
  let w := tup [sk, code, msg, raw]
  have hMsg : msg = tup (List.ofFn (![ek, ct] : Fin 2 → Str)) := rfl
  have hw : w = tup (List.ofFn (![sk, code, msg, raw] : Fin 4 → Str)) := rfl
  have hPack : packed w = tup [sk, ek, code, ct, raw] := by
    simp only [packed, evalKey, cipher, Function.comp_apply, hw, hF]
    change tup [sk, packet 0 msg, code, packet 1 msg, raw] = _
    rw [hMsg, hP, hP]
    rfl
  change decode (packed w) = _
  rw [hPack, hd, decodeFirstReply_tup]

end QSampVerif.HonestSourceEval

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_VerifierTranscript


set_option autoImplicit false

namespace QSampVerif

open QAlgorithms.Complexity

/-- Access a reply in the published verifier view using one polynomial-time program
for every transcript length. The returned data has the verifier's prescribed truncation. -/
theorem verifierReplyField_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (V : ClassicalVerifier) (input coins : Str) (before after : List (Str × Str)) (msg reply : Str),
        f (tup [encNat (2 * before.length + 1), V.view input coins (before ++ (msg, reply) :: after)]) =
          reply.take (V.msgBound input) := by
  obtain ⟨index, hIndex, hIndexEq⟩ := TupleFieldEmitter.extractField_polytime 0
  obtain ⟨view, hView, hViewEq⟩ := TupleFieldEmitter.extractField_polytime 1
  obtain ⟨inner, hInner, hInnerEq⟩ := TupleFieldEmitter.extractField_polytime 2
  obtain ⟨select, hSelect, hSelectEq⟩ := TranscriptFieldSelector.extractFieldWithIndex_polytime
  refine ⟨fun s => select (index s ++ inner (view s)), hSelect.comp (hIndex.append (hInner.comp hView)), ?_⟩
  intro V input coins before after msg reply
  let extract (p : Str × Str) := [p.1.take (V.msgBound input), p.2.take (V.msgBound input)]
  let n := 2 * before.length + 1
  let fields := tup ((before ++ (msg, reply) :: after).flatMap extract)
  let encodedView := tup [input, coins, fields]
  let s := tup [encNat n, encodedView]
  have hFirst : index s = encNat n := by
    simpa only [s, tup, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.nil_append] using
      hIndexEq [] rfl (encNat n) (selfDelim encodedView)
  have hSecond : view s = encodedView := by
    simpa only [s, tup, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.nil_append] using
      hViewEq [encNat n] rfl encodedView []
  have hContent : inner encodedView = fields := by
    simpa only [encodedView, tup, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc] using
      hInnerEq [input, coins] rfl fields []
  let preceding := before.flatMap extract ++ [msg.take (V.msgBound input)]
  have hCount (tr : List (Str × Str)) : (tr.flatMap extract).length = 2 * tr.length := by
    induction tr with
    | nil => rfl
    | cons pair tr ih =>
      rw [List.flatMap_cons, List.length_append, ih]
      change 2 + 2 * tr.length = 2 * (tr.length + 1)
      omega
  have hPrefix : preceding.length = n := by simp [preceding, n, hCount]
  have hFields : fields = tup preceding ++ selfDelim (reply.take (V.msgBound input)) ++ tup (after.flatMap extract) := by
    simp [fields, preceding, extract, tup, List.flatMap_append, List.append_assoc]
  change select (index s ++ inner (view s)) = _
  rw [hFirst, hSecond, hContent, hFields, ← hPrefix]
  exact hSelectEq preceding _ _

/-- Recover the current round from the actual verifier view, for every bounded
transcript and every number of completed rounds. -/
theorem verifierTranscriptLength_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (V : ClassicalVerifier) (input coins : Str) (tr : List (Str × Str)),
        f (V.view input coins tr) = unary tr.length := by
  obtain ⟨get, hGet, hGetEq⟩ := TupleFieldEmitter.extractField_polytime 2
  obtain ⟨count, hCount, hCountEq⟩ := TranscriptFieldSelector.countTuplePairs_polytime
  refine ⟨count ∘ get, hCount.comp hGet, ?_⟩
  intro V input coins tr
  let trim (p : Str × Str) : Str × Str := (p.1.take (V.msgBound input), p.2.take (V.msgBound input))
  let kept := tr.map trim
  let data := tup (kept.flatMap fun p => [p.1, p.2])
  have hView : V.view input coins tr = tup [input, coins, data] := by
    simp only [ClassicalVerifier.view, data, kept, List.flatMap_map, Function.comp_def, trim]
  have hRead : get (tup [input, coins, data]) = data := by
    simpa only [tup, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc] using
      hGetEq [input, coins] rfl data []
  rw [Function.comp_apply, hView, hRead]
  simpa only [kept, List.length_map] using hCountEq kept

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_VerifierPrefixView


set_option autoImplicit false

namespace QSampVerif

open QAlgorithms.Complexity
open HonestSourceEval UnaryTupleArithmetic

/-- Keep the first requested fields of a framed tuple. -/
theorem tuplePrefix_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (items : List Str) (n : ℕ), n ≤ items.length →
      f (tup [tup items,unary n]) = tup (items.take n) := by
  obtain ⟨lookup,hLookup,hl⟩ := unaryTupleLookup_polytime
  choose field hField hF using (fun j : Fin 2 => tupField_polytime j)
  let capture (w : Str) := selfDelim (lookup (tup [field 1 w,field 0 w]))
  have hCapture : PolyTimeComputable capture := StringTransducers.selfDelim_polytime.comp
    (hLookup.comp ((hField 1).tup2 (hField 0)))
  obtain ⟨f,hf,hs⟩ := NativeTemplateStream.indexedRows_polytime hCapture
  refine ⟨f,hf,?_⟩
  intro items n hn
  have hLen : (items.take n).length = n := by simp [Nat.min_eq_left hn]
  let word (i : ℕ) := tup [tup items, unary i]
  have hRow (i : ℕ) (hi : i < n) : capture (word i) = selfDelim ((items.take n).getD i []) := by
    have hItem : i < items.length := hi.trans_le hn
    have hItem' : i < (items.take n).length := hLen.symm ▸ hi
    have h₀ : field 0 (word i) = tup items := hF 0 ![tup items,unary i]
    have h₁ : field 1 (word i) = unary i := hF 1 ![tup items,unary i]
    simp only [capture,h₀,h₁,hl items i hItem,List.getD_eq_getElem _ _ hItem',List.getElem_take]
  rw [hs]
  change (List.range n).flatMap (fun i => capture (word i)) = _
  rw [List.flatMap_congr (fun i hi => hRow i (List.mem_range.mp hi))]
  have hItems : (List.range n).map (fun i => (items.take n).getD i []) = items.take n := by
    apply List.ext_getElem
    · simp [hLen]
    · intro i hi hj
      rw [List.getElem_map,List.getElem_range,List.getD_eq_getElem _ _ hj]
  calc
    _ = tup ((List.range n).map (fun i => (items.take n).getD i [])) := by
      simp only [tup,List.flatMap_map]
    _ = _ := congrArg tup hItems

private theorem cvqcPrivate3_take_transcriptFields {A : Type} (cut : A → Str × Str) (tr : List A) (n : ℕ) :
    (tr.flatMap fun p => [(cut p).1,(cut p).2]).take (2*n) =
      (tr.take n).flatMap fun p => [(cut p).1,(cut p).2] := by
  induction n generalizing tr with
  | zero => rfl
  | succ n ih =>
    cases tr with
    | nil => simp
    | cons p tr =>
      rw [show 2*(n+1) = 2*n+1+1 by omega]
      change (cut p).1 :: (cut p).2 :: (tr.flatMap fun q => [(cut q).1,(cut q).2]).take (2*n) =
        (cut p).1 :: (cut p).2 :: ((tr.take n).flatMap fun q => [(cut q).1,(cut q).2])
      rw [ih]

private theorem cvqcPrivate3_transcriptFields_length {A : Type} (cut : A → Str × Str) (tr : List A) :
    (tr.flatMap fun p => [(cut p).1,(cut p).2]).length = 2*tr.length := by
  induction tr with
  | nil => rfl
  | cons p tr ih =>
    rw [List.flatMap_cons,List.length_append,ih,List.length_cons]
    change 2 + 2*tr.length = 2*(tr.length+1)
    omega

/-- Compute the view after the first requested rounds, preserving the
private tape, common input, and clipping of both messages in every round. -/
theorem verifierPrefixView_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (V : ClassicalVerifier) (x tape : Str) (tr : List (Str × Str)) (n : ℕ),
      f (tup [unary n,V.view x tape tr]) = V.view x tape (tr.take n) := by
  obtain ⟨length,hLength,hr⟩ := verifierTranscriptLength_polytime
  obtain ⟨takeFields,hPrefix,hp⟩ := tuplePrefix_polytime
  obtain ⟨capped,hCapped,hc⟩ := mul (constant 2) (min (argument (0 : Fin 2)) (argument 1))
  choose outer hOuter hO using (fun j : Fin 2 => tupField_polytime j)
  choose field hField hF using (fun j : Fin 3 => tupField_polytime j)
  let view := outer 1
  let cells (j : Fin 3) := field j ∘ view
  have hCells (j : Fin 3) : PolyTimeComputable (cells j) := (hField j).comp (hOuter 1)
  let count := capped ∘ (fun w => tup [outer 0 w,length (view w)])
  have hCount : PolyTimeComputable count := hCapped.comp ((hOuter 0).tup2 (hLength.comp (hOuter 1)))
  let data := takeFields ∘ (fun w => tup [cells 2 w,count w])
  have hData : PolyTimeComputable data := hPrefix.comp ((hCells 2).tup2 hCount)
  refine ⟨fun w => tup [cells 0 w,cells 1 w,data w],tuple_polytime [cells 0,cells 1,data] ?_,?_⟩
  · intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hCells 0
    · exact hCells 1
    · exact hData
  · intro V x tape tr n
    let cut (p : Str × Str) := (p.1.take (V.msgBound x),p.2.take (V.msgBound x))
    let fields := tr.flatMap fun p => [(cut p).1,(cut p).2]
    let w := tup [unary n,V.view x tape tr]
    let m := min n tr.length
    have hView : view w = V.view x tape tr := hO 1 ![unary n,V.view x tape tr]
    have hIndex : outer 0 w = unary n := hO 0 ![unary n,V.view x tape tr]
    have hAt (j : Fin 3) : cells j w = (![x,tape,tup fields] : Fin 3 → Str) j := by
      dsimp only [cells,Function.comp_apply]
      rw [hView]
      exact hF j ![x,tape,tup fields]
    have hCountEq : count w = unary (2*m) := by
      dsimp only [count,Function.comp_apply]
      rw [hIndex,hView,hr V x tape tr]
      exact hc ![n,tr.length]
    have hLimit : 2*m ≤ fields.length := by
      rw [cvqcPrivate3_transcriptFields_length]
      exact Nat.mul_le_mul_left _ (min_le_right _ _)
    have hDataEq : data w = tup ((tr.take n).flatMap fun p => [(cut p).1,(cut p).2]) := by
      dsimp only [data,Function.comp_apply]
      rw [show cells 2 w = tup fields from hAt 2,hCountEq,hp fields (2*m) hLimit]
      change tup ((tr.flatMap fun p => [(cut p).1,(cut p).2]).take (2*m)) = _
      rw [cvqcPrivate3_take_transcriptFields]
      have hm : tr.take m = tr.take n := by
        by_cases h : n ≤ tr.length
        · rw [show m = n from min_eq_left h]
        · have hn := Nat.le_of_not_ge h
          rw [show m = tr.length from min_eq_right hn,List.take_length,List.take_of_length_le hn]
      rw [hm]
    change tup [cells 0 w,cells 1 w,data w] = _
    rw [show cells 0 w = x from hAt 0,show cells 1 w = tape from hAt 1,hDataEq]
    rfl

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_VerifierClippedReply


set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic

private def cvqcPrivate4_clippedFields (V : ClassicalVerifier) (x : Str) (tr : List (Str × Str)) : List Str :=
  tr.flatMap fun p => [p.1.take (V.msgBound x),p.2.take (V.msgBound x)]

private theorem cvqcPrivate4_clippedFields_length (V : ClassicalVerifier) (x : Str) (tr : List (Str × Str)) :
    (cvqcPrivate4_clippedFields V x tr).length = 2*tr.length := by
  induction tr with
  | nil => simp [cvqcPrivate4_clippedFields]
  | cons p ps ih =>
    change ([p.1.take (V.msgBound x),p.2.take (V.msgBound x)] ++ cvqcPrivate4_clippedFields V x ps).length = _
    rw [List.length_append,ih]
    simp [Nat.mul_succ,Nat.add_comm]

private theorem cvqcPrivate4_clippedFields_reply (V : ClassicalVerifier) (x : Str) (tr : List (Str × Str))
    (r : ℕ) (h : r < tr.length) :
    (cvqcPrivate4_clippedFields V x tr)[2*r+1]'(by rw [cvqcPrivate4_clippedFields_length]; omega) = tr[r].2.take (V.msgBound x) := by
  induction tr generalizing r with
  | nil => simp at h
  | cons p ps ih =>
    cases r with
    | zero => rfl
    | succ r =>
      have hr : r < ps.length := by simpa only [List.length_cons,Nat.succ_lt_succ_iff] using h
      change ([p.1.take (V.msgBound x),p.2.take (V.msgBound x)] ++ cvqcPrivate4_clippedFields V x ps)[2*(r+1)+1]'(by
        rw [List.length_append,cvqcPrivate4_clippedFields_length]
        simp only [List.length_cons,List.length_nil]
        omega) =
        ps[r].2.take (V.msgBound x)
      rw [List.getElem_append_right (by simp; omega)]
      have he : 2*(r+1)+1-2 = 2*r+1 := by omega
      have h₁ : 2*(r+1)+1-2 < (cvqcPrivate4_clippedFields V x ps).length := by rw [cvqcPrivate4_clippedFields_length]; omega
      have h₂ : 2*r+1 < (cvqcPrivate4_clippedFields V x ps).length := by rw [cvqcPrivate4_clippedFields_length]; omega
      have hGet : (cvqcPrivate4_clippedFields V x ps)[2*(r+1)+1-2]'h₁ = (cvqcPrivate4_clippedFields V x ps)[2*r+1]'h₂ := by
        apply Option.some.inj
        rw [← List.getElem?_eq_getElem h₁,← List.getElem?_eq_getElem h₂,he]
      exact hGet.trans (ih r hr)

/-- The suffix verifier reads the prover's actual message at a specified
round, with exactly the clipping applied by the original verifier view. -/
theorem verifierClippedReply_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (V : ClassicalVerifier) (x tape : Str) (tr : List (Str × Str)) (r : Fin tr.length),
      f (tup [V.view x tape tr,unary r.val]) = tr[r].2.take (V.msgBound x) := by
  obtain ⟨lookup,hLookup,hl⟩ := unaryTupleLookup_polytime
  obtain ⟨index,hIndex,hi⟩ := add (mul (constant 2) (argument (0 : Fin 1))) (constant 1)
  obtain ⟨fields,hFields,hf⟩ := tupField_polytime (2 : Fin 3)
  choose pair hPair hP using (fun j : Fin 2 => tupField_polytime j)
  let position (w : Str) := index (selfDelim (pair 1 w))
  have hPosition : PolyTimeComputable position := hIndex.comp (StringTransducers.selfDelim_polytime.comp (hPair 1))
  refine ⟨fun w => lookup (tup [position w,fields (pair 0 w)]),
    hLookup.comp (hPosition.tup2 (hFields.comp (hPair 0))),?_⟩
  intro V x tape tr r
  let view := V.view x tape tr
  let w := tup [view,unary r.val]
  have h0 : pair 0 w = view := hP 0 ![view,unary r.val]
  have h1 : pair 1 w = unary r.val := hP 1 ![view,unary r.val]
  have hTable : fields view = tup (cvqcPrivate4_clippedFields V x tr) := hf ![x,tape,tup (cvqcPrivate4_clippedFields V x tr)]
  have hPos : position w = unary (2*r.val+1) := by
    change index (selfDelim (pair 1 w)) = _
    rw [h1]
    have hEnc : input (![r.val] : Fin 1 → ℕ) = selfDelim (unary r.val) := by simp [input,tup]
    rw [← hEnc]
    exact hi ![r.val]
  change lookup (tup [position w,fields (pair 0 w)]) = _
  rw [hPos,h0,hTable,hl _ _ (by rw [cvqcPrivate4_clippedFields_length]; have := r.isLt; omega)]
  exact cvqcPrivate4_clippedFields_reply V x tr r.val r.isLt

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_VerifierMonitoredSuffix


set_option autoImplicit false
set_option maxHeartbeats 2300000

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic

private theorem cvqcPrivate5_acceptedReplyList_polytime : PolyTimeComputable (fun w : Str => [w.all id]) := by
  have h (w : Str) (a : Bool) : w.foldl Bool.and a = (a && w.all id) := by
    induction w generalizing a with
    | nil => simp
    | cons b bs ih => simp [ih,Bool.and_assoc]
  have he : (fun w : Str => [w.foldl Bool.and true]) = fun w => [w.all id] := by
    funext w
    simp [h]
  exact he ▸ FiniteStateReadout.polytime Bool.and (fun b => [b]) true

private theorem cvqcPrivate5_oneBitIndex_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ b : Bool, f [b] = unary b.toNat := by
  obtain ⟨f,hf,h⟩ := FiniteStateReadout.bounded_polytime 1 (fun w => unary (w.getD 0 false).toNat)
  refine ⟨f,hf,fun b => ?_⟩
  rw [h _ (by simp)]
  rfl

theorem verifierCheckWords_eq (completed : ℕ) (check : ℕ → Str) (accept : ℕ → Bool)
    (h : ∀ i < completed, check i = [accept i]) :
    (List.range completed).flatMap check = (List.range completed).map accept := by
  rw [List.flatMap_congr (fun i hi => h i (List.mem_range.mp hi))]
  simpa only [List.flatMap_map,Function.comp_def] using List.flatMap_singleton' ((List.range completed).map accept)

/-- Replay the completed rounds of a prescribed verifier suffix. A failed
check blocks later commands. A command uses only the original clipped
view and the local round index. -/
theorem verifierMonitoredSuffix_polytime
    {start rounds : Str → ℕ} (hStart : PolyTimeComputable (fun x => unary (start x)))
    (hRounds : PolyTimeComputable (fun x => unary (rounds x)))
    {command check : Str → Str} (hCommand : PolyTimeComputable command) (hCheck : PolyTimeComputable check) :
    ∃ send pass : Str → Str, PolyTimeComputable send ∧ PolyTimeComputable pass ∧
      ∀ (V : ClassicalVerifier) (x tape : Str) (tr : List (Str × Str)),
        let view := V.view x tape tr
        let localRound := tr.length-start x
        let completed := min localRound (rounds x)
        let passed := ((List.range completed).flatMap (fun i => check (tup [view,unary i]))).all id
        pass view = [passed] ∧
        send view = (if start x ≤ tr.length ∧ localRound < rounds x ∧ passed = true then
            command (tup [view,unary localRound]) else []) := by
  obtain ⟨count,hCount,hc⟩ := verifierTranscriptLength_polytime
  obtain ⟨loop,hLoop,hl⟩ := NativeTemplateStream.indexedRows_polytime hCheck
  obtain ⟨pick,hPick,hp⟩ := unaryTupleLookup_polytime
  obtain ⟨asIndex,hAsIndex,hi⟩ := cvqcPrivate5_oneBitIndex_polytime
  obtain ⟨subtract,hSubtract,hd⟩ := sub (argument (0 : Fin 2)) (argument 1)
  obtain ⟨minimum,hMinimum,hm⟩ := ifLt (argument (0 : Fin 2)) (argument 1) (argument 0) (argument 1)
  obtain ⟨allowed,hAllowed,ha⟩ := ifLt (argument (0 : Fin 5)) (argument 1) (constant 0)
    (ifLt (argument 2) (argument 3) (argument 4) (constant 0))
  obtain ⟨common,hCommon,hc0⟩ := tupField_polytime (0 : Fin 3)
  let identity := StringTransducers.rewriteBits [] [] (fun b => [b])
  have hIdentity : PolyTimeComputable identity := StringTransducers.rewriteBits_polytime ..
  let empty := StringTransducers.rewriteBits [] [] (fun _ => [])
  have hEmpty : PolyTimeComputable empty := StringTransducers.rewriteBits_polytime ..
  let first (w : Str) := unary (start (common w))
  let used (w : Str) := unary (rounds (common w))
  have hFirst : PolyTimeComputable first := hStart.comp hCommon
  have hUsed : PolyTimeComputable used := hRounds.comp hCommon
  let pos (w : Str) := subtract (tup [count w,first w])
  have hPos : PolyTimeComputable pos := hSubtract.comp (hCount.tup2 hFirst)
  let seen (w : Str) := minimum (tup [pos w,used w])
  have hSeen : PolyTimeComputable seen := hMinimum.comp (hPos.tup2 hUsed)
  let checkPrefix (w : Str) := [(loop (tup [identity w,seen w])).all id]
  have hCheckPrefix : PolyTimeComputable checkPrefix :=
    cvqcPrivate5_acceptedReplyList_polytime.comp (hLoop.comp (hIdentity.tup2 hSeen))
  let enabled (w : Str) := allowed (tup [count w,first w,pos w,used w,asIndex (checkPrefix w)])
  have hEnabled : PolyTimeComputable enabled := by
    apply hAllowed.comp
    apply tuple_polytime [count,first,pos,used,asIndex ∘ checkPrefix]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact hCount
    · exact hFirst
    · exact hPos
    · exact hUsed
    · exact hAsIndex.comp hCheckPrefix
  let cmd (w : Str) := command (tup [identity w,pos w])
  have hCmd : PolyTimeComputable cmd := hCommand.comp (hIdentity.tup2 hPos)
  let send (w : Str) := pick (tup [enabled w,tup [empty w,cmd w]])
  have hSend : PolyTimeComputable send := hPick.comp (hEnabled.tup2 (hEmpty.tup2 hCmd))
  refine ⟨send,checkPrefix,hSend,hCheckPrefix,?_⟩
  intro V x tape tr view localRound completed pass
  let trans := tup (tr.flatMap fun row => [row.1.take (V.msgBound x),row.2.take (V.msgBound x)])
  have hX : common view = x := hc0 ![x,tape,trans]
  have hCount' : count view = unary tr.length := hc V x tape tr
  have hFirst' : first view = unary (start x) := congrArg (fun t => unary (start t)) hX
  have hUsed' : used view = unary (rounds x) := congrArg (fun t => unary (rounds t)) hX
  have hId : identity view = view := by simp [identity,StringTransducers.rewriteBits]
  have hPos' : pos view = unary localRound := by
    change subtract (tup [count view,first view]) = _
    rw [hCount',hFirst']
    exact hd ![tr.length,start x]
  have hSeen' : seen view = unary completed := by
    change minimum (tup [pos view,used view]) = _
    rw [hPos',hUsed']
    change minimum (input (![localRound,rounds x] : Fin 2 → ℕ)) = _
    have he := hm ![localRound,rounds x]
    change _ = unary (if localRound < rounds x then localRound else rounds x) at he
    rw [he]
    by_cases hh : localRound < rounds x
    · rw [if_pos hh,show completed = localRound from Nat.min_eq_left hh.le]
    · rw [if_neg hh,show completed = rounds x from Nat.min_eq_right (Nat.le_of_not_gt hh)]
  have hPrefix' : checkPrefix view = [pass] := by
    change [(loop (tup [identity view,seen view])).all id] = _
    rw [hId,hSeen',hl]
  have hValid : enabled view = unary (if tr.length < start x then 0 else if localRound < rounds x then pass.toNat else 0) := by
    change allowed (tup [count view,first view,pos view,used view,asIndex (checkPrefix view)]) = _
    rw [hCount',hFirst',hPos',hUsed',hPrefix',hi]
    exact ha ![tr.length,start x,localRound,rounds x,pass.toNat]
  have hEmpty' : empty view = [] := by
    have he : view.flatMap (fun _ => ([] : Str)) = [] := List.flatMap_eq_nil_iff.mpr (fun _ _ => rfl)
    simp only [empty,StringTransducers.rewriteBits,he,List.append_nil]
  have hCmd' : cmd view = command (tup [view,unary localRound]) := by
    change command (tup [identity view,pos view]) = _
    rw [hId,hPos']
  refine ⟨hPrefix',?_⟩
  change pick (tup [enabled view,tup [empty view,cmd view]]) =
    (if start x ≤ tr.length ∧ localRound < rounds x ∧ pass = true then _ else [])
  rw [hValid,hEmpty',hCmd']
  by_cases hStart' : start x ≤ tr.length
  · by_cases hRange : localRound < rounds x
    · cases pass
      · rw [if_neg (Nat.not_lt_of_ge hStart'),if_pos hRange,
          if_neg (by simp [hStart',hRange])]
        exact hp _ 0 (by simp)
      · rw [if_neg (Nat.not_lt_of_ge hStart'),if_pos hRange,if_pos ⟨hStart',hRange,rfl⟩]
        exact hp _ 1 (by simp)
    · rw [if_neg (Nat.not_lt_of_ge hStart'),if_neg hRange,if_neg (fun h => hRange h.2.1)]
      exact hp _ 0 (by simp)
  · rw [if_pos (Nat.lt_of_not_ge hStart'),if_neg (fun h => hStart' h.1)]
    exact hp _ 0 (by simp)

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_VerifierPreparationHandoff


set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic

private theorem cvqcPrivate6_verifierVerdictBit_polytime {finish : Str → Option Str}
    (hFinish : PolyTimeComputable (fun w => encOpt (finish w))) :
    PolyTimeComputable (fun w => unary (finish w).isSome.toNat) := by
  let keep (state : Option Bool) (b : Bool) := state.or (some b)
  have hFirst (s : Option Bool) (w : Str) : w.foldl keep s = s.or w.head? := by
    induction w generalizing s with
    | nil => cases s <;> rfl
    | cons a rest ih => rw [List.foldl_cons,ih]; cases s <;> rfl
  let count (w : Str) := unary ((w.foldl keep none).getD false).toNat
  have hCount : PolyTimeComputable count := FiniteStateReadout.polytime keep
    (fun s => unary (s.getD false).toNat) none
  have h : (fun w => count (encOpt (finish w))) = fun w => unary (finish w).isSome.toNat := by
    funext w
    change unary (((encOpt (finish w)).foldl keep none).getD false).toNat = _
    rw [hFirst]
    cases finish w <;> rfl
  exact h ▸ hCount.comp hFinish

private theorem cvqcPrivate6_verifierOptionalHandoff_polytime (disclose : Bool) {front : ClassicalVerifier} (hFront : front.IsPPT)
    {reveal next : Str → Str} {finish : Str → Option Str} {extraRounds extraCoins : Str → ℕ}
    (hReveal : PolyTimeComputable reveal) (hNext : PolyTimeComputable next)
    (hFinish : PolyTimeComputable (fun w => encOpt (finish w)))
    (hExtraRounds : PolyTimeComputable (fun x => unary (extraRounds x)))
    (hExtraCoins : PolyTimeComputable (fun x => unary (extraCoins x))) :
    ∃ V : ClassicalVerifier, V.IsPPT ∧ V.msgBound = front.msgBound ∧
      (∀ x, V.rounds x = front.rounds x+disclose.toNat+extraRounds x ∧ V.coinLen x = front.coinLen x+extraCoins x) ∧
      ∀ x tape tr,
        let view := V.view x tape tr
        let verdict := front.output (front.view x tape (tr.take (front.rounds x)))
        V.next view = (if tr.length < front.rounds x then front.next (front.view x tape tr)
          else if verdict.isSome then
            (if disclose = true ∧ tr.length = front.rounds x then reveal (tup [x,tape]) else next view) else []) ∧
        V.output view = if verdict.isSome then finish view else none := by
  obtain ⟨hFrontNext,hFrontFinish,hFrontRounds,hFrontCoins,hFrontCap,_⟩ := hFront
  obtain ⟨count,hCount,hc⟩ := verifierTranscriptLength_polytime
  obtain ⟨prefixView,hPrefix,hp⟩ := verifierPrefixView_polytime
  obtain ⟨pick,hPick,hk⟩ := unaryTupleLookup_polytime
  let boundary := if disclose then 2 else 3
  obtain ⟨phase,hPhase,hs⟩ := ifLt (argument (0 : Fin 3)) (argument 1) (constant 0)
    (ifLt (argument 2) (constant 1) (constant 1)
      (ifLt (argument 1) (argument 0) (constant 3) (constant boundary)))
  choose field hField hF using (fun i : Fin 3 => tupField_polytime i)
  let rounds (w : Str) := unary (front.rounds (field 0 w))
  have hRounds : PolyTimeComputable rounds := hFrontRounds.comp (hField 0)
  let trim (w : Str) := prefixView (tup [rounds w,w])
  let pass (w : Str) := (front.output (trim w)).isSome
  have hId : PolyTimeComputable (id : Str → Str) := by
    have h : StringTransducers.rewriteBits [] [] (fun b => [b]) = (id : Str → Str) := by
      funext w
      simp [StringTransducers.rewriteBits]
    rw [← h]
    exact StringTransducers.rewriteBits_polytime ..
  have hTrim : PolyTimeComputable trim := hPrefix.comp (hRounds.tup2 hId)
  have hPass : PolyTimeComputable (fun w => unary (pass w).toNat) := (cvqcPrivate6_verifierVerdictBit_polytime hFrontFinish).comp hTrim
  let args (w : Str) := tup [count w,rounds w,unary (pass w).toNat]
  have hArgs : PolyTimeComputable args := by
    apply tuple_polytime [count,rounds,fun w => unary (pass w).toNat]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hCount
    · exact hRounds
    · exact hPass
  let expose (w : Str) := reveal (tup [field 0 w,field 1 w])
  have hExpose : PolyTimeComputable expose := hReveal.comp ((hField 0).tup2 (hField 1))
  let empty := StringTransducers.rewriteBits [] [] (fun _ => [])
  have hEmpty : PolyTimeComputable empty := StringTransducers.rewriteBits_polytime ..
  have hEmptyEq (w : Str) : empty w = [] := by
    simp only [empty,StringTransducers.rewriteBits,List.nil_append,List.append_nil,List.flatMap_eq_nil_iff]
    exact fun _ _ => True.intro
  let choices (w : Str) := tup [front.next w,empty w,expose w,next w]
  have hChoices : PolyTimeComputable choices := by
    apply tuple_polytime [front.next,empty,expose,next]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact hFrontNext
    · exact hEmpty
    · exact hExpose
    · exact hNext
  let send (w : Str) := pick (tup [phase (args w),choices w])
  have hSend : PolyTimeComputable send := hPick.comp ((hPhase.comp hArgs).tup2 hChoices)
  let reject := StringTransducers.rewriteBits (encOpt none) [] (fun _ => [])
  have hReject : PolyTimeComputable reject := StringTransducers.rewriteBits_polytime ..
  let out (w : Str) := if pass w then finish w else none
  have hOutEq (w : Str) : encOpt (out w) = pick (tup [unary (pass w).toNat,tup [reject w,encOpt (finish w)]]) := by
    have hRejectEq : reject w = encOpt none := by simp [reject,StringTransducers.rewriteBits]
    rw [hRejectEq]
    cases h : pass w
    · rw [show out w = none by simp [out,h]]
      exact (hk [encOpt none,encOpt (finish w)] 0 (by change 0 < 2; decide)).symm
    · rw [show out w = finish w by simp [out,h]]
      exact (hk [encOpt none,encOpt (finish w)] 1 (by change 1 < 2; decide)).symm
  have hOut : PolyTimeComputable (encOpt ∘ out) := by
    have hEncoded : (encOpt ∘ out) = fun w => pick (tup [unary (pass w).toNat,tup [reject w,encOpt (finish w)]]) := funext hOutEq
    rw [hEncoded]
    exact hPick.comp (hPass.tup2 (hReject.tup2 hFinish))
  let V : ClassicalVerifier :=
    { rounds := fun x => front.rounds x+disclose.toNat+extraRounds x
      coinLen := fun x => front.coinLen x+extraCoins x
      msgBound := front.msgBound
      next := send
      output := out }
  refine ⟨V,?_,rfl,fun _ => ⟨rfl,rfl⟩,?_⟩
  · have hAppend (a b : ℕ) : unary (a+b) = unary a ++ unary b := List.replicate_add _ _ _
    have hDisclosure : PolyTimeComputable (fun _ : Str => unary disclose.toNat) := by
      have h : StringTransducers.rewriteBits (unary disclose.toNat) [] (fun _ => []) = fun _ : Str => unary disclose.toNat := by
        funext w
        have he : w.flatMap (fun _ => ([] : Str)) = [] := List.flatMap_eq_nil_iff.mpr (fun _ _ => rfl)
        simp only [StringTransducers.rewriteBits,he,List.append_nil]
      rw [← h]
      exact StringTransducers.rewriteBits_polytime ..
    have hNewRounds : PolyTimeComputable (fun x => unary (V.rounds x)) := by
      simpa only [V,hAppend] using (hFrontRounds.append hDisclosure).append hExtraRounds
    have hNewCoins : PolyTimeComputable (fun x => unary (V.coinLen x)) := by
      simpa only [V,hAppend] using hFrontCoins.append hExtraCoins
    obtain ⟨r,hr⟩ := hNewRounds.output_length_polynomial
    obtain ⟨c,hc'⟩ := hNewCoins.output_length_polynomial
    obtain ⟨m,hm⟩ := hFrontCap.output_length_polynomial
    refine ⟨hSend,hOut,hNewRounds,hNewCoins,hFrontCap,⟨r+c+m,fun x => ?_⟩⟩
    simp only [unary,List.length_replicate] at hr hc' hm
    rw [Polynomial.eval_add,Polynomial.eval_add]
    exact Nat.add_le_add (Nat.add_le_add (hr x) (hc' x)) (hm x)
  · intro x tape tr view verdict
    let old := front.view x tape tr
    have hView : view = old := rfl
    have h0 : field 0 view = x := by
      rw [hView]
      exact hF 0 ![x,tape,_]
    have h1 : field 1 view = tape := by
      rw [hView]
      exact hF 1 ![x,tape,_]
    have hRound : rounds view = unary (front.rounds x) := congrArg (fun x => unary (front.rounds x)) h0
    have hTrimEq : trim view = front.view x tape (tr.take (front.rounds x)) := by
      change prefixView (tup [rounds view,view]) = _
      rw [hRound,hView,hp]
    have hPassEq : pass view = verdict.isSome := congrArg (fun w => (front.output w).isSome) hTrimEq
    have hChoice : choices view = tup [front.next old,[],reveal (tup [x,tape]),next view] := by
      have hOldNext : front.next view = front.next old := congrArg front.next hView
      simp only [choices,expose,hOldNext,hEmptyEq,h0,h1]
    have hPhaseEq : phase (args view) = unary (if tr.length < front.rounds x then 0
        else if verdict.isSome then (if disclose = true ∧ tr.length = front.rounds x then 2 else 3) else 1) := by
      change phase (tup [count view,rounds view,unary (pass view).toNat]) = _
      rw [show count view = unary tr.length from hc V x tape tr,hRound,hPassEq]
      rw [show phase (tup [unary tr.length,unary (front.rounds x),unary verdict.isSome.toNat]) = _
        from hs ![tr.length,front.rounds x,verdict.isSome.toNat]]
      by_cases hBefore : tr.length < front.rounds x
      · simp [hBefore]
      · by_cases hEqual : tr.length = front.rounds x
        · cases disclose <;> cases verdict.isSome <;> simp [hEqual,boundary]
        · have hPast : front.rounds x < tr.length := by omega
          cases verdict.isSome <;> simp [hBefore,hEqual,hPast]
    refine ⟨?_,?_⟩
    · change pick (tup [phase (args view),choices view]) = _
      rw [hPhaseEq,hChoice]
      split
      · exact hk _ 0 (by change 0 < 4; decide)
      · split
        · split
          · exact hk _ 2 (by change 2 < 4; decide)
          · exact hk _ 3 (by change 3 < 4; decide)
        · exact hk _ 1 (by change 1 < 4; decide)
    · change (if pass view then finish view else none) = _
      rw [hPassEq]

/-- Append the real-copy reveal and an authenticated continuation to an
already implemented preparation verifier. The reveal is gated by the
verdict on the completed preparation prefix and uses its original tape. -/
theorem verifierPreparationHandoff_polytime {front : ClassicalVerifier} (hFront : front.IsPPT)
    {reveal next : Str → Str} {finish : Str → Option Str} {extraRounds extraCoins : Str → ℕ}
    (hReveal : PolyTimeComputable reveal) (hNext : PolyTimeComputable next)
    (hFinish : PolyTimeComputable (fun w => encOpt (finish w)))
    (hExtraRounds : PolyTimeComputable (fun x => unary (extraRounds x)))
    (hExtraCoins : PolyTimeComputable (fun x => unary (extraCoins x))) :
    ∃ V : ClassicalVerifier, V.IsPPT ∧ V.msgBound = front.msgBound ∧
      (∀ x, V.rounds x = front.rounds x+1+extraRounds x ∧ V.coinLen x = front.coinLen x+extraCoins x) ∧
      ∀ x tape tr,
        let view := V.view x tape tr
        let verdict := front.output (front.view x tape (tr.take (front.rounds x)))
        V.next view = (if tr.length < front.rounds x then front.next (front.view x tape tr)
          else if verdict.isSome then (if tr.length = front.rounds x then reveal (tup [x,tape]) else next view) else []) ∧
        V.output view = if verdict.isSome then finish view else none := by
  obtain ⟨V,hV,hMsg,hRounds,h⟩ := cvqcPrivate6_verifierOptionalHandoff_polytime true hFront hReveal hNext hFinish hExtraRounds hExtraCoins
  exact ⟨V,hV,hMsg,hRounds,fun x tape tr => by simpa only [true_and] using h x tape tr⟩

/-- Append authenticated rounds directly at the prefix boundary. Both
stages see the same original clipping and the same private tape. -/
theorem verifierAppendSuffix_polytime {front : ClassicalVerifier} (hFront : front.IsPPT)
    {next : Str → Str} {finish : Str → Option Str} {extraRounds : Str → ℕ}
    (hNext : PolyTimeComputable next) (hFinish : PolyTimeComputable (fun w => encOpt (finish w)))
    (hExtraRounds : PolyTimeComputable (fun x => unary (extraRounds x))) :
    ∃ V : ClassicalVerifier, V.IsPPT ∧ V.msgBound = front.msgBound ∧ V.coinLen = front.coinLen ∧
      (∀ x, V.rounds x = front.rounds x+extraRounds x) ∧
      ∀ x tape tr,
        let view := V.view x tape tr
        let verdict := front.output (front.view x tape (tr.take (front.rounds x)))
        V.next view = (if tr.length < front.rounds x then front.next (front.view x tape tr)
          else if verdict.isSome then next view else []) ∧
        V.output view = if verdict.isSome then finish view else none := by
  let empty := StringTransducers.rewriteBits [] [] (fun _ => [])
  have hEmpty : PolyTimeComputable empty := StringTransducers.rewriteBits_polytime ..
  have hCoin : PolyTimeComputable (fun _ : Str => unary 0) := by
    have hEq : empty = fun _ => unary 0 := by funext w; simp [empty,StringTransducers.rewriteBits,unary]
    rw [← hEq]
    exact hEmpty
  obtain ⟨V,hV,hMsg,hRounds,h⟩ := cvqcPrivate6_verifierOptionalHandoff_polytime false hFront hEmpty hNext hFinish hExtraRounds hCoin
  refine ⟨V,hV,hMsg,funext (fun x => ?_),fun x => ?_,fun x tape tr => ?_⟩
  · simpa only [Bool.toNat_false,Nat.add_zero] using (hRounds x).2
  · simpa only [Bool.toNat_false,Nat.add_zero] using (hRounds x).1
  · simpa only [Bool.false_eq_true,false_and,if_false] using h x tape tr

end QSampVerif

end


