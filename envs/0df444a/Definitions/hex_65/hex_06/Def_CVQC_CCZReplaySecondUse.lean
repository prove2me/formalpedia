-- Prove2me | Definitions.hex_65.hex_06.Def_CVQC_CCZReplaySecondUse
-- name    : CVQC_CCZReplaySecondUse
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T17:17:30.596166+00:00
-- url     : https://prove2.me/theorems/650636ae-8b1e-5cd4-9feb-0eb59480910c
-- title:
--   Native CCZ stage and node replay with honest second-use readout
-- statement:
--   Defines the ten native CCZ feedback stages and matches the verifier’s serialized reply context to the typed physical packet placements. Under the stated bounds on the pad store, control cells, and encodings, polynomial-time machines replay a stage or a node round and return the encoded optional verifier state. For the honest second use, the proofs follow the transversal CNOT and X-basis measurement. A rejected strict decoding gives zero amplitude, and a decoded label gives the encoded five-packet branch with its scalar factor.
--
--   [Ten-stage feedback and runtime](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolCCZUseStageReplay.lean) · [Node reply encoding](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolCCZNodeReplyContext.lean) · [Typed packet placement](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolCCZTypedPlacedContext.lean) · [Polynomial-time node replay](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolCCZTypedNodeReplay.lean) · [Honest second-use measurement](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeHonestSecondUse.lean)
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolCCZUseStageReplay.lean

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

import Definitions.hex_a8.hex_ff.Def_CVQC_CCZ_a272d04878
import Definitions.hex_04.hex_91.Def_CVQC_CCZ_4356b4ed06
import Definitions.hex_53.hex_e8.Def_CVQC_CCZ_f40e83122b
import Definitions.hex_fb.hex_b0.Def_CVQC_QuantumCircuits_83948099e6
import Definitions.hex_de.hex_a7.Def_CVQC_QuantumCircuits_13665c1257
import Definitions.hex_05.hex_e0.Def_CVQC_Protocol_d53fdb115b
import Definitions.hex_01.hex_fc.Def_CVQC_QuantumCircuits_803603fc35
import Definitions.hex_4d.hex_5e.Def_CVQC_Cryptography_6de5d7a4e9


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolCCZUseStageReplay


set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms.Complexity HonestSourceEval TrapCode PauliBinary UnaryTupleArithmetic

def cczUseWriteRoleCount (s : Fin 10) : ℕ := ![1,0,1,5,1,0,5,0,5,1] s

theorem cczUseWriteRoleCount_eq (tracks : Fin 4 ≃ Bool × Fin 2) (i : Fin 14) (s : Fin 10) :
    (cczUseUpdateChoices tracks i s).length = cczUseWriteRoleCount s := by
  fin_cases s <;> rfl

private noncomputable def cvqcPrivate1_useHAdvance {v reads ambient : ℕ} {roster : List Str}
    (P : NativeCCZPlacedUse v reads 1 ambient roster) (a b : Fin reads) (π : Equiv.Perm (Positions v))
    (s : NativeCCZKeyState v) (raw : Str) : Option (NativeCCZKeyState v) :=
  P.applyPatch s (nativeCCZAuthenticatedHKeys π (P.readKeys s) a b (P.writeKeys s 0) raw)

private noncomputable def cvqcPrivate1_useControlAdvance {v reads ambient : ℕ} {roster : List Str}
    (P : NativeCCZPlacedUse v reads 0 ambient roster) (B : MeasurementBasis) (measured : Fin reads)
    (π : Equiv.Perm (Positions v)) (s : NativeCCZKeyState v) (raw : Str) (order : Bool) (cell : ℕ) :
    Option (NativeCCZKeyState v) :=
  (nativeCCZAuthenticatedControl B π (P.readKeys s measured) raw order).map fun bits => s.writeControl cell [bits.1,bits.2]

private noncomputable def cvqcPrivate1_useCNOTAdvance {v ambient : ℕ} {roster : List Str}
    (P : NativeCCZPlacedUse v 16 5 ambient roster) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tracks : Fin 4 ≃ Bool × Fin 2) (g : Fin 3) (π : Equiv.Perm (Positions v))
    (s : NativeCCZKeyState v) (raw : Str) (decoded : Bool) : Option (NativeCCZKeyState v) :=
  P.applyPatch s (nativeCCZAuthenticatedControlledKeys split tracks g π (P.readKeys s) (P.writeKeys s) raw decoded)

/-- The ten literal feedback transitions, including the two grouped
unconditional CNOT preludes and the three private direct controls. -/
noncomputable def nativeCCZUseAdvance {v ambient : ℕ} {roster : List Str} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tracks : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v)) (s : NativeCCZKeyState v)
    (raw : Str) (decoded order : Bool) (cell : ℕ) :
    (stage : Fin 10) → NativeCCZPlacedUse v (cczUseReadRoleCount stage) (cczUseWriteRoleCount stage) ambient roster →
      Option (NativeCCZKeyState v)
  | ⟨0,_⟩,P => cvqcPrivate1_useHAdvance P (0 : Fin 6) (1 : Fin 6) π (P.applyOpening 0 s) raw
  | ⟨1,_⟩,P => cvqcPrivate1_useControlAdvance P .x (0 : Fin 2) π (P.applyOpening 1 s) raw order cell
  | ⟨2,_⟩,P => cvqcPrivate1_useHAdvance P (0 : Fin 2) (1 : Fin 2) π s raw
  | ⟨3,_⟩,P => cvqcPrivate1_useCNOTAdvance P split tracks 0 π s raw decoded
  | ⟨4,_⟩,P => cvqcPrivate1_useHAdvance P (0 : Fin 2) (1 : Fin 2) π s raw
  | ⟨5,_⟩,P => cvqcPrivate1_useControlAdvance P .z (0 : Fin 1) π s raw order cell
  | ⟨6,_⟩,P => cvqcPrivate1_useCNOTAdvance P split tracks 1 π s raw decoded
  | ⟨7,_⟩,P => cvqcPrivate1_useControlAdvance P .z (0 : Fin 1) π s raw order cell
  | ⟨8,_⟩,P => cvqcPrivate1_useCNOTAdvance P split tracks 2 π s raw decoded
  | ⟨9,_⟩,P => cvqcPrivate1_useHAdvance P (0 : Fin 2) (1 : Fin 2) π s raw

/-- Subsequent literal gadget feedback commutes with forgetting the
private bits of earlier gadgets. Its current selected read, key patch,
and authenticated decoded feedback have the original values. -/
theorem nativeCCZUseAdvance_forgetPrivateBefore {v ambient : ℕ} {roster : List Str}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (s : NativeCCZKeyState v) (raw : Str)
    (decoded order : Bool) (cell cells : ℕ) (h : cells ≤ cell) (stage : Fin 10)
    (P : NativeCCZPlacedUse v (cczUseReadRoleCount stage) (cczUseWriteRoleCount stage) ambient roster) :
    (nativeCCZUseAdvance split tracks π s raw decoded order cell stage P).map (NativeCCZKeyState.forgetPrivateBefore cells) =
      nativeCCZUseAdvance split tracks π (s.forgetPrivateBefore cells) raw decoded order cell stage P := by
  have hPrelude (t : Fin 10) (P : NativeCCZPlacedUse v (cczUseReadRoleCount t) (cczUseWriteRoleCount t) ambient roster) :
      (P.applyOpening t s).forgetPrivateBefore cells = P.applyOpening t (s.forgetPrivateBefore cells) := rfl
  fin_cases stage <;>
    simp only [nativeCCZUseAdvance,cvqcPrivate1_useHAdvance,cvqcPrivate1_useControlAdvance,cvqcPrivate1_useCNOTAdvance,NativeCCZPlacedUse.applyPatch]
  all_goals
    try rw [← hPrelude]
    rw [Option.map_map]
    apply congrArg (fun f => Option.map f _) (funext fun _ => ?_)
    first | exact NativeCCZKeyState.forgetPrivateBefore_writePads _ _ _ _
          | exact NativeCCZKeyState.forgetPrivateBefore_writeControl _ _ _ _ h

/-- The original use feedback depends on the physical read and write
slots and their effective keys, including keys changed by the prelude. -/
theorem nativeCCZUseAdvance_eq_of_placements_keys {v ambient : ℕ} {r₁ r₂ : List Str}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (s : NativeCCZKeyState v) (raw : Str)
    (decoded order : Bool) (cell : ℕ) (stage : Fin 10)
    (P : NativeCCZPlacedUse v (cczUseReadRoleCount stage) (cczUseWriteRoleCount stage) ambient r₁)
    (Q : NativeCCZPlacedUse v (cczUseReadRoleCount stage) (cczUseWriteRoleCount stage) ambient r₂)
    (hRead : P.read = Q.read) (hWrite : P.write = Q.write)
    (hReadKeys : ∀ z, P.readKeys z = Q.readKeys z) (hWriteKeys : ∀ z, P.writeKeys z = Q.writeKeys z) :
    nativeCCZUseAdvance split tracks π s raw decoded order cell stage P =
      nativeCCZUseAdvance split tracks π s raw decoded order cell stage Q := by
  have hPrelude : P.applyOpening stage s = Q.applyOpening stage s := by
    unfold NativeCCZPlacedUse.applyOpening
    rw [hRead,hReadKeys]
  fin_cases stage <;> simp only [nativeCCZUseAdvance,cvqcPrivate1_useHAdvance,cvqcPrivate1_useControlAdvance,cvqcPrivate1_useCNOTAdvance,
    NativeCCZPlacedUse.applyPatch,hWrite]
  all_goals
    try erw [hPrelude]
    erw [hReadKeys]
    try erw [hWriteKeys]
    try rfl

/-- Number of authenticated report packets consumed by the native
feedback at a given physical cut. The prelude's extra rows are untouched
by the strict decoder. -/
def nativeCCZUseFeedbackPackets (stage : Fin 10) : ℕ :=
  ![2,1,2,16,2,1,16,1,16,2] stage

/-- Every accepted native use transition has the full authenticated reply. -/
theorem nativeCCZUseAdvance_width_of_some {v ambient : ℕ} {roster : List Str}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (s : NativeCCZKeyState v) (decoded order : Bool) (cell : ℕ) (stage : Fin 10)
    (P : NativeCCZPlacedUse v (cczUseReadRoleCount stage) (cczUseWriteRoleCount stage) ambient roster)
    (raw : Str) (t : NativeCCZKeyState v)
    (h : nativeCCZUseAdvance split tracks π s raw decoded order cell stage P = some t) :
    nativeCCZUseFeedbackPackets stage*(3*7^v) ≤ raw.length := by
  have hH {rows : ℕ} (P : NativeCCZPlacedUse v rows 1 ambient roster) (a b : Fin rows) (s : NativeCCZKeyState v)
      (he : cvqcPrivate1_useHAdvance P a b π s raw = some t) : 2*(3*7^v) ≤ raw.length := by
    by_contra hShort
    simp [cvqcPrivate1_useHAdvance,nativeCCZAuthenticatedHKeys,hShort,NativeCCZPlacedUse.applyPatch] at he
  have hD {rows : ℕ} (P : NativeCCZPlacedUse v rows 0 ambient roster) (B : MeasurementBasis)
      (a : Fin rows) (s : NativeCCZKeyState v) (he : cvqcPrivate1_useControlAdvance P B a π s raw order cell = some t) :
      3*7^v ≤ raw.length := by
    by_contra hShort
    simp [cvqcPrivate1_useControlAdvance,nativeCCZAuthenticatedControl,hShort] at he
  have hC (P : NativeCCZPlacedUse v 16 5 ambient roster) (g : Fin 3)
      (he : cvqcPrivate1_useCNOTAdvance P split tracks g π s raw decoded = some t) : 16*(3*7^v) ≤ raw.length := by
    by_contra hShort
    simp [cvqcPrivate1_useCNOTAdvance,nativeCCZAuthenticatedControlledKeys,hShort,NativeCCZPlacedUse.applyPatch] at he
  fin_cases stage
  · exact hH P _ _ _ h
  · change 1*(3*7^v) ≤ raw.length
    rw [Nat.one_mul]
    exact hD P .x _ _ h
  · exact hH P _ _ _ h
  · exact hC P 0 h
  · exact hH P _ _ _ h
  · change 1*(3*7^v) ≤ raw.length
    rw [Nat.one_mul]
    exact hD P .z _ _ h
  · exact hC P 1 h
  · change 1*(3*7^v) ≤ raw.length
    rw [Nat.one_mul]
    exact hD P .z _ _ h
  · exact hC P 2 h
  · exact hH P _ _ _ h

private theorem cvqcPrivate1_feedbackPrefix_guard {n : ℕ} {raw other : Str} (h : raw.take n = other.take n) :
    n ≤ raw.length ↔ n ≤ other.length := by
  have he := congrArg List.length h
  simp only [List.length_take] at he
  omega

private theorem cvqcPrivate1_feedbackPrefix_word {n : ℕ} {raw other : Str} (h : raw.take n = other.take n) :
    (fun j : Fin n => raw.getD j.val false) = fun j => other.getD j.val false := by
  funext j
  have hej := congrArg (fun a : Str => a.getD j.val false) h
  simpa only [List.getD_eq_getElem?_getD,List.getElem?_take_of_lt j.isLt] using hej

/-- The literal CCZ state advance depends on exactly the authenticated
prefix of the original reply, including its short-reply guard. -/
theorem nativeCCZUseAdvance_prefix_congr {v ambient : ℕ} {roster : List Str}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (s : NativeCCZKeyState v) (decoded order : Bool) (cell : ℕ) (stage : Fin 10)
    (P : NativeCCZPlacedUse v (cczUseReadRoleCount stage) (cczUseWriteRoleCount stage) ambient roster)
    (raw other : Str)
    (hPrefix : raw.take (nativeCCZUseFeedbackPackets stage*(3*7^v)) =
      other.take (nativeCCZUseFeedbackPackets stage*(3*7^v))) :
    nativeCCZUseAdvance split tracks π s raw decoded order cell stage P =
      nativeCCZUseAdvance split tracks π s other decoded order cell stage P := by
  have hH {rows : ℕ} (keys : RegisterKeys v rows) (a b : Fin rows) (output : Pad (Positions v))
      (h : raw.take (2*(3*7^v)) = other.take (2*(3*7^v))) :
      nativeCCZAuthenticatedHKeys π keys a b output raw = nativeCCZAuthenticatedHKeys π keys a b output other := by
    unfold nativeCCZAuthenticatedHKeys
    rw [if_congr (cvqcPrivate1_feedbackPrefix_guard h) rfl rfl,cvqcPrivate1_feedbackPrefix_word h]
  have hC (g : Fin 3) (keys : RegisterKeys v 16) (out : RegisterKeys v 5)
      (h : raw.take (16*(3*7^v)) = other.take (16*(3*7^v))) :
      nativeCCZAuthenticatedControlledKeys split tracks g π keys out raw decoded =
        nativeCCZAuthenticatedControlledKeys split tracks g π keys out other decoded := by
    unfold nativeCCZAuthenticatedControlledKeys
    rw [if_congr (cvqcPrivate1_feedbackPrefix_guard h) rfl rfl,cvqcPrivate1_feedbackPrefix_word h]
  have hD (B : MeasurementBasis) (key : Pad (Positions v))
      (h : raw.take (3*7^v) = other.take (3*7^v)) :
      nativeCCZAuthenticatedControl B π key raw order = nativeCCZAuthenticatedControl B π key other order := by
    unfold nativeCCZAuthenticatedControl
    rw [if_congr (cvqcPrivate1_feedbackPrefix_guard h) rfl rfl]
    have hw : (fun j : Fin (1*(3*7^v)) => raw.getD j.val false) = fun j => other.getD j.val false :=
      cvqcPrivate1_feedbackPrefix_word (by simpa only [Nat.one_mul] using h)
    exact if_congr Iff.rfl (congrArg (fun input =>
      (B.decode v π key (nativeRawPacket (reports := 1) input 0)).map fun c => (c,xor c order)) hw) rfl
  have hUseH {reads : ℕ} (placed : NativeCCZPlacedUse v reads 1 ambient roster) (a b : Fin reads)
      (state : NativeCCZKeyState v)
      (h : raw.take (2*(3*7^v)) = other.take (2*(3*7^v))) :
      cvqcPrivate1_useHAdvance placed a b π state raw = cvqcPrivate1_useHAdvance placed a b π state other :=
    congrArg (placed.applyPatch state) (hH (placed.readKeys state) a b (placed.writeKeys state 0) h)
  have hUseC (placed : NativeCCZPlacedUse v 16 5 ambient roster) (g : Fin 3)
      (h : raw.take (16*(3*7^v)) = other.take (16*(3*7^v))) :
      cvqcPrivate1_useCNOTAdvance placed split tracks g π s raw decoded = cvqcPrivate1_useCNOTAdvance placed split tracks g π s other decoded :=
    congrArg (placed.applyPatch s) (hC g (placed.readKeys s) (placed.writeKeys s) h)
  have hUseD {reads : ℕ} (placed : NativeCCZPlacedUse v reads 0 ambient roster) (B : MeasurementBasis)
      (a : Fin reads) (state : NativeCCZKeyState v)
      (h : raw.take (1*(3*7^v)) = other.take (1*(3*7^v))) :
      cvqcPrivate1_useControlAdvance placed B a π state raw order cell = cvqcPrivate1_useControlAdvance placed B a π state other order cell :=
    congrArg (Option.map fun bits : Bool × Bool => state.writeControl cell [bits.1,bits.2])
      (hD B (placed.readKeys state a) (by simpa only [Nat.one_mul] using h))
  fin_cases stage
  · exact hUseH P (0 : Fin 6) (1 : Fin 6) (P.applyOpening 0 s) hPrefix
  · exact hUseD P .x (0 : Fin 2) (P.applyOpening 1 s) hPrefix
  · exact hUseH P (0 : Fin 2) (1 : Fin 2) s hPrefix
  · exact hUseC P 0 hPrefix
  · exact hUseH P (0 : Fin 2) (1 : Fin 2) s hPrefix
  · exact hUseD P .z (0 : Fin 1) s hPrefix
  · exact hUseC P 1 hPrefix
  · exact hUseD P .z (0 : Fin 1) s hPrefix
  · exact hUseC P 2 hPrefix
  · exact hUseH P (0 : Fin 2) (1 : Fin 2) s hPrefix

/-- The only control-cell writes occur on the three direct readouts.
All other cells retain their recorded original bits on a passing step. -/
theorem nativeCCZUseAdvance_control_at {v ambient : ℕ} {roster : List Str}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (stage : Fin 10) (P : NativeCCZPlacedUse v (cczUseReadRoleCount stage) (cczUseWriteRoleCount stage) ambient roster)
    (s q : NativeCCZKeyState v) (raw : Str) (decoded order : Bool) (cell j : ℕ)
    (hMiss : stage.val = 1 ∨ stage.val = 5 ∨ stage.val = 7 → cell ≠ j)
    (h : nativeCCZUseAdvance split tracks π s raw decoded order cell stage P = some q) :
    q.controls[j]? = s.controls[j]? := by
  have hPatch {reads writes : ℕ} (placed : NativeCCZPlacedUse v reads writes ambient roster)
      (above : NativeCCZKeyState v) (data : Option (RegisterKeys v writes))
      (he : placed.applyPatch above data = some q) : q.controls[j]? = above.controls[j]? := by
    obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp he
    rfl
  have hControl {reads : ℕ} (placed : NativeCCZPlacedUse v reads 0 ambient roster) (basis : MeasurementBasis)
      (r : Fin reads) (above : NativeCCZKeyState v) (hNe : cell ≠ j)
      (he : cvqcPrivate1_useControlAdvance placed basis r π above raw order cell = some q) : q.controls[j]? = above.controls[j]? := by
    obtain ⟨b,_,rfl⟩ := Option.map_eq_some_iff.mp he
    exact List.getElem?_set_ne hNe
  fin_cases stage
  · exact hPatch P (P.applyOpening 0 s) _ h
  · exact hControl P .x (0 : Fin 2) (P.applyOpening 1 s) (hMiss (Or.inl rfl)) h
  · exact hPatch P _ _ h
  · exact hPatch P _ _ h
  · exact hPatch P _ _ h
  · exact hControl P .z (0 : Fin 1) s (hMiss (Or.inr (Or.inl rfl))) h
  · exact hPatch P _ _ h
  · exact hControl P .z (0 : Fin 1) s (hMiss (Or.inr (Or.inr rfl))) h
  · exact hPatch P _ _ h
  · exact hPatch P _ _ h

/-- Feedback on one original native cut preserves the pad at any physical
slot outside the cut's read and write rows. -/
theorem nativeCCZUseAdvance_pad_away {v ambient : ℕ} {roster : List Str}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (stage : Fin 10) (P : NativeCCZPlacedUse v (cczUseReadRoleCount stage) (cczUseWriteRoleCount stage) ambient roster)
    (s q : NativeCCZKeyState v) (raw : Str) (decoded order : Bool) (cell j : ℕ)
    (hSize : s.pads.length = ambient) (hSlot : j < ambient)
    (hRead : ∀ r, packetKeyAddress P.read (by positivity) r ≠ j)
    (hWrite : ∀ r, packetKeyAddress P.write (by positivity) r ≠ j)
    (h : nativeCCZUseAdvance split tracks π s raw decoded order cell stage P = some q) :
    q.pads[j]? = s.pads[j]? := by
  have hKeep {rows : ℕ} (t : NativeCCZKeyState v) (hLen : t.pads.length = ambient)
      (place : Fin rows × Fin (3*7^v) ↪ Fin ambient) (keys : RegisterKeys v rows)
      (hAway : ∀ r, packetKeyAddress place (by positivity) r ≠ j) :
      (t.writePads (packetKeyAddress place (by positivity)) keys).pads[j]? = t.pads[j]? := by
    let addr := packetKeyAddress place (by positivity)
    let updated := t.writePads addr keys
    have hFit : j < t.pads.length := hLen ▸ hSlot
    have hNext : j < updated.pads.length := by rw [NativeCCZKeyState.writePads_length]; exact hFit
    change updated.pads[j]? = t.pads[j]?
    rw [List.getElem?_eq_getElem hNext,List.getElem?_eq_getElem hFit]
    exact congrArg some (nativePadSlotsWrite_retains addr _ _ j hFit hAway)
  have hPatch {reads writes : ℕ} (placed : NativeCCZPlacedUse v reads writes ambient roster)
      (above : NativeCCZKeyState v) (hLen : above.pads.length = ambient)
      (hAway : ∀ r, packetKeyAddress placed.write (by positivity) r ≠ j)
      (data : Option (RegisterKeys v writes)) (he : placed.applyPatch above data = some q) :
      q.pads[j]? = above.pads[j]? := by
    obtain ⟨keys,_,rfl⟩ := Option.map_eq_some_iff.mp he
    exact hKeep above hLen placed.write keys hAway
  have hControl {reads : ℕ} (placed : NativeCCZPlacedUse v reads 0 ambient roster) (basis : MeasurementBasis)
      (r : Fin reads) (above : NativeCCZKeyState v) (he : cvqcPrivate1_useControlAdvance placed basis r π above raw order cell = some q) :
      q.pads[j]? = above.pads[j]? := by
    obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp he
    rfl
  have hPrelude : (P.applyOpening stage s).pads[j]? = s.pads[j]? := hKeep s hSize P.read _ hRead
  have hPreludeSize : (P.applyOpening stage s).pads.length = ambient :=
    (NativeCCZKeyState.writePads_length s _ _).trans hSize
  fin_cases stage
  · exact (hPatch P (P.applyOpening 0 s) hPreludeSize hWrite _ h).trans hPrelude
  · exact (hControl P .x (0 : Fin 2) (P.applyOpening 1 s) h).trans hPrelude
  · exact hPatch P s hSize hWrite _ h
  · exact hPatch P s hSize hWrite _ h
  · exact hPatch P s hSize hWrite _ h
  · exact hControl P .z (0 : Fin 1) s h
  · exact hPatch P s hSize hWrite _ h
  · exact hControl P .z (0 : Fin 1) s h
  · exact hPatch P s hSize hWrite _ h
  · exact hPatch P s hSize hWrite _ h

/-- Exact runtime for a CCZ injection stage. Both the distillation tree and
each compiled target use can pass the same physical packet context. -/
theorem nativeCCZUseStageReplay_polytime (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {v ambient : ℕ} {roster : List Str} (stage : Fin 10)
      (P : NativeCCZPlacedUse v (cczUseReadRoleCount stage) (cczUseWriteRoleCount stage) ambient roster)
      (π : Equiv.Perm (Positions v)) (s : NativeCCZKeyState v) (raw : Str) (decoded order : Bool) (cell : ℕ),
      s.pads.length = ambient → cell < s.controls.length →
      f (tup [unary stage.val,tup [P.payload (cczUseReplyContext π raw decoded order) cell,s.verifierState.code]]) =
        encOpt ((nativeCCZUseAdvance split tracks π s raw decoded order cell stage P).map
          (NativeCCZVerifierState.code ∘ NativeCCZKeyState.verifierState)) := by
  obtain ⟨padArgs,hPadArgs,hPad⟩ := nativeCCZUseReplyArgs_polytime false
  obtain ⟨controlArgs,hControlArgs,hControl⟩ := nativeCCZUseReplyArgs_polytime true
  obtain ⟨h6,hH6,hh6⟩ := nativeCCZUseHadamardStep_polytime 6 0 1
  obtain ⟨h2,hH2,hh2⟩ := nativeCCZUseHadamardStep_polytime 2 0 1
  obtain ⟨directX,hDirectX,hx⟩ := nativeCCZUseDirectStep_polytime .x 2 0
  obtain ⟨directZ,hDirectZ,hz⟩ := nativeCCZUseDirectStep_polytime .z 1 0
  choose ctrl hCtrl hc using nativeCCZUseControlledStep_polytime split tracks
  obtain ⟨first,hFirst,hf⟩ := nativeCCZUsePreludedStep_polytime 0 (hH6.comp hPadArgs)
  obtain ⟨second,hSecond,hs⟩ := nativeCCZUsePreludedStep_polytime 1 (hDirectX.comp hControlArgs)
  let one : Fin 10 → Str → Str := ![first,second,h2 ∘ padArgs,ctrl 0 ∘ padArgs,h2 ∘ padArgs,
    directZ ∘ controlArgs,ctrl 1 ∘ padArgs,directZ ∘ controlArgs,ctrl 2 ∘ padArgs,h2 ∘ padArgs]
  have hOne (j : Fin 10) : PolyTimeComputable (one j) := by
    fin_cases j
    · exact hFirst
    · exact hSecond
    · exact hH2.comp hPadArgs
    · exact (hCtrl 0).comp hPadArgs
    · exact hH2.comp hPadArgs
    · exact hDirectZ.comp hControlArgs
    · exact (hCtrl 1).comp hPadArgs
    · exact hDirectZ.comp hControlArgs
    · exact (hCtrl 2).comp hPadArgs
    · exact hH2.comp hPadArgs
  obtain ⟨lookup,hLookup,hl⟩ := unaryTupleLookup_polytime
  choose pair hPair hp using (fun j : Fin 2 => tupField_polytime j)
  let cs (w : Str) := tup (List.ofFn fun j => one j (pair 1 w))
  have hCs : PolyTimeComputable cs := by
    have h := tuple_polytime (List.ofFn fun j => one j ∘ pair 1) (fun g hg => by
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hg
      exact (hOne j).comp (hPair 1))
    simpa only [cs,List.map_ofFn,Function.comp_def] using h
  refine ⟨fun w => lookup (tup [pair 0 w,cs w]),hLookup.comp ((hPair 0).tup2 hCs),?_⟩
  intro v ambient roster stage P π s raw decoded order cell hLen hIndex
  let ctx := cczUseReplyContext π raw decoded order
  let payload := P.payload ctx cell
  let request := tup [payload,s.verifierState.code]
  let w := tup [unary stage.val,request]
  have h0 : pair 0 w = unary stage.val := hp 0 ![unary stage.val,request]
  have h1 : pair 1 w = request := hp 1 ![unary stage.val,request]
  have hCs' : cs w = tup (List.ofFn fun j => one j request) := by
    change tup (List.ofFn fun j => one j (pair 1 w)) = _
    rw [h1]
  change lookup (tup [pair 0 w,cs w]) = _
  rw [h0,hCs',hl _ _ (by simp),List.getElem_ofFn]
  have hPost (t : Fin 10) (W : ℕ) (B : NativeCCZPlacedUse v (cczUseReadRoleCount t) W ambient roster) :
      (B.applyOpening t s).pads.length = ambient := (s.writePads_length _ _).trans hLen
  fin_cases stage
  · change first request = _
    rw [show first request = h6 (padArgs (tup [P.payload ctx cell,(P.applyOpening 0 s).verifierState.code])) from hf P ctx cell s hLen,hPad]
    exact hh6 P π (P.applyOpening 0 s) raw decoded order (hPost 0 1 P)
  · change second request = _
    rw [show second request = directX (controlArgs (tup [P.payload ctx cell,(P.applyOpening 1 s).verifierState.code])) from hs P ctx cell s hLen,hControl]
    rw [if_pos rfl]
    have he := hx P π (P.applyOpening 1 s) raw decoded order cell (hPost 1 0 P) hIndex
    change directX (P.controlInput ctx (P.applyOpening 1 s) cell) = _ at he
    rw [he]
    simp only [nativeCCZUseAdvance,cvqcPrivate1_useControlAdvance,Option.map_map,Function.comp_def]
    rfl
  · change h2 (padArgs request) = _
    rw [show padArgs request = P.input ctx s from hPad P ctx cell s]
    exact hh2 P π s raw decoded order hLen
  · change ctrl 0 (padArgs request) = _
    rw [show padArgs request = P.input ctx s from hPad P ctx cell s]
    exact hc 0 P π s raw decoded order hLen
  · change h2 (padArgs request) = _
    rw [show padArgs request = P.input ctx s from hPad P ctx cell s]
    exact hh2 P π s raw decoded order hLen
  · change directZ (controlArgs request) = _
    rw [show controlArgs request = P.controlInput ctx s cell from hControl P ctx cell s]
    have he := hz P π s raw decoded order cell hLen hIndex
    change directZ (P.controlInput ctx s cell) = _ at he
    rw [he]
    simp only [nativeCCZUseAdvance,cvqcPrivate1_useControlAdvance,Option.map_map,Function.comp_def]
    rfl
  · change ctrl 1 (padArgs request) = _
    rw [show padArgs request = P.input ctx s from hPad P ctx cell s]
    exact hc 1 P π s raw decoded order hLen
  · change directZ (controlArgs request) = _
    rw [show controlArgs request = P.controlInput ctx s cell from hControl P ctx cell s]
    have he := hz P π s raw decoded order cell hLen hIndex
    change directZ (P.controlInput ctx s cell) = _ at he
    rw [he]
    simp only [nativeCCZUseAdvance,cvqcPrivate1_useControlAdvance,Option.map_map,Function.comp_def]
    rfl
  · change ctrl 2 (padArgs request) = _
    rw [show padArgs request = P.input ctx s from hPad P ctx cell s]
    exact hc 2 P π s raw decoded order hLen
  · change h2 (padArgs request) = _
    rw [show padArgs request = P.input ctx s from hPad P ctx cell s]
    exact hh2 P π s raw decoded order hLen

end QSampVerif.TriorthogonalCCZ

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolCCZNodeReplyContext


set_option autoImplicit false
set_option maxHeartbeats 1550000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms.Complexity TrapCode HonestSourceEval UnaryTupleArithmetic

/-- Direct stages and their following controlled CNOT use the same
chronological private control cell. The H stages ignore its contents. -/
def cczUseControlGroup (s : Fin 10) : Fin 3 := ![0,0,0,0,0,1,1,2,2,0] s

def cczNodeReplyContext {v : ℕ} (π : Equiv.Perm (Positions v)) (raw : Str)
    (roster : List Str) (placed : Str) (state : NativeCCZVerifierState)
    (node base : ℕ) (orders : List Bool) : Str :=
  tup [unary (3*7^v),tup roster,placed,cczStaticReplyContext π raw,state.code,
    unary node,unary base,tup (orders.map fun b => [b])]

private theorem cvqcPrivate2_nativeCCZUseCutAddress_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (i : Fin 14) (s : Fin 10),
      f (unary ((finProdFinEquiv : Fin 14 × Fin 10 ≃ Fin 140) (i,s)).val) =
        tup [unary i.val,unary s.val,unary (cczUseControlGroup s).val] := by
  let k := argument (0 : Fin 1)
  let child := UnaryVariableDivision.div k (constant 10)
  let stage := sub k (mul child (constant 10))
  obtain ⟨coordinates,hCoordinates,hc⟩ := repack_polytime
    (![fun a : Fin 1 → ℕ => a 0/10,fun a => a 0-a 0/10*10] : Fin 2 → (Fin 1 → ℕ) → ℕ)
    (by intro j; fin_cases j; exact child; exact stage)
  obtain ⟨lookup,hLookup,hl⟩ := unaryTupleLookup_polytime
  choose pair hPair hp using (fun j : Fin 2 => tupField_polytime j)
  let groups := List.ofFn (fun j : Fin 10 => unary (cczUseControlGroup j).val)
  let fixed := StringTransducers.rewriteBits (tup groups) [] (fun _ => [])
  have hFixed : PolyTimeComputable fixed := StringTransducers.rewriteBits_polytime ..
  let cut := coordinates ∘ selfDelim
  have hCut : PolyTimeComputable cut := hCoordinates.comp StringTransducers.selfDelim_polytime
  let readChild := pair 0 ∘ cut
  let readStage := pair 1 ∘ cut
  have hChild : PolyTimeComputable readChild := (hPair 0).comp hCut
  have hStage : PolyTimeComputable readStage := (hPair 1).comp hCut
  let group (w : Str) := lookup (tup [readStage w,fixed w])
  have hGroup : PolyTimeComputable group := hLookup.comp (hStage.tup2 hFixed)
  refine ⟨fun w => tup [readChild w,readStage w,group w],tuple_polytime [readChild,readStage,group] ?_,?_⟩
  · intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hChild
    · exact hStage
    · exact hGroup
  intro i s
  let ix := ((finProdFinEquiv : Fin 14 × Fin 10 ≃ Fin 140) (i,s)).val
  let w := unary ix
  have hIx : ix = s.val+10*i.val := rfl
  have hs := s.isLt
  have hD : ix/10 = i.val := by omega
  have hR : ix-ix/10*10 = s.val := by omega
  have hAt : cut w = tup [unary i.val,unary s.val] := by
    have hI : selfDelim w = input (![ix] : Fin 1 → ℕ) := by simp [w,input,tup]
    change coordinates (selfDelim w) = _
    rw [hI,hc]
    change tup [unary (ix/10),unary (ix-ix/10*10)] = _
    rw [hR,hD]
  have h1 : readChild w = unary i.val := (congrArg (pair 0) hAt).trans (hp 0 ![unary i.val,unary s.val])
  have h2 : readStage w = unary s.val := (congrArg (pair 1) hAt).trans (hp 1 ![unary i.val,unary s.val])
  have hFixed' : fixed w = tup groups := by simp [fixed,StringTransducers.rewriteBits]
  have hGroup' : group w = unary (cczUseControlGroup s).val := by
    change lookup (tup [readStage w,fixed w]) = _
    rw [h2,hFixed',hl _ _ (by simp [groups]),List.getElem_ofFn]
  change tup [readChild w,readStage w,group w] = _
  rw [h1,h2,hGroup']

/-- Repack one original child/cut and its private control inputs for the
uniform ten-stage authenticated reply compiler. -/
theorem nativeCCZUseReplyPayloadFromNode_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {v ambient writes : ℕ} {roster : List Str} (i : Fin 14) (stage : Fin 10)
      (P : NativeCCZPlacedUse v (cczUseReadRoleCount stage) writes ambient roster)
      (π : Equiv.Perm (Positions v)) (raw : Str) (state : NativeCCZKeyState v)
      (node base : ℕ) (orders : List Bool),
      let g := cczUseControlGroup stage
      let s := state.verifierState
      let cell := NativeCCZVerifierState.controlIndex node i g
      let decoded := s.privateControl node i g
      let order := orders.getD (cczUseControlJob base i g) false
      cell < s.controls.length → cczUseControlJob base i g < orders.length → (∀ w ∈ s.controls,w.length ≤ 2) →
      f (tup [unary ((finProdFinEquiv : Fin 14 × Fin 10 ≃ Fin 140) (i,stage)).val,
        cczNodeReplyContext π raw roster P.code s node base orders]) =
        tup [unary stage.val,tup [P.payload (cczUseReplyContext π raw decoded order) cell,s.code]] := by
  obtain ⟨address,hAddress,ha⟩ := cvqcPrivate2_nativeCCZUseCutAddress_polytime
  obtain ⟨control,hControl,hc⟩ := nativeCCZControlInputs_polytime
  choose pair hPair hp using (fun j : Fin 2 => tupField_polytime j)
  choose field hField hF using (fun j : Fin 8 => tupField_polytime j)
  choose pos hPos hP using (fun j : Fin 3 => tupField_polytime j)
  let cut (j : Fin 3) := pos j ∘ address ∘ pair 0
  have hCut (j : Fin 3) : PolyTimeComputable (cut j) := (hPos j).comp (hAddress.comp (hPair 0))
  let fieldAt (j : Fin 8) := field j ∘ pair 1
  have hFieldAt (j : Fin 8) : PolyTimeComputable (fieldAt j) := (hField j).comp (hPair 1)
  let coords (w : Str) := tup [fieldAt 5 w,fieldAt 6 w,cut 0 w,cut 2 w]
  have hCoords : PolyTimeComputable coords := by
    apply tuple_polytime [fieldAt 5,fieldAt 6,cut 0,cut 2]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact hFieldAt 5
    · exact hFieldAt 6
    · exact hCut 0
    · exact hCut 2
  let keyInfo (w : Str) := control (tup [coords w,fieldAt 4 w,fieldAt 7 w])
  have hKeyInfo : PolyTimeComputable keyInfo := by
    apply hControl.comp
    apply tuple_polytime [coords,fieldAt 4,fieldAt 7]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hCoords
    · exact hFieldAt 4
    · exact hFieldAt 7
  let bit (j : Fin 3) := pos j ∘ keyInfo
  have hBit (j : Fin 3) : PolyTimeComputable (bit j) := (hPos j).comp hKeyInfo
  let reply (w : Str) := tup [fieldAt 3 w,bit 1 w,bit 2 w]
  have hReply : PolyTimeComputable reply := by
    apply tuple_polytime [fieldAt 3,bit 1,bit 2]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hFieldAt 3
    · exact hBit 1
    · exact hBit 2
  let payload (w : Str) := tup [fieldAt 0 w,fieldAt 1 w,fieldAt 2 w,reply w,bit 0 w]
  have hPayload : PolyTimeComputable payload := by
    apply tuple_polytime [fieldAt 0,fieldAt 1,fieldAt 2,reply,bit 0]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact hFieldAt 0
    · exact hFieldAt 1
    · exact hFieldAt 2
    · exact hReply
    · exact hBit 0
  refine ⟨fun w => tup [cut 1 w,tup [payload w,fieldAt 4 w]],(hCut 1).tup2 (hPayload.tup2 (hFieldAt 4)),?_⟩
  intro v ambient writes roster i stage P π raw state node base orders g s cell decoded order hCell hOrder hWidth
  let idx := unary ((finProdFinEquiv : Fin 14 × Fin 10 ≃ Fin 140) (i,stage)).val
  let con := cczNodeReplyContext π raw roster P.code s node base orders
  let w := tup [idx,con]
  let a : Fin 8 → Str := ![unary (3*7^v),tup roster,P.code,cczStaticReplyContext π raw,s.code,
    unary node,unary base,tup (orders.map fun b => [b])]
  let b : Fin 3 → Str := ![unary i.val,unary stage.val,unary g.val]
  have h1 : pair 1 w = con := hp 1 ![idx,con]
  have hA (j : Fin 8) : fieldAt j w = a j := (congrArg (field j) h1).trans (hF j a)
  have hAddress' : address (pair 0 w) = tup (List.ofFn b) :=
    (congrArg address (hp 0 ![idx,con])).trans (ha i stage)
  have hB (j : Fin 3) : cut j w = b j := (congrArg (pos j) hAddress').trans (hP j b)
  have hCoords' : coords w = tup [unary node,unary base,unary i.val,unary g.val] := by
    change tup [fieldAt 5 w,fieldAt 6 w,cut 0 w,cut 2 w] = _
    rw [hA,hA,hB,hB]
    rfl
  have hKey : keyInfo w = tup [unary cell,[decoded],[order]] := by
    change control (tup [coords w,fieldAt 4 w,fieldAt 7 w]) = _
    rw [hCoords',hA,hA]
    exact hc node base i g s orders hCell hOrder hWidth
  have hBit' (j : Fin 3) : bit j w = (![unary cell,[decoded],[order]] : Fin 3 → Str) j :=
    (congrArg (pos j) hKey).trans (hP j ![unary cell,[decoded],[order]])
  have hReply' : reply w = cczUseReplyContext π raw decoded order := by
    change tup [fieldAt 3 w,bit 1 w,bit 2 w] = _
    rw [hA,hBit',hBit']
    rfl
  have hPayload' : payload w = P.payload (cczUseReplyContext π raw decoded order) cell := by
    change tup [fieldAt 0 w,fieldAt 1 w,fieldAt 2 w,reply w,bit 0 w] = _
    rw [hA,hA,hA,hReply',hBit']
    rfl
  change tup [cut 1 w,tup [payload w,fieldAt 4 w]] = _
  rw [hB,hPayload',hA]
  rfl

end QSampVerif.TriorthogonalCCZ

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolCCZTypedPlacedContext


set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace QSampVerif.TriorthogonalCCZ

open HonestSourceEval

namespace CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
    (P : CCZGlobalPreparationLayout v depth ambient before after)

/-- Give the verifier's typed replay exactly the global physical roles and
original accepted key origins emitted by the public packet-context compiler. -/
noncomputable def typedPacketContext {reads writes : ℕ}
    (read : Fin reads ↪ CCZTreePacket depth) (write : Fin writes ↪ CCZTreePacket depth)
    (hDigits : ∀ k ∈ P.keys, k.length ≤ 2) : NativeCCZPlacedUse v reads writes ambient P.roster :=
  ⟨CCZTreeNode.placePackets read P.place,CCZTreeNode.placePackets write P.place,
    fun r => P.originalPacketKey (read r) hDigits,fun r => P.originalPacketKey (write r) hDigits⟩

theorem typedPacketContext_code {reads writes : ℕ}
    (read : Fin reads ↪ CCZTreePacket depth) (write : Fin writes ↪ CCZTreePacket depth)
    (hDigits : ∀ k ∈ P.keys, k.length ≤ 2) :
    (P.typedPacketContext read write hDigits).code = P.packetContext read write := by
  unfold typedPacketContext NativeCCZPlacedUse.code cczPlacedKeyContext packetContext cczOriginWords
  simp only [P.originalPacketKey_code]

private theorem cvqcPrivate3_packetContext_castWrite {reads a b : ℕ} (h : b = a)
    (read : Fin reads ↪ CCZTreePacket depth) (write : Fin a ↪ CCZTreePacket depth) :
    P.packetContext read ((finCongr h).toEmbedding.trans write) = P.packetContext read write := by
  cases h
  rfl

/-- The literal circuit and the complete private replay use the same
ten placement charts, including the four-member-plus-correction cuts. -/
noncomputable def typedUseContext (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (node : CCZTreeNode depth) (member : CCZPublicMembers depth) (i : Fin 14) (stage : Fin 10)
    (hDigits : ∀ k ∈ P.keys, k.length ≤ 2) :
    NativeCCZPlacedUse v (cczUseReadRoleCount stage) (cczUseWriteRoleCount stage) ambient P.roster :=
  P.typedPacketContext (node.readRole member split tracks i stage)
    ((finCongr (cczUseWriteRoleCount_eq tracks i stage).symm).toEmbedding.trans
      (node.updateRole member tracks i stage)) hDigits

theorem typedUseContext_code (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (node : CCZTreeNode depth) (member : CCZPublicMembers depth) (i : Fin 14) (stage : Fin 10)
    (hDigits : ∀ k ∈ P.keys, k.length ≤ 2) :
    (P.typedUseContext split tracks node member i stage hDigits).code =
      P.packetContext (node.readRole member split tracks i stage) (node.updateRole member tracks i stage) := by
  unfold typedUseContext
  rw [P.typedPacketContext_code,P.cvqcPrivate3_packetContext_castWrite]

end CCZGlobalPreparationLayout

end QSampVerif.TriorthogonalCCZ

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolCCZTypedNodeReplay


set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms.Complexity HonestSourceEval TrapCode PauliBinary UnaryTupleArithmetic

namespace CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
    (P : CCZGlobalPreparationLayout v depth ambient before after)

theorem controlJob_lt_roster (node : CCZTreeNode depth) (i : Fin 14) (g : Fin 3) :
    cczUseControlJob (firstNodeJob before node) i g < P.roster.length := by
  let e : Distillation.GadgetEndpoint 2 := ((false,false,0),0)
  let q := cczPreparedAuxPacketEquiv (CCZNodeAuxPacket.gadget i g e)
  rw [P.roster_length,← cczUseControlJob_eq (firstNodeJob before node) depth i g e]
  change firstNodeJob before node+q.job.val < (cczGlobalJobs depth before after).length
  have h := (cczGlobalAuxJob before after node q).isLt
  rw [cczGlobalAuxJob_val] at h
  exact h

/-- The actual verifier transition for any local round of the published
fourteen-ary distillation schedule. It uses current pad state and the
original secret orders of the same selected preparation records. -/
noncomputable def roundAdvance (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (node : CCZTreeNode depth) (first : ℕ) (π : Equiv.Perm (Positions v)) (orders : List Bool)
    (hDigits : ∀ k ∈ P.keys,k.length ≤ 2) (k : Fin cczDistillationNodeRounds) (raw : Str) (s : NativeCCZKeyState v) :
    Option (NativeCCZKeyState v) :=
  let member := cczStateMembers first s.verifierState
  match cczDistillationRoundAt k with
  | .outerEncoder =>
    let chart := P.typedPacketContext (cczEncoderPacket node) (cczEncoderPacket node) hDigits
    chart.applyPatch s (some (runThreeBlockCnotKeys outerEncoderGates (chart.readKeys s)))
  | .use i stage =>
    let chart := P.typedUseContext split tracks node member i stage hDigits
    let g := cczUseControlGroup stage
    let absolute := first+(cczTreeNodeOrdinal node).val
    let cell := NativeCCZVerifierState.controlIndex absolute i g
    let decoded := s.verifierState.privateControl absolute i g
    let order := orders.getD (cczUseControlJob (firstNodeJob before node) i g) false
    nativeCCZUseAdvance split tracks π s raw decoded order cell stage chart
  | .syndrome =>
    let chart := P.typedPacketContext (node.syndromePacket member) (node.decoderInputPacket member) hDigits
    chart.applyPatch s (nativeCCZAuthenticatedSyndromeKeys π (chart.readKeys s) raw)
  | .outerDecoder =>
    let chart := P.typedPacketContext (node.decoderInputPacket member) (node.decoderInputPacket member) hDigits
    chart.applyPatch s (some (runThreeBlockCnotKeys outerDecoderGates (chart.readKeys s)))
  | .decoderH j =>
    let chart := P.typedPacketContext (cczDecoderHKeyPacket node member j) (cczDecoderHRecipient node j) hDigits
    chart.applyPatch s (nativeCCZAuthenticatedHKeys π (chart.readKeys s) 0 1 (chart.readKeys s 2) raw)

end CCZGlobalPreparationLayout

private theorem cvqcPrivate4_nativeCCZFixedReplyInput_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {v reads writes ambient : ℕ} {roster : List Str} (chart : NativeCCZPlacedUse v reads writes ambient roster)
      (π : Equiv.Perm (Positions v)) (raw : Str) (node base : ℕ) (orders : List Bool) (s : NativeCCZKeyState v),
      f (cczNodeReplyContext π raw roster chart.code s.verifierState node base orders) = chart.input (cczStaticReplyContext π raw) s := by
  choose field hField hF using (fun j : Fin 8 => tupField_polytime j)
  let fs := [field 0,field 1,field 2,field 3,field 4]
  refine ⟨fun w => tup (fs.map fun f => f w),tuple_polytime fs ?_,?_⟩
  · intro f hf
    simp only [fs,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl <;> exact hField _
  intro v reads writes ambient roster chart π raw node base orders s
  let a : Fin 8 → Str := ![unary (3*7^v),tup roster,chart.code,cczStaticReplyContext π raw,s.verifierState.code,
    unary node,unary base,tup (orders.map fun b => [b])]
  let w := tup (List.ofFn a)
  have hA (j : Fin 8) : field j w = a j := hF j a
  change tup [field 0 w,field 1 w,field 2 w,field 3 w,field 4 w] = _
  rw [hA,hA,hA,hA,hA]
  rfl

/-- Run every original node reply through the actual physical packet
context of the same local round, including the literal cut and gadget order. -/
theorem nativeCCZTypedNodeReplay_polytime (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {v depth ambient : ℕ} {before after : List PreparationTreeKind}
      (P : CCZGlobalPreparationLayout v depth ambient before after) (node : CCZTreeNode depth) (first : ℕ)
      (π : Equiv.Perm (Positions v)) (orders : List Bool) (hDigits : ∀ d ∈ P.keys,d.length ≤ 2)
      (k : Fin cczDistillationNodeRounds) (raw : Str) (s : NativeCCZKeyState v),
      s.pads.length = ambient → 42*(first+cczDistillationNodes depth) ≤ s.controls.length →
      (∀ c ∈ s.controls,c.length ≤ 2) → orders.length = P.roster.length →
      let member := cczStateMembers first s.verifierState
      let chart := P.roundPacketContext split tracks node member k
      let con := cczNodeReplyContext π raw P.roster chart s.verifierState (first+(cczTreeNodeOrdinal node).val)
        (CCZGlobalPreparationLayout.firstNodeJob before node) orders
      f (tup [unary k.val,con]) = encOpt ((P.roundAdvance split tracks node first π orders hDigits k raw s).map
        (NativeCCZVerifierState.code ∘ NativeCCZKeyState.verifierState)) := by
  obtain ⟨encode,hEncode,he⟩ := nativeCCZStaticCliffordStep_polytime nativeOuterEncoderKeys_polytime
  obtain ⟨syndrome,hSyndrome,hq⟩ := nativeCCZStaticSyndromeStep_polytime
  obtain ⟨decode,hDecode,hd⟩ := nativeCCZStaticCliffordStep_polytime nativeOuterDecoderKeys_polytime
  obtain ⟨readH,hReadH,hh⟩ := nativeCCZStaticHadamardStep_polytime
  obtain ⟨use,hUse,hu⟩ := nativeCCZUseStageReplay_polytime split tracks
  obtain ⟨args,hArgs,ha⟩ := nativeCCZUseReplyPayloadFromNode_polytime
  obtain ⟨fixed,hFixed,hf⟩ := cvqcPrivate4_nativeCCZFixedReplyInput_polytime
  obtain ⟨dispatch,hDispatch,hD⟩ := nativeCCZNodeDispatcher_polytime hEncode (hUse.comp hArgs) hSyndrome hDecode
    (finishH := fun _ => readH) (fun _ => hReadH)
  choose pair hPair hp using (fun j : Fin 2 => tupField_polytime j)
  let inputs (w : Str) := tup [pair 0 w,fixed (pair 1 w),pair 1 w]
  have hInputs : PolyTimeComputable inputs := by
    apply tuple_polytime [pair 0,fixed ∘ pair 1,pair 1]
    intro f hf'
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf'
    rcases hf' with rfl | rfl | rfl
    · exact hPair 0
    · exact hFixed.comp (hPair 1)
    · exact hPair 1
  refine ⟨dispatch ∘ inputs,hDispatch.comp hInputs,?_⟩
  intro v depth ambient before after P node first π orders hDigits k raw s hLen hCapacity hControls hOrders member chart con
  let abs := first+(cczTreeNodeOrdinal node).val
  let base := CCZGlobalPreparationLayout.firstNodeJob before node
  let context := cczStaticReplyContext π raw
  let w := tup [unary k.val,con]
  have h0 : pair 0 w = unary k.val := hp 0 ![unary k.val,con]
  have h1 : pair 1 w = con := hp 1 ![unary k.val,con]
  have hAt {r t : ℕ} (q : NativeCCZPlacedUse v r t ambient P.roster) (hCode : chart = q.code) :
      fixed con = q.input context s := by
    have hc : con = cczNodeReplyContext π raw P.roster q.code s.verifierState abs base orders := by
      change cczNodeReplyContext π raw P.roster chart s.verifierState abs base orders = _
      rw [hCode]
    rw [hc]
    exact hf q π raw abs base orders s
  change dispatch (tup [pair 0 w,fixed (pair 1 w),pair 1 w]) = _
  rw [h0,h1,hD]
  generalize hK : cczDistillationRoundAt k = branch
  have hChart : chart = P.roundPacketContext split tracks node member k := rfl
  cases branch with
  | outerEncoder =>
    let q := P.typedPacketContext (cczEncoderPacket node) (cczEncoderPacket node) hDigits
    have hx : chart = q.code := by
      rw [hChart,CCZGlobalPreparationLayout.roundPacketContext,hK,P.typedPacketContext_code]
    rw [hAt q hx,he q π s raw hLen]
    unfold CCZGlobalPreparationLayout.roundAdvance
    rw [hK]
  | use i stage =>
    let q := P.typedUseContext split tracks node member i stage hDigits
    let g := cczUseControlGroup stage
    let cell := NativeCCZVerifierState.controlIndex abs i g
    let decoded := s.verifierState.privateControl abs i g
    let order := orders.getD (cczUseControlJob base i g) false
    have hx : chart = q.code := by
      rw [hChart,CCZGlobalPreparationLayout.roundPacketContext,hK,P.typedUseContext_code]
    have hy : con = cczNodeReplyContext π raw P.roster q.code s.verifierState abs base orders := by
      change cczNodeReplyContext π raw P.roster chart s.verifierState abs base orders = _
      rw [hx]
    have hAbs : abs+1 ≤ first+cczDistillationNodes depth := by
      have hn := (cczTreeNodeOrdinal node).isLt
      dsimp [abs]
      omega
    have hCell : cell < s.controls.length := by
      have h := NativeCCZVerifierState.controlIndex_lt (node := abs) (nodes := abs+1) (by omega) i g
      exact h.trans_le ((Nat.mul_le_mul_left 42 hAbs).trans hCapacity)
    have hOrder : cczUseControlJob base i g < orders.length := hOrders.symm ▸ P.controlJob_lt_roster node i g
    change use (args (tup [unary ((finProdFinEquiv : Fin 14 × Fin 10 ≃ Fin 140) (i,stage)).val,con])) = _
    rw [hy,ha i stage q π raw s abs base orders hCell hOrder hControls,hu stage q π s raw decoded order cell hLen hCell]
    unfold CCZGlobalPreparationLayout.roundAdvance
    rw [hK]
  | syndrome =>
    let q := P.typedPacketContext (node.syndromePacket member) (node.decoderInputPacket member) hDigits
    have hx : chart = q.code := by
      rw [hChart,CCZGlobalPreparationLayout.roundPacketContext,hK,P.typedPacketContext_code]
    rw [hAt q hx,hq q π s raw hLen]
    unfold CCZGlobalPreparationLayout.roundAdvance
    rw [hK]
  | outerDecoder =>
    let q := P.typedPacketContext (node.decoderInputPacket member) (node.decoderInputPacket member) hDigits
    have hx : chart = q.code := by
      rw [hChart,CCZGlobalPreparationLayout.roundPacketContext,hK,P.typedPacketContext_code]
    rw [hAt q hx,hd q π s raw hLen]
    unfold CCZGlobalPreparationLayout.roundAdvance
    rw [hK]
  | decoderH j =>
    let q := P.typedPacketContext (cczDecoderHKeyPacket node member j) (cczDecoderHRecipient node j) hDigits
    have hx : chart = q.code := by
      rw [hChart,CCZGlobalPreparationLayout.roundPacketContext,hK,P.typedPacketContext_code]
    rw [hAt q hx,hh q π s raw hLen]
    unfold CCZGlobalPreparationLayout.roundAdvance
    rw [hK]

end QSampVerif.TriorthogonalCCZ

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeHonestSecondUse


set_option autoImplicit false
set_option maxRecDepth 5100
set_option maxHeartbeats 4600000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection

namespace CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth) (i : Fin 14)

noncomputable def secondUseWorkingPlace : Fin 6 × Fin (3*7^v) ↪ Fin ambient :=
  CCZTreeNode.placePackets (node.useAfterFirstH member i) P.place

noncomputable def secondUseReadPlace : Fin 1 × Fin (3*7^v) ↪ Fin ambient where
  toFun p := P.secondUseWorkingPlace node member i (5,p.2)
  inj' := fun _ _ h => Prod.ext (Subsingleton.elim _ _)
    (congrArg (Prod.snd : Fin 6 × Fin (3*7^v) → Fin (3*7^v)) ((P.secondUseWorkingPlace node member i).injective h))

private theorem cvqcPrivate5_secondUseReadPlace_eq (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) :
    (cczUseReadSplit 1).selected (P.useReadPlace node member split tracks i 1) = P.secondUseReadPlace node member i := by
  apply Function.Embedding.ext
  rintro ⟨r,j⟩
  change Fin 1 at r
  rw [Subsingleton.elim r 0]
  rfl

theorem secondUseRead_placement (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) :
    (cczUseReadSplit 1).selected (P.useReadPlace node member split tracks i 1) = P.secondUseReadPlace node member i :=
  P.cvqcPrivate5_secondUseReadPlace_eq node member i split tracks

private theorem cvqcPrivate5_secondUseRead_off (r : Fin 5) (j : Fin (3*7^v)) :
    P.secondUseWorkingPlace node member i (r.castSucc,j) ∉ Set.range (P.secondUseReadPlace node member i) := by
  rintro ⟨⟨a,k⟩,h⟩
  change P.secondUseWorkingPlace node member i (5,k) = _ at h
  exact Fin.castSucc_ne_last r (congrArg Prod.fst ((P.secondUseWorkingPlace node member i).injective h)).symm

/-- The complete old working basis after the first H, with the measured
trailing packet ready to be removed. -/
noncomputable def secondUseWorkingFiberBase (r : AmbientPacketReference (P.secondUseWorkingPlace node member i)) : Qubits ambient :=
  (ambientPacketBasis (P.secondUseWorkingPlace node member i)).symm (0,r)

noncomputable def secondUseReadFiberBase (r : AmbientPacketReference (P.secondUseReadPlace node member i)) : Qubits ambient :=
  (ambientPacketBasis (P.secondUseReadPlace node member i)).symm (0,r)

noncomputable def secondUseRemaining (x : Qubits ambient) : RegisterBasis v 5 :=
  fun j => (ambientPacketBasis (P.secondUseWorkingPlace node member i) x).1 j.castSucc

private theorem cvqcPrivate5_secondUseRemaining_fiber (x : Qubits ambient) :
    P.secondUseRemaining node member i (P.secondUseReadFiberBase node member i
      (ambientPacketBasis (P.secondUseReadPlace node member i) x).2) = P.secondUseRemaining node member i x := by
  let q := P.secondUseReadPlace node member i
  let z := P.secondUseReadFiberBase node member i (ambientPacketBasis q x).2
  have hz : ambientPacketBasis q z = (0,(ambientPacketBasis q x).2) := Equiv.apply_symm_apply _ _
  funext r p
  unfold secondUseRemaining
  rw [ambientPacketBasis_used,ambientPacketBasis_used]
  let k := P.secondUseWorkingPlace node member i (r.castSucc,finProdFinEquiv p)
  have hh := ambientPacketBasis_unused q z ⟨k,P.cvqcPrivate5_secondUseRead_off node member i r (finProdFinEquiv p)⟩
  rw [hz] at hh
  exact congrArg packetBit hh.symm

private theorem cvqcPrivate5_secondUseWorking_snoc (x : Qubits ambient) :
    (ambientPacketBasis (P.secondUseWorkingPlace node member i) x).1 = Fin.snoc (P.secondUseRemaining node member i x)
      ((ambientPacketBasis (P.secondUseReadPlace node member i) x).1 0) := by
  funext j
  refine Fin.lastCases ?_ (fun k => ?_) j
  · rw [Fin.snoc_last]
    rfl
  · rw [Fin.snoc_castSucc]
    rfl

/-- The next literal group applies the transversal CNOT from the first
H recipient and then measures it in X, leaving five original live packets. -/
theorem secondUseCommand_honestPhysical {Ref : Type*} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (memory : Qubits ambient → Ref) (φ : RegisterBasis v 6 → Ref → ℂ) (x : Qubits ambient)
    (hWorking : ∀ y, memory (P.secondUseWorkingFiberBase node member i
      (ambientPacketBasis (P.secondUseWorkingPlace node member i) y).2) = memory y)
    (hRead : ∀ y, memory (P.secondUseReadFiberBase node member i
      (ambientPacketBasis (P.secondUseReadPlace node member i) y).2) = memory y) :
    let work := P.secondUseWorkingPlace node member i
    let read := P.secondUseReadPlace node member i
    let b := (ambientPacketBasis read x).1 0
    let ψ : QState ambient := fun y => φ (ambientPacketBasis work y).1 (memory y)
    runLayered (packetCliffordEval (cczUseReadGateWord 1) (cczUseReadWord 1) (P.useReadPlace node member split tracks i 1)).circ ψ x =
      physicalReadLast .x b (physicalCNOTAt (useAddressPair 5 2 (by decide)) φ) (P.secondUseRemaining node member i x) (memory x) := by
  intro work read b ψ
  let q := P.useReadPlace node member split tracks i 1
  let before : Layered ambient := (cczUseReadSplit 1).beforeCircuit q
  let after : Layered ambient := (nativePacketReadEval .x read).circ
  have hAfter : (EvalCircuit.restrictWires ((cczUseReadSplit 1).finalEval q)
      ((cczUseReadSplit 1).read.eval_wires ((cczUseReadSplit 1).selected q))).1 = after := by
    have he : (cczUseReadSplit 1).finalEval q = nativePacketReadEval .x read := by
      change nativePacketReadEval .x ((cczUseReadSplit 1).selected q) = _
      rw [P.cvqcPrivate5_secondUseReadPlace_eq node member i split tracks]
    exact congrArg Prod.fst (EvalCircuit.restrictWires_congr _ (show (nativePacketReadEval .x read).N = ambient from rfl) he)
  have hSplit := cczUseEval_run_before_after 1 q ψ
  dsimp only at hSplit
  rw [hAfter] at hSplit
  rw [hSplit]
  let χ (a : RegisterBasis v 6) (r : AmbientPacketReference work) := φ a (memory (P.secondUseWorkingFiberBase node member i r))
  have hInput : ψ = ambientPacketState work χ := by
    funext y
    change φ (ambientPacketBasis work y).1 (memory y) =
      φ (ambientPacketBasis work y).1 (memory (P.secondUseWorkingFiberBase node member i (ambientPacketBasis work y).2))
    rw [hWorking y]
  let f := physicalCNOTAt (useAddressPair (5 : Fin 6) 2 (by decide)) φ
  have hPre : runLayered before (ambientPacketState work χ) = fun y => f (ambientPacketBasis work y).1 (memory y) := by
    have h := P.secondUsePrelude_run node member split tracks i χ
    dsimp only at h
    change runLayered before (ambientPacketState work χ) = _ at h
    rw [h]
    funext y
    change f (ambientPacketBasis work y).1 (memory (P.secondUseWorkingFiberBase node member i (ambientPacketBasis work y).2)) = _
    rw [hWorking y]
  let f' (u : Report v) (r : AmbientPacketReference read) :=
    let y := P.secondUseReadFiberBase node member i r
    f (Fin.snoc (P.secondUseRemaining node member i y) u) (memory y)
  have hState : (fun y => f (ambientPacketBasis work y).1 (memory y)) = ambientPacketState read (fun a => f' (a 0)) := by
    funext y
    unfold ambientPacketState f'
    dsimp only
    rw [P.cvqcPrivate5_secondUseWorking_snoc node member i y,P.cvqcPrivate5_secondUseRemaining_fiber node member i y,hRead y]
  change runLayered after (runLayered before ψ) x = _
  rw [hInput,hPre,hState]
  refine (nativePacketReadEval_amplitude .x read f' x).trans ?_
  rw [physicalReadLast_eq_basisAmplitude]
  unfold MeasurementBasis.amplitude TrapCode.fourier f'
  dsimp only
  congr 1
  apply Finset.sum_congr rfl
  intro u _
  rw [P.cvqcPrivate5_secondUseRemaining_fiber node member i x,hRead x]

/-- The second actual command gives the final verifier's strict X result
and the encoded five-packet logical branch after the second prelude CNOT. -/
theorem secondUseCommand_honestFactor {Ref : Type*} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (memory : Qubits ambient → Ref) (π : Equiv.Perm (Positions v)) (keys : RegisterKeys v 6)
    (ψ : Qubits 6 → Ref → ℂ) (x : Qubits ambient)
    (hWorking : ∀ y, memory (P.secondUseWorkingFiberBase node member i
      (ambientPacketBasis (P.secondUseWorkingPlace node member i) y).2) = memory y)
    (hRead : ∀ y, memory (P.secondUseReadFiberBase node member i
      (ambientPacketBasis (P.secondUseReadPlace node member i) y).2) = memory y) :
    let a := P.secondUseRemaining node member i x
    let b := (ambientPacketBasis (P.secondUseReadPlace node member i) x).1 0
    let g := useAddressPair (5 : Fin 6) 2 (by decide)
    let k := registerCNOTKeys g keys
    let E := packetCliffordEval (cczUseReadGateWord 1) (cczUseReadWord 1) (P.useReadPlace node member split tracks i 1)
    runLayered E.circ (fun y => encodeRegister v 6 π keys ψ
      (ambientPacketBasis (P.secondUseWorkingPlace node member i) y).1 (memory y)) x =
      match decodeRawX (strictDecX (Steane.checks v)) π (k 5) b with
      | none => 0
      | some label => xBranchScale v (k 5) b *
          encodeRegister v 5 π (fun j => k j.castSucc) (logicalReadLast .x label (logicalCNOTAt g ψ)) a (memory x) := by
  intro a b g k E
  have hCipher : physicalCNOTAt g (encodeRegister v 6 π keys ψ) =
      encodeRegister v 6 π k (logicalCNOTAt g ψ) := by
    funext y m
    exact physicalCNOTAt_factor g π keys ψ y m
  refine (P.secondUseCommand_honestPhysical node member i split tracks memory (encodeRegister v 6 π keys ψ)
    x hWorking hRead).trans ?_
  change physicalReadLast .x b (physicalCNOTAt g (encodeRegister v 6 π keys ψ)) a (memory x) = _
  rw [hCipher]
  exact physicalReadLast_x π k (logicalCNOTAt g ψ) b a (memory x)

end CCZGlobalPreparationLayout

end QSampVerif.TriorthogonalCCZ

end


