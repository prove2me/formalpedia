-- Prove2me | Definitions.hex_82.hex_0a.Def_NCTBatch199
-- name    : NCTBatch199
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T07:42:37.075482+00:00
-- url     : https://prove2.me/theorems/820affda-c3e3-5f1b-8037-3ca692c1b63b
-- title:
--   Answer layout of the introspection verifier
-- statement:
--   The common padded layout specifies the positions of each answer block and of its individual bits. This lets the introspection verifier address the data by a fixed convention.
-- source:
--   Thomas Vidick, MIPRE-formalization (Apache-2.0), adapted for Lean 4.33.1. https://github.com/vidick/MIPRE-formalization/blob/5926bdff5db621f44682a101007ef2fe3ae8d970/MIPRE/Tailored/Intro/LayoutBits.lean
--   Companion modules in the same revision include MIPRE.Tailored.Intro.Layout.

import Definitions.hex_4d.hex_6a.Def_NCTBatch192
import Definitions.hex_13.hex_38.Def_NCTSof03

/- MIPRE.Tailored.Intro.Layout -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/



section

/-!
# The padded answer layout of the tailored introspection verifier

The introspection verifier's answers are byte strings of variable length: an auxiliary answer is
a tuple of self-delimiting fields (`AnswerParser.pairBits`, `tripleBits`), the last of which may be
the input's answer, of any length up to the original cutoff `R`. A tailored game has, at each
question, a fixed number of readable and of linear answer bits. This file fixes the re-encoding,
by the question's label (`QuestionType P ℓ`):

* a Pauli label `p` keeps its bytes, `plen p` of them, all readable when `pread p` (the `Z`-basis
  answers) and all linear otherwise;
* Introspect and Sample, `(y, α)`: readable `y` and the input's readable answer bits padded to
  `R`, linear the input's linear answer bits padded to `R`;
* Read, `(y, y', α)`: readable `y` and the padded readable bits of `α`, linear `y'` and the padded
  linear bits of `α`;
* Hide, `(y, y', x)`: readable `y`, linear `y'` and `x`.

The input's answer at the question read off `y` has `splitR t y` readable and `splitL t y` linear
bits, the two functions being parameters here; the instance runs the input's answer-length
calculator. `enc` re-encodes, `dec` decodes, and `dec_enc` is the round trip on well-formed
answers whose input answer has the input's lengths; `length_enc` says that `enc` has the
label's lengths.
-/

namespace MIPRE.Tailored.Intro

open Cost MIPRE.Introspection MIPRE.Introspection.AnswerParser

/-- Pad with zeros to length `R`. -/
def pad (R : ℕ) (l : BitStr) : BitStr := l ++ List.replicate (R - l.length) false

@[simp] theorem length_pad {R : ℕ} {l : BitStr} (h : l.length ≤ R) : (pad R l).length = R := by
  simp [pad]; omega

theorem take_pad {R : ℕ} (l : BitStr) : (pad R l).take l.length = l := by
  simp [pad]

variable {P : Type*} {ℓ : ℕ} (Q R : ℕ) (plen : P → ℕ) (pread : P → Bool)
  (splitR splitL : AuxType ℓ × Bool → BitStr → ℕ)

/-- The number of readable answer bits of a label. -/
def lenR : QuestionType P ℓ → ℕ
  | .inl p => if pread p then plen p else 0
  | .inr (.introspect, _) => Q + R
  | .inr (.sample, _) => Q + R
  | .inr (.read, _) => Q + R
  | .inr (.hide _, _) => Q

/-- The number of linear answer bits of a label. -/
def lenL : QuestionType P ℓ → ℕ
  | .inl p => if pread p then 0 else plen p
  | .inr (.introspect, _) => R
  | .inr (.sample, _) => R
  | .inr (.read, _) => Q + R
  | .inr (.hide _, _) => 2 * Q

/-- The re-encoding of a byte answer, readable bits first. -/
def enc : QuestionType P ℓ → BitStr → BitStr
  | .inl _, bs => bs
  | .inr (.introspect, w), bs =>
    (pairParts Q bs).1 ++ pad R ((pairParts Q bs).2.take (splitR (.introspect, w) (pairParts Q bs).1))
      ++ pad R ((pairParts Q bs).2.drop (splitR (.introspect, w) (pairParts Q bs).1))
  | .inr (.sample, w), bs =>
    (pairParts Q bs).1 ++ pad R ((pairParts Q bs).2.take (splitR (.sample, w) (pairParts Q bs).1))
      ++ pad R ((pairParts Q bs).2.drop (splitR (.sample, w) (pairParts Q bs).1))
  | .inr (.read, w), bs =>
    (tripleParts Q bs).1 ++
      pad R ((tripleParts Q bs).2.2.take (splitR (.read, w) (tripleParts Q bs).1)) ++
      ((tripleParts Q bs).2.1 ++
        pad R ((tripleParts Q bs).2.2.drop (splitR (.read, w) (tripleParts Q bs).1)))
  | .inr (.hide _, _), bs => (tripleParts Q bs).1 ++ ((tripleParts Q bs).2.1 ++ (tripleParts Q bs).2.2)

/-- The input's answer, from its two padded blocks. -/
def unpad (t : AuxType ℓ × Bool) (y rb lb : BitStr) : BitStr :=
  (rb.take R).take (splitR t y) ++ (lb.take R).take (splitL t y)

/-- The decoding of a re-encoded answer. -/
def dec : QuestionType P ℓ → BitStr → BitStr
  | .inl _, tb => tb
  | .inr (.introspect, w), tb =>
    pairBits (tb.take Q) (unpad R splitR splitL (.introspect, w) (tb.take Q) (tb.drop Q)
      (tb.drop (Q + R)))
  | .inr (.sample, w), tb =>
    pairBits (tb.take Q) (unpad R splitR splitL (.sample, w) (tb.take Q) (tb.drop Q)
      (tb.drop (Q + R)))
  | .inr (.read, w), tb =>
    tripleBits (tb.take Q) ((tb.drop (Q + R)).take Q)
      (unpad R splitR splitL (.read, w) (tb.take Q) (tb.drop Q) (tb.drop (2 * Q + R)))
  | .inr (.hide _, _), tb =>
    tripleBits (tb.take Q) ((tb.drop Q).take Q) ((tb.drop (2 * Q)).take Q)

/-! ## The round trip -/

/-- The input's answer fits its two blocks. -/
def Fits (t : AuxType ℓ × Bool) (y α : BitStr) : Prop :=
  α.length = splitR t y + splitL t y ∧ splitR t y ≤ R ∧ splitL t y ≤ R

theorem take_take_pad {R : ℕ} {l : BitStr} (h : l.length ≤ R) (rest : BitStr) :
    ((pad R l ++ rest).take R).take l.length = l := by
  have hp : (pad R l).length = R := length_pad h
  rw [List.take_append_of_le_length hp.ge, List.take_of_length_le hp.le, take_pad]

variable {Q R splitR splitL} in
theorem unpad_pad {t : AuxType ℓ × Bool} {y α : BitStr} (h : Fits R splitR splitL t y α)
    (rest : BitStr) :
    unpad R splitR splitL t y (pad R (α.take (splitR t y)) ++ rest)
      (pad R (α.drop (splitR t y))) = α := by
  obtain ⟨hl, hr, hl'⟩ := h
  have h1 : (α.take (splitR t y)).length = splitR t y := by simp; omega
  have h2 : (α.drop (splitR t y)).length = splitL t y := by simp; omega
  unfold unpad
  have e1 := take_take_pad (R := R) (h1 ▸ hr) rest
  have e2 := take_take_pad (R := R) (h2 ▸ hl') []
  rw [List.append_nil] at e2
  rw [h1] at e1
  rw [h2] at e2
  rw [e1, e2, List.take_append_drop]

variable {Q R splitR splitL} in
theorem enc_pair {t : AuxType ℓ × Bool} (ht : t.1 = .introspect ∨ t.1 = .sample) {y α : BitStr}
    (hy : y.length = Q) :
    enc Q R splitR (P := P) (.inr t) (pairBits y α) =
      y ++ pad R (α.take (splitR t y)) ++ pad R (α.drop (splitR t y)) := by
  obtain ⟨t, w⟩ := t
  rcases ht with rfl | rfl <;> simp [enc, pairParts_pairBits Q y α hy]

variable {Q R splitR splitL} in
theorem dec_enc_pair {t : AuxType ℓ × Bool} (ht : t.1 = .introspect ∨ t.1 = .sample)
    {y α : BitStr} (hy : y.length = Q) (h : Fits R splitR splitL t y α) :
    dec Q R splitR splitL (.inr t : QuestionType P ℓ)
      (enc Q R splitR (.inr t : QuestionType P ℓ) (pairBits y α)) = pairBits y α := by
  rw [enc_pair ht hy]
  obtain ⟨h1, h2, h3⟩ := h
  have hrl : (pad R (α.take (splitR t y))).length = R := length_pad (by simp; omega)
  have hll : (pad R (α.drop (splitR t y))).length = R := length_pad (by simp; omega)
  have hty : (y ++ pad R (α.take (splitR t y)) ++ pad R (α.drop (splitR t y))).take Q = y := by
    rw [List.append_assoc, ← hy, List.take_left]
  have hdq : (y ++ pad R (α.take (splitR t y)) ++ pad R (α.drop (splitR t y))).drop Q =
      pad R (α.take (splitR t y)) ++ pad R (α.drop (splitR t y)) := by
    rw [List.append_assoc, ← hy, List.drop_left]
  have hdqr : (y ++ pad R (α.take (splitR t y)) ++ pad R (α.drop (splitR t y))).drop (Q + R) =
      pad R (α.drop (splitR t y)) := by
    rw [← List.drop_drop, hdq]
    exact List.drop_left' hrl
  obtain ⟨t, w⟩ := t
  rcases ht with rfl | rfl <;>
    simp only [dec, hty, hdq, hdqr, unpad_pad (R := R) (splitL := splitL) ⟨h1, h2, h3⟩ _]

variable {Q R splitR splitL} in
theorem dec_enc_read {w : Bool} {y yp α : BitStr} (hy : y.length = Q) (hyp : yp.length = Q)
    (h : Fits R splitR splitL (.read, w) y α) :
    dec Q R splitR splitL (.inr (.read, w) : QuestionType P ℓ)
      (enc Q R splitR (.inr (.read, w) : QuestionType P ℓ) (tripleBits y yp α)) =
        tripleBits y yp α := by
  obtain ⟨h1, h2, h3⟩ := h
  set αR := α.take (splitR (.read, w) y)
  set αL := α.drop (splitR (.read, w) y)
  have hrl : (pad R αR).length = R := length_pad (by simp [αR]; omega)
  have he : enc Q R splitR (.inr (.read, w) : QuestionType P ℓ) (tripleBits y yp α) =
      y ++ (pad R αR ++ (yp ++ pad R αL)) := by
    simp [enc, tripleParts_tripleBits Q y yp α hy hyp, αR, αL]
  rw [he]
  have hty : (y ++ (pad R αR ++ (yp ++ pad R αL))).take Q = y := by rw [← hy, List.take_left]
  have hdq : (y ++ (pad R αR ++ (yp ++ pad R αL))).drop Q = pad R αR ++ (yp ++ pad R αL) := by
    rw [← hy, List.drop_left]
  have hdqr : (y ++ (pad R αR ++ (yp ++ pad R αL))).drop (Q + R) = yp ++ pad R αL := by
    rw [← List.drop_drop, hdq]
    exact List.drop_left' hrl
  have hyp' : ((y ++ (pad R αR ++ (yp ++ pad R αL))).drop (Q + R)).take Q = yp := by
    rw [hdqr, ← hyp, List.take_left]
  have hd2 : (y ++ (pad R αR ++ (yp ++ pad R αL))).drop (2 * Q + R) = pad R αL := by
    rw [show 2 * Q + R = (Q + R) + Q by omega, ← List.drop_drop, hdqr, List.drop_left' hyp]
  simp only [dec, hty, hyp', hdq, hd2]
  rw [unpad_pad (R := R) (splitL := splitL) ⟨h1, h2, h3⟩]

variable {Q R splitR splitL} in
theorem dec_enc_hide {k : Fin ℓ} {w : Bool} {y yp x : BitStr} (hy : y.length = Q)
    (hyp : yp.length = Q) (hx : x.length = Q) :
    dec Q R splitR splitL (.inr (.hide k, w) : QuestionType P ℓ)
      (enc Q R splitR (.inr (.hide k, w) : QuestionType P ℓ) (tripleBits y yp x)) =
        tripleBits y yp x := by
  have he : enc Q R splitR (.inr (.hide k, w) : QuestionType P ℓ) (tripleBits y yp x) =
      y ++ (yp ++ x) := by
    simp [enc, tripleParts_tripleBits Q y yp x hy hyp]
  rw [he]
  have h1 : (y ++ (yp ++ x)).take Q = y := by rw [← hy, List.take_left]
  have h2 : ((y ++ (yp ++ x)).drop Q).take Q = yp := by
    rw [List.drop_left' hy, List.take_left' hyp]
  have h3 : ((y ++ (yp ++ x)).drop (2 * Q)).take Q = x := by
    rw [show 2 * Q = Q + Q by omega, ← List.drop_drop, List.drop_left' hy, List.drop_left' hyp,
      List.take_of_length_le hx.le]
  simp only [dec, h1, h2, h3]

/-! ## The lengths -/

variable {Q R splitR splitL} in
theorem length_enc_pair {t : AuxType ℓ × Bool} (ht : t.1 = .introspect ∨ t.1 = .sample)
    {y α : BitStr} (hy : y.length = Q) (h : Fits R splitR splitL t y α) :
    (enc Q R splitR (.inr t : QuestionType P ℓ) (pairBits y α)).length =
      lenR Q R plen pread (.inr t : QuestionType P ℓ) + lenL Q R plen pread (.inr t) := by
  obtain ⟨h1, h2, h3⟩ := h
  rw [enc_pair ht hy]
  have e : (y ++ pad R (α.take (splitR t y)) ++ pad R (α.drop (splitR t y))).length =
      Q + R + R := by
    simp only [List.length_append, hy, length_pad (show (α.take (splitR t y)).length ≤ R by
      simp; omega), length_pad (show (α.drop (splitR t y)).length ≤ R by simp; omega)]
  rw [e]
  obtain ⟨t, w⟩ := t
  rcases ht with rfl | rfl <;> rfl

variable {Q R splitR splitL} in
theorem length_enc_read {w : Bool} {y yp α : BitStr} (hy : y.length = Q) (hyp : yp.length = Q)
    (h : Fits R splitR splitL (.read, w) y α) :
    (enc Q R splitR (.inr (.read, w) : QuestionType P ℓ) (tripleBits y yp α)).length =
      lenR Q R plen pread (.inr (.read, w) : QuestionType P ℓ) +
        lenL Q R plen pread (.inr (.read, w) : QuestionType P ℓ) := by
  obtain ⟨h1, h2, h3⟩ := h
  simp only [enc, tripleParts_tripleBits Q y yp α hy hyp, List.length_append, hy, hyp,
    length_pad (show (α.take (splitR (.read, w) y)).length ≤ R by simp; omega),
    length_pad (show (α.drop (splitR (.read, w) y)).length ≤ R by simp; omega), lenR, lenL]

variable {Q R splitR} in
theorem length_enc_hide {k : Fin ℓ} {w : Bool} {y yp x : BitStr} (hy : y.length = Q)
    (hyp : yp.length = Q) (hx : x.length = Q) :
    (enc Q R splitR (.inr (.hide k, w) : QuestionType P ℓ) (tripleBits y yp x)).length =
      lenR Q R plen pread (.inr (.hide k, w) : QuestionType P ℓ) +
        lenL Q R plen pread (.inr (.hide k, w) : QuestionType P ℓ) := by
  simp only [enc, tripleParts_tripleBits Q y yp x hy hyp, List.length_append, hy, hyp, hx, lenR,
    lenL]
  omega

theorem length_enc_pauli (p : P) (bs : BitStr) (h : bs.length = plen p) :
    (enc Q R splitR (.inl p : QuestionType P ℓ) bs).length =
      lenR Q R plen pread (.inl p : QuestionType P ℓ) +
        lenL Q R plen pread (.inl p : QuestionType P ℓ) := by
  simp only [enc, lenR, lenL, h]
  split_ifs <;> simp

theorem dec_enc_pauli (p : P) (bs : BitStr) :
    dec Q R splitR splitL (.inl p : QuestionType P ℓ) (enc Q R splitR (.inl p) bs) = bs := rfl

/-! ## Well-formed answers, uniformly -/

/-- A byte answer is well formed for the layout at a label: a Pauli answer of the label's length,
or a tuple whose registers have length `Q` and whose input answer fits its two blocks. -/
def OkLayout : QuestionType P ℓ → BitStr → Prop
  | .inl p, bs => bs.length = plen p
  | .inr (.introspect, w), bs =>
    ∃ y α, bs = pairBits y α ∧ y.length = Q ∧ Fits R splitR splitL (.introspect, w) y α
  | .inr (.sample, w), bs =>
    ∃ y α, bs = pairBits y α ∧ y.length = Q ∧ Fits R splitR splitL (.sample, w) y α
  | .inr (.read, w), bs => ∃ y yp α, bs = tripleBits y yp α ∧ y.length = Q ∧ yp.length = Q ∧
    Fits R splitR splitL (.read, w) y α
  | .inr (.hide _, _), bs => ∃ y yp x, bs = tripleBits y yp x ∧ y.length = Q ∧ yp.length = Q ∧
    x.length = Q

variable {Q R plen pread splitR splitL} in
/-- **The round trip on well-formed answers.** -/
theorem dec_enc_of_ok {u : QuestionType P ℓ} {bs : BitStr}
    (h : OkLayout Q R plen splitR splitL u bs) :
    dec Q R splitR splitL u (enc Q R splitR u bs) = bs := by
  rcases u with p | ⟨t, w⟩
  · rfl
  · cases t with
    | introspect =>
      obtain ⟨y, α, rfl, hy, hf⟩ := h
      exact dec_enc_pair (Or.inl rfl) hy hf
    | sample =>
      obtain ⟨y, α, rfl, hy, hf⟩ := h
      exact dec_enc_pair (Or.inr rfl) hy hf
    | read =>
      obtain ⟨y, yp, α, rfl, hy, hyp, hf⟩ := h
      exact dec_enc_read hy hyp hf
    | hide k =>
      obtain ⟨y, yp, x, rfl, hy, hyp, hx⟩ := h
      exact dec_enc_hide hy hyp hx

variable {Q R plen splitR splitL} in
/-- **Well-formed answers re-encode to the label's lengths.** -/
theorem length_enc_of_ok {u : QuestionType P ℓ} {bs : BitStr}
    (h : OkLayout Q R plen splitR splitL u bs) :
    (enc Q R splitR u bs).length = lenR Q R plen pread u + lenL Q R plen pread u := by
  rcases u with p | ⟨t, w⟩
  · exact length_enc_pauli Q R plen pread splitR p bs h
  · cases t with
    | introspect =>
      obtain ⟨y, α, rfl, hy, hf⟩ := h
      exact length_enc_pair plen pread (Or.inl rfl) hy hf
    | sample =>
      obtain ⟨y, α, rfl, hy, hf⟩ := h
      exact length_enc_pair plen pread (Or.inr rfl) hy hf
    | read =>
      obtain ⟨y, yp, α, rfl, hy, hyp, hf⟩ := h
      exact length_enc_read plen pread hy hyp hf
    | hide k =>
      obtain ⟨y, yp, x, rfl, hy, hyp, hx⟩ := h
      exact length_enc_hide plen pread hy hyp hx

/-! ## On bounded answers -/

/-- Decoding into the answers of length at most `B`, `[]` when the decoding is longer. -/
def decB (B : ℕ) (u : QuestionType P ℓ) (tb : BitStr) : Verifier.Answers B :=
  if h : (dec Q R splitR splitL u tb).length ≤ B then ⟨_, h⟩ else ⟨[], by simp⟩

variable {Q R plen splitR splitL} in
theorem decB_enc_of_ok {B : ℕ} {u : QuestionType P ℓ} (a : Verifier.Answers B)
    (h : OkLayout Q R plen splitR splitL u a.1) :
    decB Q R splitR splitL B u (enc Q R splitR u a.1) = a := by
  have e := dec_enc_of_ok h
  unfold decB
  have hb : (dec Q R splitR splitL u (enc Q R splitR u a.1)).length ≤ B := by rw [e]; exact a.2
  simp only [hb, ↓reduceDIte]
  exact Subtype.ext e

end MIPRE.Tailored.Intro

end

/- MIPRE.Tailored.Intro.LayoutBits -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/


section

/-!
# The bits of the padded answer layout

The ZPC strategy of the tailored introspection verifier has one observable per bit of the padded
re-encoding `MIPRE.Tailored.Intro.enc` of an answer. This file says what each bit is, as a
function of the parts of the answer (`getD_enc_pair`, `getD_enc_read`, `getD_enc_hide`): a bit
of the register `y`, of the dual register `y'` or of the `X` tail; a bit of the input's answer
`α` in its readable block (`α_j` when `j` is below the input's readable length, `0` above); or a
bit of its linear block (`α_{s + j}`, `s` the input's readable length). Padding is invisible to
`List.getD _ _ false`, so no hypothesis on `α` is needed.
-/

namespace MIPRE.Tailored.Intro

open Cost MIPRE.Introspection MIPRE.Introspection.AnswerParser

theorem getD_pad (R : ℕ) (l : BitStr) (j : ℕ) : (pad R l).getD j false = l.getD j false := by
  unfold pad
  by_cases h : j < l.length
  · simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]
  · simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_of_not_lt h)]
    rw [List.getElem?_eq_none (Nat.le_of_not_lt h)]
    simp [List.getElem?_replicate]
    split_ifs <;> rfl

theorem getD_take (l : BitStr) (s j : ℕ) :
    (l.take s).getD j false = if j < s then l.getD j false else false := by
  split_ifs with h
  · simp [List.getD_eq_getElem?_getD, h]
  · simp [List.getD_eq_getElem?_getD, h]

theorem getD_drop (l : BitStr) (s j : ℕ) : (l.drop s).getD j false = l.getD (s + j) false := by
  simp [List.getD_eq_getElem?_getD]

theorem getD_append_of_length {l : BitStr} (l' : BitStr) {k : ℕ} (h : l.length = k) (j : ℕ) :
    (l ++ l').getD j false = if j < k then l.getD j false else l'.getD (j - k) false := by
  subst h
  split_ifs with hj
  · simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hj]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_of_not_lt hj)]

variable {P : Type*} {ℓ : ℕ} {Q R : ℕ} {splitR : AuxType ℓ × Bool → BitStr → ℕ}

theorem length_pad_take {α : BitStr} {s : ℕ} (hs : s ≤ R) : (pad R (α.take s)).length = R :=
  length_pad (by simp; omega)

/-- **The bits of an Introspect or Sample answer.** -/
theorem getD_enc_pair {t : AuxType ℓ × Bool} (ht : t.1 = .introspect ∨ t.1 = .sample)
    {y α : BitStr} (hy : y.length = Q) (hs : splitR t y ≤ R) (i : ℕ) :
    (enc Q R splitR (P := P) (.inr t) (pairBits y α)).getD i false =
      if i < Q then y.getD i false
      else if i - Q < R then (if i - Q < splitR t y then α.getD (i - Q) false else false)
      else α.getD (splitR t y + (i - Q - R)) false := by
  rw [enc_pair ht hy, List.append_assoc, getD_append_of_length _ hy]
  split_ifs with h1 h2 h3
  · rfl
  · rw [getD_append_of_length _ (length_pad_take hs), if_pos h2, getD_pad, getD_take, if_pos h3]
  · rw [getD_append_of_length _ (length_pad_take hs), if_pos h2, getD_pad, getD_take, if_neg h3]
  · rw [getD_append_of_length _ (length_pad_take hs), if_neg h2, getD_pad, getD_drop]

/-- **The bits of a Read answer.** -/
theorem getD_enc_read {w : Bool} {y yp α : BitStr} (hy : y.length = Q) (hyp : yp.length = Q)
    (hs : splitR (.read, w) y ≤ R) (i : ℕ) :
    (enc Q R splitR (P := P) (.inr (.read, w)) (tripleBits y yp α)).getD i false =
      if i < Q then y.getD i false
      else if i - Q < R then
        (if i - Q < splitR (.read, w) y then α.getD (i - Q) false else false)
      else if i - Q - R < Q then yp.getD (i - Q - R) false
      else α.getD (splitR (.read, w) y + (i - Q - R - Q)) false := by
  simp only [enc, tripleParts_tripleBits Q y yp α hy hyp]
  rw [List.append_assoc, getD_append_of_length _ hy]
  split_ifs with h1 h2 h3 h4
  · rfl
  · rw [getD_append_of_length _ (length_pad_take hs), if_pos h2, getD_pad, getD_take, if_pos h3]
  · rw [getD_append_of_length _ (length_pad_take hs), if_pos h2, getD_pad, getD_take, if_neg h3]
  · rw [getD_append_of_length _ (length_pad_take hs), if_neg h2, getD_append_of_length _ hyp,
      if_pos h4]
  · rw [getD_append_of_length _ (length_pad_take hs), if_neg h2, getD_append_of_length _ hyp,
      if_neg h4, getD_pad, getD_drop]

/-- **The bits of a Hide answer.** -/
theorem getD_enc_hide {k : Fin ℓ} {w : Bool} {y yp x : BitStr} (hy : y.length = Q)
    (hyp : yp.length = Q) (i : ℕ) :
    (enc Q R splitR (P := P) (.inr (.hide k, w)) (tripleBits y yp x)).getD i false =
      if i < Q then y.getD i false
      else if i - Q < Q then yp.getD (i - Q) false
      else x.getD (i - Q - Q) false := by
  simp only [enc, tripleParts_tripleBits Q y yp x hy hyp]
  rw [getD_append_of_length _ hy]
  split_ifs with h1 h2
  · rfl
  · rw [getD_append_of_length _ hyp, if_pos h2]
  · rw [getD_append_of_length _ hyp, if_neg h2]

end MIPRE.Tailored.Intro

end


