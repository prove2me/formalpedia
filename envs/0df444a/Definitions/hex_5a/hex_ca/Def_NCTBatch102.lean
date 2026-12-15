-- Prove2me | Definitions.hex_5a.hex_ca.Def_NCTBatch102
-- name    : NCTBatch102
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T07:27:20.744803+00:00
-- url     : https://prove2.me/theorems/5acabcab-6245-5455-a845-6c491e817e33
-- title:
--   Bit fields for a succinct formula description
-- statement:
--   A fixed layout encodes variables and literals by fields of bits. Formulas decode the kind and indices of each literal, allowing a verifier to access a local clause without listing the entire formula.
-- source:
--   Thomas Vidick, MIPRE-formalization (Apache-2.0), adapted for Lean 4.33.1. https://github.com/vidick/MIPRE-formalization/blob/5926bdff5db621f44682a101007ef2fe3ae8d970/MIPRE/TM/CookLevin/PcpClauses.lean
--   Companion modules in the same revision include MIPRE.TM.CookLevin.Layout, MIPRE.TM.CookLevin.FieldFml, MIPRE.TM.CookLevin.Kinds.

import Definitions.hex_05.hex_99.Def_NCTBatch056
import Definitions.hex_46.hex_a0.Def_NCTBatch040
import Definitions.hex_6e.hex_54.Def_NCTBatch083
import Definitions.hex_37.hex_6d.Def_NCTBatch090

/- MIPRE.TM.CookLevin.Layout -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/




section

/-!
# The variable format of the describer

The binary format of the variables of the Cook–Levin tableau of the interpreter machine
`U` (`planning/succinct-cook-levin.md`, S3). An index is a list of `m` bits, least
significant first. With its top bit set it is *structured*: a tag (3 bits), the time `t`
(`W` bits), the tape `d` (4), the position `p` (`W`), the cell value `v` (3), the state `q`
(`Qb`), the thirteen window centers (`13 W`) and the gate `g` (`Gb`); tags `0..6` are
`cell`, `head`, `state`, `emitOne`, `emitBad`, `emitted`, `aux`. With its top bit clear and
value `j < 4T` it is an *answer* variable: the cell at position `j' / 2 + 3` of tape `A` (for
`j < 2T`, `j' = j`) or `B` (`j' = j - 2T`), with the value blank for `j'` even and `1` for `j'`
odd, so that the first `4T` variables are the `tapeBits` of the two answers.

`fieldsOf` reads the fields of an index, `decodeVar` the tableau variable they denote (if
any), and `encodeVar` is the structured index of a variable; `decodeVar_encodeVar` is the
round trip. The circuit computes exactly `fieldsOf` on its input bits (`FieldFml.lean`).
-/

namespace MIPRE.TM.CookLevin.Desc

open Interp SAT Cost

/-! ## Codes of symbols, tapes and states -/

/-- The code of a cell value. -/
def symCode : CellVal Sym → ℕ
  | .sym .zero => 0
  | .sym .one => 1
  | .sym .sep => 2
  | .sym .fr => 3
  | .sym .en => 4
  | .blank => 5
  | .bdry => 6

/-- The cell value of a code. -/
def symOfCode : ℕ → Option (CellVal Sym)
  | 0 => some (.sym .zero)
  | 1 => some (.sym .one)
  | 2 => some (.sym .sep)
  | 3 => some (.sym .fr)
  | 4 => some (.sym .en)
  | 5 => some .blank
  | 6 => some .bdry
  | _ => none

theorem symOfCode_symCode (v : CellVal Sym) : symOfCode (symCode v) = some v := by
  rcases v with ⟨_ | _ | _ | _ | _⟩ | _ | _ <;> rfl

theorem symCode_lt (v : CellVal Sym) : symCode v < 7 := by
  rcases v with ⟨_ | _ | _ | _ | _⟩ | _ | _ <;> decide

theorem symOfCode_eq_some {k : ℕ} {v : CellVal Sym} (h : symOfCode k = some v) : symCode v = k := by
  match k, h with
  | 0, h => cases h; rfl
  | 1, h => cases h; rfl
  | 2, h => cases h; rfl
  | 3, h => cases h; rfl
  | 4, h => cases h; rfl
  | 5, h => cases h; rfl
  | 6, h => cases h; rfl
  | n + 7, h => simp [symOfCode] at h

/-- The code of a tape: the input tapes `0..6`, the work tapes `7..12`. -/
def tapeCode : Tape 7 6 → ℕ
  | .inl j => j
  | .inr j => 7 + j

/-- The tape of a code. -/
def tapeOfCode (d : ℕ) : Option (Tape 7 6) :=
  if h : d < 7 then some (.inl ⟨d, h⟩) else if h' : d < 13 then some (.inr ⟨d - 7, by omega⟩) else none

theorem tapeOfCode_tapeCode (d : Tape 7 6) : tapeOfCode (tapeCode d) = some d := by
  rcases d with ⟨j, hj⟩ | ⟨j, hj⟩
  · simp [tapeOfCode, tapeCode, hj]
  · show tapeOfCode (7 + j) = _
    unfold tapeOfCode
    rw [dif_neg (by omega), dif_pos (by omega)]
    congr 2
    ext
    simp

theorem tapeCode_lt (d : Tape 7 6) : tapeCode d < 13 := by
  rcases d with ⟨j, hj⟩ | ⟨j, hj⟩ <;> simp [tapeCode] <;> omega

theorem tapeOfCode_eq_some {k : ℕ} {d : Tape 7 6} (h : tapeOfCode k = some d) : tapeCode d = k := by
  unfold tapeOfCode at h
  split at h
  · cases h; rfl
  · split at h
    · cases h; simp [tapeCode]; omega
    · cases h

/-- The number of states, including the halting state. Irreducible: a definitional
unfolding evaluates `Fintype.card (Option Ctl)`, which does not terminate in practice. -/
@[irreducible] def QC : ℕ := Fintype.card (Option Ctl)

/-- The code of a state. -/
noncomputable def qCode (q : Option Ctl) : ℕ := Fintype.equivFin (Option Ctl) q

/-- The state of a code. -/
noncomputable def qOfCode (k : ℕ) : Option (Option Ctl) :=
  if h : k < QC then some ((Fintype.equivFin (Option Ctl)).symm ⟨k, by unfold QC at h; exact h⟩) else none

theorem qOfCode_qCode (q : Option Ctl) : qOfCode (qCode q) = some q := by
  unfold qOfCode qCode
  rw [dif_pos (show ((Fintype.equivFin (Option Ctl)) q : ℕ) < QC from
    (by unfold QC; exact (Fintype.equivFin (Option Ctl) q).isLt))]
  congr 1
  exact (Fintype.equivFin (Option Ctl)).symm_apply_apply q

theorem qCode_lt (q : Option Ctl) : qCode q < QC := by
  unfold QC; exact (Fintype.equivFin (Option Ctl) q).isLt

theorem qOfCode_eq_some {k : ℕ} {q : Option Ctl} (h : qOfCode k = some q) : qCode q = k := by
  unfold qOfCode at h
  split at h
  · cases h; simp [qCode]
  · cases h

/-! ## Widths and offsets -/

/-- The width of the state field. -/
@[irreducible] def Qb : ℕ := Nat.size QC

theorem QC_lt_two_pow_Qb : QC < 2 ^ Qb := by
  rw [Qb]
  exact Nat.lt_size_self QC

/-- The width of the time, position and center fields: `W = e + 4`, where `S = 2^e`. -/
def W (e : ℕ) : ℕ := e + 4

/-- The tableau length. -/
def Sof (e : ℕ) : ℕ := 2 ^ e

/-- The width of the gate field for a check circuit of `G` gates. -/
def Gb (G : ℕ) : ℕ := Nat.size G

theorem G_lt_two_pow_Gb (G : ℕ) : G < 2 ^ Gb G := Nat.lt_size_self G

/-- The offsets of the fields of a structured index. -/
def tagOff : ℕ := 0
def tOff : ℕ := 3
def dOff (e : ℕ) : ℕ := 3 + W e
def pOff (e : ℕ) : ℕ := 7 + W e
def vOff (e : ℕ) : ℕ := 7 + 2 * W e
def qOff (e : ℕ) : ℕ := 10 + 2 * W e
def jsOff (e : ℕ) (d : ℕ) : ℕ := 10 + 2 * W e + Qb + d * W e
def gOff (e : ℕ) : ℕ := 10 + 15 * W e + Qb
def flagOff (e G : ℕ) : ℕ := 10 + 15 * W e + Qb + Gb G

/-- The index width. -/
def mOf (e G : ℕ) : ℕ := 11 + 15 * W e + Qb + Gb G

theorem flagOff_eq (e G : ℕ) : flagOff e G = mOf e G - 1 := by unfold flagOff mOf; omega

/-! ## Bit strings and numbers -/

theorem bitsOfNat_zero (i : ℕ) : bitsOfNat 0 i = [] := rfl

theorem bitsOfNat_succ (m i : ℕ) :
    bitsOfNat (m + 1) i = decide (i % 2 = 1) :: bitsOfNat m (i / 2) := by
  rw [bitsOfNat, List.ofFn_succ, bitsOfNat]
  congr 1
  · simp
  · congr 1
    funext k
    simp [Nat.testBit_succ]

theorem bitsVal_bitsOfNat (m i : ℕ) : bitsVal (bitsOfNat m i) = i % 2 ^ m := by
  induction m generalizing i with
  | zero => simp [bitsOfNat_zero, bitsVal_nil, Nat.mod_one]
  | succ m ih =>
    rw [bitsOfNat_succ, bitsVal_cons', ih, Nat.pow_succ, Nat.mul_comm (2 ^ m) 2]
    have h2 : 0 < 2 ^ m := Nat.two_pow_pos m
    have hi := Nat.div_add_mod i 2
    have hlt := Nat.mod_lt i (show 0 < 2 by omega)
    obtain ⟨q, r, hqr, hr⟩ : ∃ q r, i / 2 = r + q * 2 ^ m ∧ r < 2 ^ m :=
      ⟨i / 2 / 2 ^ m, i / 2 % 2 ^ m, by rw [Nat.add_comm, Nat.div_add_mod'], Nat.mod_lt _ h2⟩
    rw [hqr, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
    have hb : (decide (i % 2 = 1)).toNat = i % 2 := by
      rcases Nat.mod_two_eq_zero_or_one i with h | h <;> simp [h]
    rw [hb]
    have hq : q * (2 * 2 ^ m) = 2 * (q * 2 ^ m) := by ring
    have : i = (2 * r + i % 2) + q * (2 * 2 ^ m) := by omega
    calc 2 * r + i % 2 = (2 * r + i % 2) % (2 * 2 ^ m) := (Nat.mod_eq_of_lt (by omega)).symm
      _ = ((2 * r + i % 2) + q * (2 * 2 ^ m)) % (2 * 2 ^ m) := (Nat.add_mul_mod_self_right _ _ _).symm
      _ = i % (2 * 2 ^ m) := by rw [← this]

theorem bitsOfNat_bitsVal (l : BitStr) : bitsOfNat l.length (bitsVal l) = l := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    rw [List.length_cons, bitsOfNat_succ, bitsVal_cons']
    have h1 : (2 * bitsVal l + b.toNat) / 2 = bitsVal l := by cases b <;> simp <;> omega
    have h2 : decide ((2 * bitsVal l + b.toNat) % 2 = 1) = b := by cases b <;> simp <;> omega
    rw [h1, h2, ih]

/-- The value of the bits `off .. off + w` of a bit string. -/
def bitField (ib : BitStr) (off w : ℕ) : ℕ := bitsVal ((ib.drop off).take w)

/-! ## The fields of an index -/

/-- The fields read from an index: the top bit, the structured fields, and for an answer
index the decoded tape, position and value with the range check `ansOk`. -/
structure Fields where
  flag : Bool
  tag : ℕ
  t : ℕ
  d : ℕ
  p : ℕ
  v : ℕ
  q : ℕ
  js : Fin 13 → ℕ
  g : ℕ
  ansOk : Bool

/-- The fields of the index `ib` (a bit string of length `m`), for the answer length `T`. -/
def fieldsOf (e G T : ℕ) (ib : BitStr) : Fields :=
  if ib.getD (flagOff e G) false then
    { flag := true, tag := bitField ib tagOff 3, t := bitField ib tOff (W e), d := bitField ib (dOff e) 4,
      p := bitField ib (pOff e) (W e), v := bitField ib (vOff e) 3, q := bitField ib (qOff e) Qb,
      js := fun d => bitField ib (jsOff e d) (W e), g := bitField ib (gOff e) (Gb G), ansOk := false }
  else
    let j := bitField ib 0 (flagOff e G)
    let r := if j < 2 * T then j else j - 2 * T
    { flag := false, tag := 0, t := 0, d := if j < 2 * T then 5 else 6, p := (r / 2 + 3) % 2 ^ W e,
      v := if r % 2 = 1 then 1 else 5, q := 0, js := fun _ => 0, g := 0, ansOk := decide (j < 4 * T) }

/-! ## Decoding -/

section Decode

variable (e G : ℕ)

local notation "S" => Sof e

/-- The tableau variable denoted by the fields of an index, if any. -/
noncomputable def decodeVar (F : Fields) : Option (TabVar 7 6 Sym Ctl S G) :=
  if F.flag then
    if F.tag = 0 then
      if h : F.t ≤ S ∧ F.p < numCells S then
        match tapeOfCode F.d, symOfCode F.v with
        | some d, some v => some (.cell ⟨F.t, by omega⟩ d ⟨F.p, h.2⟩ v)
        | _, _ => none
      else none
    else if F.tag = 1 then
      if h : F.t ≤ S ∧ F.p < numCells S then
        match tapeOfCode F.d with
        | some d => some (.head ⟨F.t, by omega⟩ d ⟨F.p, h.2⟩)
        | none => none
      else none
    else if F.tag = 2 then
      if h : F.t ≤ S then
        match qOfCode F.q with
        | some q => some (.state ⟨F.t, by omega⟩ q)
        | none => none
      else none
    else if F.tag = 3 then
      if h : F.t < S then some (.emitOne ⟨F.t, h⟩) else none
    else if F.tag = 4 then
      if h : F.t < S then some (.emitBad ⟨F.t, h⟩) else none
    else if F.tag = 5 then
      if h : F.t ≤ S then some (.emitted ⟨F.t, by omega⟩) else none
    else if F.tag = 6 then
      if h : F.t < S ∧ (∀ d, F.js d < 2 * S + 3) ∧ F.g < G then
        some (.aux ⟨F.t, h.1⟩ (fun d => ⟨F.js ⟨tapeCode d, tapeCode_lt d⟩, h.2.1 _⟩) ⟨F.g, h.2.2⟩)
      else none
    else none
  else
    if F.ansOk ∧ F.tag = 0 ∧ F.t = 0 then
      if h : F.d < 7 ∧ F.p < numCells S then
        match symOfCode F.v with
        | some v => some (.cell 0 (.inl ⟨F.d, h.1⟩) ⟨F.p, h.2⟩ v)
        | none => none
      else none
    else none

end Decode

/-! ## Encoding -/

/-- The `w`-bit binary representation of `n`, least significant bit first. -/
def nbits (w n : ℕ) : BitStr := bitsOfNat w n

@[simp] theorem length_nbits (w n : ℕ) : (nbits w n).length = w := length_bitsOfNat w n

theorem bitsVal_nbits (w n : ℕ) : bitsVal (nbits w n) = n % 2 ^ w := bitsVal_bitsOfNat w n

theorem bitsVal_nbits_of_lt {w n : ℕ} (h : n < 2 ^ w) : bitsVal (nbits w n) = n := by
  rw [bitsVal_nbits, Nat.mod_eq_of_lt h]

/-- The `w`-bit fields `js a, …, js (a + n - 1)`, concatenated. -/
def jsPack (w : ℕ) (js : ℕ → ℕ) : ℕ → ℕ → BitStr
  | _, 0 => []
  | a, n + 1 => nbits w (js a) ++ jsPack w js (a + 1) n

@[simp] theorem length_jsPack (w : ℕ) (js : ℕ → ℕ) : ∀ (a n : ℕ), (jsPack w js a n).length = n * w
  | _, 0 => by simp [jsPack]
  | a, n + 1 => by simp [jsPack, length_jsPack w js (a + 1) n]; ring

theorem jsPack_add (w : ℕ) (js : ℕ → ℕ) : ∀ (a n k : ℕ),
    jsPack w js a (n + k) = jsPack w js a n ++ jsPack w js (a + n) k
  | _, 0, k => by simp [jsPack]
  | a, n + 1, k => by
    rw [Nat.succ_add, jsPack, jsPack, jsPack_add w js (a + 1) n k, List.append_assoc,
      show a + 1 + n = a + (n + 1) by omega]

/-- The structured index with the given fields. -/
def packFields (e G : ℕ) (tag t d p v q : ℕ) (js : ℕ → ℕ) (g : ℕ) : BitStr :=
  nbits 3 tag ++ (nbits (W e) t ++ (nbits 4 d ++ (nbits (W e) p ++ (nbits 3 v ++ (nbits Qb q ++
    (jsPack (W e) js 0 13 ++ (nbits (Gb G) g ++ [true])))))))

theorem length_packFields (e G : ℕ) (tag t d p v q : ℕ) (js : ℕ → ℕ) (g : ℕ) :
    (packFields e G tag t d p v q js g).length = mOf e G := by
  simp [packFields, mOf]; ring

/-- Reading a field out of a concatenation. -/
theorem bitField_of_eq (ib pre mid post : BitStr) (off w : ℕ) (h : ib = pre ++ (mid ++ post))
    (hoff : pre.length = off) (hw : mid.length = w) : bitField ib off w = bitsVal mid := by
  rw [bitField, h, List.drop_left' hoff, List.take_left' hw]

theorem getD_of_eq (ib pre post : BitStr) (b : Bool) (off : ℕ) (h : ib = pre ++ (b :: post))
    (hoff : pre.length = off) : ib.getD off false = b := by
  rw [h, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hoff, Nat.sub_self]
  rfl

section Pack

variable (e G : ℕ) (tag t d p v q : ℕ) (js : ℕ → ℕ) (g : ℕ)

theorem packFields_flag : (packFields e G tag t d p v q js g).getD (flagOff e G) false = true := by
  refine getD_of_eq _ (nbits 3 tag ++ nbits (W e) t ++ nbits 4 d ++ nbits (W e) p ++ nbits 3 v ++
    nbits Qb q ++ jsPack (W e) js 0 13 ++ nbits (Gb G) g) [] true _
    (by simp only [packFields, List.append_assoc, List.singleton_append]) ?_
  simp [flagOff]; ring

theorem packFields_tag : bitField (packFields e G tag t d p v q js g) tagOff 3 = tag % 2 ^ 3 := by
  rw [bitField_of_eq _ [] (nbits 3 tag) (nbits (W e) t ++ (nbits 4 d ++ (nbits (W e) p ++ (nbits 3 v ++
    (nbits Qb q ++ (jsPack (W e) js 0 13 ++ (nbits (Gb G) g ++ [true]))))))) tagOff 3
    (by simp only [packFields, List.nil_append]) (by simp [tagOff]) (by simp), bitsVal_nbits]

theorem packFields_t : bitField (packFields e G tag t d p v q js g) tOff (W e) = t % 2 ^ W e := by
  rw [bitField_of_eq _ (nbits 3 tag) (nbits (W e) t) (nbits 4 d ++ (nbits (W e) p ++ (nbits 3 v ++
    (nbits Qb q ++ (jsPack (W e) js 0 13 ++ (nbits (Gb G) g ++ [true])))))) _ _
    (by simp only [packFields]) (by simp [tOff]) (by simp), bitsVal_nbits]

theorem packFields_d : bitField (packFields e G tag t d p v q js g) (dOff e) 4 = d % 2 ^ 4 := by
  rw [bitField_of_eq _ (nbits 3 tag ++ nbits (W e) t) (nbits 4 d) (nbits (W e) p ++ (nbits 3 v ++
    (nbits Qb q ++ (jsPack (W e) js 0 13 ++ (nbits (Gb G) g ++ [true]))))) _ _
    (by simp only [packFields, List.append_assoc]) (by simp [dOff]) (by simp), bitsVal_nbits]

theorem packFields_p : bitField (packFields e G tag t d p v q js g) (pOff e) (W e) = p % 2 ^ W e := by
  rw [bitField_of_eq _ (nbits 3 tag ++ nbits (W e) t ++ nbits 4 d) (nbits (W e) p) (nbits 3 v ++
    (nbits Qb q ++ (jsPack (W e) js 0 13 ++ (nbits (Gb G) g ++ [true])))) _ _
    (by simp only [packFields, List.append_assoc]) (by simp [pOff]; ring) (by simp), bitsVal_nbits]

theorem packFields_v : bitField (packFields e G tag t d p v q js g) (vOff e) 3 = v % 2 ^ 3 := by
  rw [bitField_of_eq _ (nbits 3 tag ++ nbits (W e) t ++ nbits 4 d ++ nbits (W e) p) (nbits 3 v)
    (nbits Qb q ++ (jsPack (W e) js 0 13 ++ (nbits (Gb G) g ++ [true]))) _ _
    (by simp only [packFields, List.append_assoc]) (by simp [vOff]; ring) (by simp), bitsVal_nbits]

theorem packFields_q : bitField (packFields e G tag t d p v q js g) (qOff e) Qb = q % 2 ^ Qb := by
  rw [bitField_of_eq _ (nbits 3 tag ++ nbits (W e) t ++ nbits 4 d ++ nbits (W e) p ++ nbits 3 v)
    (nbits Qb q) (jsPack (W e) js 0 13 ++ (nbits (Gb G) g ++ [true])) _ _
    (by simp only [packFields, List.append_assoc]) (by simp [qOff]; ring) (by simp), bitsVal_nbits]

theorem packFields_js (k : ℕ) (hk : k < 13) :
    bitField (packFields e G tag t d p v q js g) (jsOff e k) (W e) = js k % 2 ^ W e := by
  have hsplit : jsPack (W e) js 0 13 =
      jsPack (W e) js 0 k ++ (nbits (W e) (js k) ++ jsPack (W e) js (k + 1) (12 - k)) := by
    rw [show 13 = k + (1 + (12 - k)) by omega, jsPack_add, jsPack_add, Nat.zero_add]
    simp [jsPack]
  rw [bitField_of_eq _ (nbits 3 tag ++ nbits (W e) t ++ nbits 4 d ++ nbits (W e) p ++ nbits 3 v ++
    nbits Qb q ++ jsPack (W e) js 0 k) (nbits (W e) (js k))
    (jsPack (W e) js (k + 1) (12 - k) ++ (nbits (Gb G) g ++ [true])) _ _
    (by simp only [packFields, hsplit, List.append_assoc]) (by simp [jsOff]; ring) (by simp),
    bitsVal_nbits]

theorem packFields_g : bitField (packFields e G tag t d p v q js g) (gOff e) (Gb G) = g % 2 ^ Gb G := by
  rw [bitField_of_eq _ (nbits 3 tag ++ nbits (W e) t ++ nbits 4 d ++ nbits (W e) p ++ nbits 3 v ++
    nbits Qb q ++ jsPack (W e) js 0 13) (nbits (Gb G) g) [true] _ _
    (by simp only [packFields, List.append_assoc]) (by simp [gOff]; ring) (by simp), bitsVal_nbits]

/-- The fields of a structured index are the packed values (reduced modulo their widths). -/
theorem fieldsOf_packFields (T : ℕ) :
    fieldsOf e G T (packFields e G tag t d p v q js g) =
      { flag := true, tag := tag % 2 ^ 3, t := t % 2 ^ W e, d := d % 2 ^ 4, p := p % 2 ^ W e,
        v := v % 2 ^ 3, q := q % 2 ^ Qb, js := (fun k : Fin 13 => js k % 2 ^ W e),
        g := g % 2 ^ Gb G, ansOk := false } := by
  unfold fieldsOf
  rw [if_pos (packFields_flag e G tag t d p v q js g)]
  simp only [packFields_tag, packFields_t, packFields_d, packFields_p, packFields_v, packFields_q,
    packFields_g]
  congr 1
  funext k
  exact packFields_js e G tag t d p v q js g k k.isLt

end Pack

section Encode

variable (e G : ℕ)

local notation "S" => Sof e

/-- The window centers of an `aux` variable as a function on tape codes. -/
def jsFun (js : Tape 7 6 → Center S) (k : ℕ) : ℕ :=
  match tapeOfCode k with
  | some d => js d
  | none => 0

theorem jsFun_tapeCode (js : Tape 7 6 → Center S) (d : Tape 7 6) : jsFun e js (tapeCode d) = js d := by
  simp [jsFun, tapeOfCode_tapeCode]

/-- The structured index of a tableau variable. -/
noncomputable def encodeVar : TabVar 7 6 Sym Ctl S G → BitStr
  | .cell t d p v => packFields e G 0 t (tapeCode d) p (symCode v) 0 (fun _ => 0) 0
  | .head t d p => packFields e G 1 t (tapeCode d) p 0 0 (fun _ => 0) 0
  | .state t q => packFields e G 2 t 0 0 0 (qCode q) (fun _ => 0) 0
  | .emitOne t => packFields e G 3 t 0 0 0 0 (fun _ => 0) 0
  | .emitBad t => packFields e G 4 t 0 0 0 0 (fun _ => 0) 0
  | .emitted t => packFields e G 5 t 0 0 0 0 (fun _ => 0) 0
  | .aux t js g => packFields e G 6 t 0 0 0 0 (jsFun e js) g

theorem length_encodeVar (v : TabVar 7 6 Sym Ctl S G) : (encodeVar e G v).length = mOf e G := by
  cases v <;> simp [encodeVar, length_packFields]

/-- `S < 2^W` and `2S + 7 < 2^W`. -/
theorem numCells_lt_two_pow_W : numCells S < 2 ^ W e := by
  unfold numCells Sof W
  rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_succ, Nat.pow_succ]
  have := Nat.one_le_two_pow (n := e)
  omega

theorem Sof_lt_two_pow_W : S < 2 ^ W e := by
  have := numCells_lt_two_pow_W e; unfold numCells at this; omega

/-- **Decoding inverts encoding.** -/
theorem decodeVar_encodeVar (T : ℕ) (v : TabVar 7 6 Sym Ctl S G) :
    decodeVar e G (fieldsOf e G T (encodeVar e G v)) = some v := by
  have hW := numCells_lt_two_pow_W e
  have hS := Sof_lt_two_pow_W e
  cases v with
  | cell t d p v =>
    simp only [encodeVar, fieldsOf_packFields]
    have ht : (t : ℕ) % 2 ^ W e = t := Nat.mod_eq_of_lt (by have := t.isLt; omega)
    have hp : (p : ℕ) % 2 ^ W e = p := Nat.mod_eq_of_lt (by have := p.isLt; omega)
    have hd : tapeCode d % 16 = tapeCode d := Nat.mod_eq_of_lt (by have := tapeCode_lt d; omega)
    have hv : symCode v % 8 = symCode v := Nat.mod_eq_of_lt (by have := symCode_lt v; omega)
    simp only [decodeVar, ht, hp, Nat.zero_mod, Nat.reduceMod, Nat.reducePow, Nat.reduceEqDiff,
      ↓reduceIte]
    rw [dif_pos ⟨by have := t.isLt; omega, p.isLt⟩, hd, hv, tapeOfCode_tapeCode, symOfCode_symCode]
  | head t d p =>
    simp only [encodeVar, fieldsOf_packFields]
    have ht : (t : ℕ) % 2 ^ W e = t := Nat.mod_eq_of_lt (by have := t.isLt; omega)
    have hp : (p : ℕ) % 2 ^ W e = p := Nat.mod_eq_of_lt (by have := p.isLt; omega)
    have hd : tapeCode d % 16 = tapeCode d := Nat.mod_eq_of_lt (by have := tapeCode_lt d; omega)
    simp only [decodeVar, ht, hp, Nat.zero_mod, Nat.reduceMod, Nat.reducePow, Nat.reduceEqDiff,
      ↓reduceIte]
    rw [dif_pos ⟨by have := t.isLt; omega, p.isLt⟩, hd, tapeOfCode_tapeCode]
  | state t q =>
    simp only [encodeVar, fieldsOf_packFields]
    have ht : (t : ℕ) % 2 ^ W e = t := Nat.mod_eq_of_lt (by have := t.isLt; omega)
    have hq : qCode q % 2 ^ Qb = qCode q :=
      Nat.mod_eq_of_lt (lt_trans (qCode_lt q) QC_lt_two_pow_Qb)
    simp only [decodeVar, ht, hq, Nat.zero_mod, Nat.reduceMod, Nat.reducePow, Nat.reduceEqDiff,
      ↓reduceIte, qOfCode_qCode]
    rw [dif_pos (by have := t.isLt; omega)]
  | emitOne t =>
    simp only [encodeVar, fieldsOf_packFields]
    have ht : (t : ℕ) % 2 ^ W e = t := Nat.mod_eq_of_lt (by have := t.isLt; omega)
    simp only [decodeVar, ht, Nat.zero_mod, Nat.reduceMod, Nat.reducePow, Nat.reduceEqDiff, ↓reduceIte]
    rw [dif_pos t.isLt]
  | emitBad t =>
    simp only [encodeVar, fieldsOf_packFields]
    have ht : (t : ℕ) % 2 ^ W e = t := Nat.mod_eq_of_lt (by have := t.isLt; omega)
    simp only [decodeVar, ht, Nat.zero_mod, Nat.reduceMod, Nat.reducePow, Nat.reduceEqDiff, ↓reduceIte]
    rw [dif_pos t.isLt]
  | emitted t =>
    simp only [encodeVar, fieldsOf_packFields]
    have ht : (t : ℕ) % 2 ^ W e = t := Nat.mod_eq_of_lt (by have := t.isLt; omega)
    simp only [decodeVar, ht, Nat.zero_mod, Nat.reduceMod, Nat.reducePow, Nat.reduceEqDiff, ↓reduceIte]
    rw [dif_pos (by have := t.isLt; omega)]
  | aux t js g =>
    simp only [encodeVar, fieldsOf_packFields]
    have ht : (t : ℕ) % 2 ^ W e = t := Nat.mod_eq_of_lt (by have := t.isLt; omega)
    have hg : (g : ℕ) % 2 ^ Gb G = g := Nat.mod_eq_of_lt (lt_trans g.isLt (G_lt_two_pow_Gb G))
    have hjs : ∀ k : ℕ, jsFun e js k % 2 ^ W e = jsFun e js k := by
      intro k
      apply Nat.mod_eq_of_lt
      unfold jsFun
      split
      · rename_i d _
        have := (js d).isLt
        have h1 := Nat.one_le_two_pow (n := e)
        unfold Sof at this; unfold W; rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_succ, Nat.pow_succ]; omega
      · exact Nat.two_pow_pos _
    simp only [decodeVar, ht, hg, hjs, Nat.zero_mod, Nat.reduceMod, Nat.reducePow, Nat.reduceEqDiff,
      ↓reduceIte]
    have hjs' : ∀ k : Fin 13, jsFun e js k < 2 * S + 3 := fun k => by
      unfold jsFun
      split
      · rename_i d _; exact (js d).isLt
      · omega
    rw [dif_pos ⟨t.isLt, hjs', g.isLt⟩]
    congr 1
    congr 1
    funext d
    ext
    simp [jsFun_tapeCode]

end Encode

end MIPRE.TM.CookLevin.Desc

end

/- MIPRE.TM.CookLevin.FieldFml -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/


section

/-!
# The fields of a literal, as formulas

For a literal whose `m` index bits are the input bits `b .. b + m`, the formulas computing
its fields (`litFields`): the flag, the structured fields as slices of the input, and the
answer decoding (`j < 2T`, `r = j` or `j - 2T`, `p = r / 2 + 3`, `v` from the parity of
`r`), multiplexed by the flag. `evalFields_litFields` says that they compute exactly
`fieldsOf` on the index (`planning/succinct-cook-levin.md`, S3).
-/

namespace MIPRE.TM.CookLevin.Desc

open SAT Cost Fml

/-! ## Input slices -/

/-- The input bits `b .. b + m` as a bit string. -/
def ibOf (b m : ℕ) (x : ℕ → Bool) : BitStr := (List.range' b m).map x

@[simp] theorem length_ibOf (b m : ℕ) (x : ℕ → Bool) : (ibOf b m x).length = m := by simp [ibOf]

theorem range'_drop_take (s n off w : ℕ) (h : off + w ≤ n) :
    ((List.range' s n).drop off).take w = List.range' (s + off) w := by
  have h1 : List.range' s n = List.range' s off ++ List.range' (s + off) (n - off) := by
    rw [List.range'_append_1, Nat.add_sub_cancel' (by omega)]
  have h2 : List.range' (s + off) (n - off) = List.range' (s + off) w ++ List.range' (s + off + w) (n - off - w) := by
    rw [List.range'_append_1, Nat.add_sub_cancel' (by omega)]
  rw [h1, List.drop_left' (by simp), h2, List.take_left' (by simp)]

theorem bitsOf_field_ibOf (b m off w : ℕ) (h : off + w ≤ m) (x : ℕ → Bool) :
    bitsOf (field (b + off) w) x = ((ibOf b m x).drop off).take w := by
  rw [bitsOf_field, ibOf, ← List.map_drop, ← List.map_take, range'_drop_take _ _ _ _ h]

theorem val_field_ibOf (b m off w : ℕ) (h : off + w ≤ m) (x : ℕ → Bool) :
    val (field (b + off) w) x = bitField (ibOf b m x) off w := by
  rw [val, bitsOf_field_ibOf b m off w h]; rfl

theorem getD_ibOf (b m i : ℕ) (h : i < m) (x : ℕ → Bool) : (ibOf b m x).getD i false = x (b + i) := by
  rw [ibOf, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range' (by simpa using h)]
  simp

/-! ## Multiplexed fields and constants -/

/-- `if s then as else bs`, bitwise. -/
def muxList (s : Fml) (as bs : List Fml) : List Fml := List.zipWith (mux s) as bs

theorem length_muxList (s : Fml) (as bs : List Fml) (h : as.length = bs.length) :
    (muxList s as bs).length = as.length := by
  simp [muxList, h]

theorem bitsOf_muxList (s : Fml) (as bs : List Fml) (h : as.length = bs.length) (x : ℕ → Bool) :
    bitsOf (muxList s as bs) x = if s.eval x then bitsOf as x else bitsOf bs x := by
  induction as generalizing bs with
  | nil => cases bs with
    | nil => simp [muxList]
    | cons _ _ => simp at h
  | cons a as ih =>
    cases bs with
    | nil => simp at h
    | cons b bs =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      simp only [muxList, List.zipWith_cons_cons, bitsOf_cons, eval_mux]
      rw [show List.zipWith (mux s) as bs = muxList s as bs from rfl, ih bs h]
      split <;> rfl

theorem val_muxList (s : Fml) (as bs : List Fml) (h : as.length = bs.length) (x : ℕ → Bool) :
    val (muxList s as bs) x = if s.eval x then val as x else val bs x := by
  rw [val, bitsOf_muxList s as bs h]; split <;> rfl

/-- The constant `c` on `w` bits. -/
def cst (w c : ℕ) : List Fml := constBits (nbits w c)

@[simp] theorem length_cst (w c : ℕ) : (cst w c).length = w := by simp [cst]

theorem val_cst (w c : ℕ) (x : ℕ → Bool) : val (cst w c) x = c % 2 ^ w := by
  rw [val, cst, bitsOf_constBits, bitsVal_nbits]

theorem val_take (fs : List Fml) (w : ℕ) (x : ℕ → Bool) : val (fs.take w) x = val fs x % 2 ^ w := by
  rw [val, val, bitsOf, bitsOf, List.map_take, bitsVal_take]

theorem val_tail (fs : List Fml) (x : ℕ → Bool) : val fs.tail x = val fs x / 2 := by
  cases fs with
  | nil => simp [val, bitsVal_nil]
  | cons f fs => rw [List.tail_cons, val_cons]; cases f.eval x <;> simp <;> omega

theorem headD_eval_toNat (fs : List Fml) (x : ℕ → Bool) (hne : fs ≠ []) :
    ((fs.headD (const false)).eval x).toNat = val fs x % 2 := by
  cases fs with
  | nil => exact absurd rfl hne
  | cons f fs => rw [List.headD_cons, val_cons]; cases f.eval x <;> simp <;> omega

/-! ## The fields of a literal -/

/-- The fields of a literal as formulas. -/
structure FieldsF where
  flag : Fml
  tag : List Fml
  t : List Fml
  d : List Fml
  p : List Fml
  v : List Fml
  q : List Fml
  js : Fin 13 → List Fml
  g : List Fml
  ansOk : Fml

/-- The values of the field formulas. -/
def evalFields (F : FieldsF) (x : ℕ → Bool) : Fields :=
  { flag := F.flag.eval x, tag := val F.tag x, t := val F.t x, d := val F.d x, p := val F.p x,
    v := val F.v x, q := val F.q x, js := fun k => val (F.js k) x, g := val F.g x,
    ansOk := F.ansOk.eval x }

section Lit

variable (e G T b : ℕ)

/-- The flag bit. -/
def flagF : Fml := inp (b + flagOff e G)

/-- The low `m - 1` bits, the value `j` of an answer index. -/
def jF : List Fml := field b (flagOff e G)

/-- `2T` on `m - 1` bits. -/
def twoTb : BitStr := nbits (flagOff e G) (2 * T)

/-- `j < 2T`. -/
def lt2TF : Fml := ltConst (jF e G b) (twoTb e G T)

/-- `r = j` or `j - 2T`. -/
def rF : List Fml := muxList (lt2TF e G T b) (jF e G b) (subConstBits (jF e G b) (twoTb e G T))

/-- `p = r / 2 + 3`, on `W` bits. -/
def pAnsF : List Fml := addConstBits ((rF e G T b).tail.take (W e)) (nbits (W e) 3)

/-- The field formulas of the literal with base `b`. -/
def litFields : FieldsF where
  flag := flagF e G b
  tag := muxList (flagF e G b) (field (b + tagOff) 3) (cst 3 0)
  t := muxList (flagF e G b) (field (b + tOff) (W e)) (cst (W e) 0)
  d := muxList (flagF e G b) (field (b + dOff e) 4) (muxList (lt2TF e G T b) (cst 4 5) (cst 4 6))
  p := muxList (flagF e G b) (field (b + pOff e) (W e)) (pAnsF e G T b)
  v := muxList (flagF e G b) (field (b + vOff e) 3)
    (muxList ((rF e G T b).headD (const false)) (cst 3 1) (cst 3 5))
  q := muxList (flagF e G b) (field (b + qOff e) Qb) (cst Qb 0)
  js := fun k => muxList (flagF e G b) (field (b + jsOff e k) (W e)) (cst (W e) 0)
  g := muxList (flagF e G b) (field (b + gOff e) (Gb G)) (cst (Gb G) 0)
  ansOk := and (not (flagF e G b)) (ltConst (jF e G b) (nbits (flagOff e G) (4 * T)))

/-! ### Lengths -/

theorem W_le_flagOff : W e + 1 ≤ flagOff e G := by unfold flagOff; omega

theorem length_jF : (jF e G b).length = flagOff e G := by simp [jF]

theorem length_rF : (rF e G T b).length = flagOff e G := by
  rw [rF, length_muxList _ _ _ (by rw [length_jF, length_subConstBits _ _ (by rw [length_jF, twoTb, length_nbits]), length_jF]),
    length_jF]

theorem length_pAnsF : (pAnsF e G T b).length = W e := by
  rw [pAnsF, length_addConstBits _ _ (by simp [List.length_take, length_rF]; have := W_le_flagOff e G; omega)]
  simp [List.length_take, length_rF]; have := W_le_flagOff e G; omega

/-! ### Values -/

variable (x : ℕ → Bool)

theorem eval_flagF : (flagF e G b).eval x = (ibOf b (mOf e G) x).getD (flagOff e G) false := by
  rw [getD_ibOf _ _ _ (by rw [flagOff_eq]; unfold mOf; omega)]; rfl

theorem val_jF : val (jF e G b) x = bitField (ibOf b (mOf e G) x) 0 (flagOff e G) := by
  have := val_field_ibOf b (mOf e G) 0 (flagOff e G) (by rw [flagOff_eq]; unfold mOf; omega) x
  rw [Nat.add_zero] at this
  exact this

/-- The answer bound: `4T < 2^{m-1}`, from `T ≤ S`. -/
theorem fourT_lt (hT : T ≤ Sof e) : 4 * T < 2 ^ flagOff e G := by
  have h1 : 2 ^ (e + 2) ≤ 2 ^ flagOff e G := Nat.pow_le_pow_right (by omega) (by unfold flagOff W; omega)
  have : 4 * T ≤ 2 ^ (e + 2) := by
    rw [Nat.pow_succ, Nat.pow_succ]; unfold Sof at hT; omega
  have h2 : 2 ^ (e + 2) < 2 ^ flagOff e G := Nat.pow_lt_pow_right (by omega) (by unfold flagOff W; omega)
  omega

theorem eval_lt2TF (hT : T ≤ Sof e) :
    (lt2TF e G T b).eval x = true ↔ bitField (ibOf b (mOf e G) x) 0 (flagOff e G) < 2 * T := by
  rw [lt2TF, eval_ltConst_iff _ _ (by rw [length_jF, twoTb, length_nbits]), val_jF, twoTb,
    bitsVal_nbits_of_lt (by have := fourT_lt e G T hT; omega)]

theorem val_rF (hT : T ≤ Sof e) :
    val (rF e G T b) x =
      if bitField (ibOf b (mOf e G) x) 0 (flagOff e G) < 2 * T then bitField (ibOf b (mOf e G) x) 0 (flagOff e G)
      else bitField (ibOf b (mOf e G) x) 0 (flagOff e G) - 2 * T := by
  rw [rF, val_muxList _ _ _ (by rw [length_jF, length_subConstBits _ _ (by rw [length_jF, twoTb, length_nbits]), length_jF])]
  have h2T : bitsVal (twoTb e G T) = 2 * T := by
    rw [twoTb, bitsVal_nbits_of_lt (by have := fourT_lt e G T hT; omega)]
  by_cases hlt : bitField (ibOf b (mOf e G) x) 0 (flagOff e G) < 2 * T
  · rw [if_pos ((eval_lt2TF e G T b x hT).mpr hlt), if_pos hlt, val_jF]
  · rw [if_neg (by rw [eval_lt2TF e G T b x hT]; exact hlt), if_neg hlt,
      val_subConstBits _ _ (by rw [length_jF, twoTb, length_nbits]) x (by rw [h2T, val_jF]; omega), h2T, val_jF]

theorem val_pAnsF (hT : T ≤ Sof e) :
    val (pAnsF e G T b) x =
      ((if bitField (ibOf b (mOf e G) x) 0 (flagOff e G) < 2 * T then bitField (ibOf b (mOf e G) x) 0 (flagOff e G)
        else bitField (ibOf b (mOf e G) x) 0 (flagOff e G) - 2 * T) / 2 + 3) % 2 ^ W e := by
  have hW := W_le_flagOff e G
  have hlen : ((rF e G T b).tail.take (W e)).length = W e := by
    simp [List.length_take, length_rF]; omega
  rw [pAnsF, val_addConstBits_mod _ _ (by rw [hlen]; simp), hlen, val_take, val_tail, val_rF e G T b x hT,
    bitsVal_nbits_of_lt (by unfold W; rw [Nat.pow_succ, Nat.pow_succ]; have := Nat.one_le_two_pow (n := e + 2); omega),
    Nat.mod_add_mod]

theorem eval_ansOkF (hT : T ≤ Sof e) :
    (and (not (flagF e G b)) (ltConst (jF e G b) (nbits (flagOff e G) (4 * T)))).eval x =
      (!(flagF e G b).eval x && decide (bitField (ibOf b (mOf e G) x) 0 (flagOff e G) < 4 * T)) := by
  simp only [eval]
  congr 1
  rw [Bool.eq_iff_iff, eval_ltConst_iff _ _ (by simp [jF]), val_jF, bitsVal_nbits_of_lt (fourT_lt e G T hT),
    decide_eq_true_iff]

theorem length_dAns : (muxList (lt2TF e G T b) (cst 4 5) (cst 4 6)).length = 4 := by
  rw [length_muxList _ _ _ (by simp)]; simp

theorem length_vAns : (muxList ((rF e G T b).headD (const false)) (cst 3 1) (cst 3 5)).length = 3 := by
  rw [length_muxList _ _ _ (by simp)]; simp

/-- **The field formulas compute the fields of the index.** -/
theorem evalFields_litFields (hT : T ≤ Sof e) :
    evalFields (litFields e G T b) x = fieldsOf e G T (ibOf b (mOf e G) x) := by
  have hm : mOf e G = flagOff e G + 1 := by rw [flagOff_eq]; unfold mOf; omega
  have hoff : ∀ off w, off + w ≤ flagOff e G →
      val (field (b + off) w) x = bitField (ibOf b (mOf e G) x) off w :=
    fun off w h => val_field_ibOf b (mOf e G) off w (by omega) x
  have hflag := eval_flagF e G b x
  have hansOk := eval_ansOkF e G T b x hT
  rw [hflag] at hansOk
  have hQ : Qb ≤ flagOff e G := by unfold flagOff; omega
  have hGb : Gb G ≤ flagOff e G := by unfold flagOff; omega
  have hjs : ∀ k : Fin 13, jsOff e k + W e ≤ flagOff e G := fun k => by
    unfold jsOff flagOff; have := k.isLt; nlinarith
  unfold evalFields litFields fieldsOf
  simp only
  cases hb : (ibOf b (mOf e G) x).getD (flagOff e G) false
  · rw [if_neg (by simp)]
    rw [hb] at hflag hansOk
    have hmux : ∀ (as bs : List Fml) (h : as.length = bs.length),
        val (muxList (flagF e G b) as bs) x = val bs x := fun as bs h => by
      rw [val_muxList _ _ _ h, hflag]; rfl
    have h_tag : val (muxList (flagF e G b) (field (b + tagOff) 3) (cst 3 0)) x = 0 := by
      rw [hmux _ _ (by simp), val_cst, Nat.zero_mod]
    have h_t : val (muxList (flagF e G b) (field (b + tOff) (W e)) (cst (W e) 0)) x = 0 := by
      rw [hmux _ _ (by simp), val_cst, Nat.zero_mod]
    have h_q : val (muxList (flagF e G b) (field (b + qOff e) Qb) (cst Qb 0)) x = 0 := by
      rw [hmux _ _ (by simp), val_cst, Nat.zero_mod]
    have h_g : val (muxList (flagF e G b) (field (b + gOff e) (Gb G)) (cst (Gb G) 0)) x = 0 := by
      rw [hmux _ _ (by simp), val_cst, Nat.zero_mod]
    have h_js : ∀ k : Fin 13,
        val (muxList (flagF e G b) (field (b + jsOff e k) (W e)) (cst (W e) 0)) x = 0 := fun k => by
      rw [hmux _ _ (by simp), val_cst, Nat.zero_mod]
    have h_d : val (muxList (flagF e G b) (field (b + dOff e) 4)
        (muxList (lt2TF e G T b) (cst 4 5) (cst 4 6))) x =
        if bitField (ibOf b (mOf e G) x) 0 (flagOff e G) < 2 * T then 5 else 6 := by
      rw [hmux _ _ (by rw [length_dAns]; simp), val_muxList _ _ _ (by simp)]
      by_cases hlt : bitField (ibOf b (mOf e G) x) 0 (flagOff e G) < 2 * T
      · rw [if_pos ((eval_lt2TF e G T b x hT).mpr hlt), if_pos hlt, val_cst]; rfl
      · rw [if_neg (by rw [eval_lt2TF e G T b x hT]; exact hlt), if_neg hlt, val_cst]; rfl
    have h_p : val (muxList (flagF e G b) (field (b + pOff e) (W e)) (pAnsF e G T b)) x =
        ((if bitField (ibOf b (mOf e G) x) 0 (flagOff e G) < 2 * T then
          bitField (ibOf b (mOf e G) x) 0 (flagOff e G)
          else bitField (ibOf b (mOf e G) x) 0 (flagOff e G) - 2 * T) / 2 + 3) % 2 ^ W e := by
      rw [hmux _ _ (by rw [length_pAnsF]; simp), val_pAnsF e G T b x hT]
    have h_v : val (muxList (flagF e G b) (field (b + vOff e) 3)
        (muxList ((rF e G T b).headD (const false)) (cst 3 1) (cst 3 5))) x =
        if (if bitField (ibOf b (mOf e G) x) 0 (flagOff e G) < 2 * T then
          bitField (ibOf b (mOf e G) x) 0 (flagOff e G)
          else bitField (ibOf b (mOf e G) x) 0 (flagOff e G) - 2 * T) % 2 = 1 then 1 else 5 := by
      rw [hmux _ _ (by rw [length_vAns]; simp), val_muxList _ _ _ (by simp)]
      have hne : rF e G T b ≠ [] := by
        intro h; have := length_rF e G T b; rw [h] at this; simp at this; unfold flagOff at this; omega
      have hhead := headD_eval_toNat (rF e G T b) x hne
      rw [val_rF e G T b x hT] at hhead
      generalize (if bitField (ibOf b (mOf e G) x) 0 (flagOff e G) < 2 * T then
          bitField (ibOf b (mOf e G) x) 0 (flagOff e G)
          else bitField (ibOf b (mOf e G) x) 0 (flagOff e G) - 2 * T) = r at hhead ⊢
      by_cases hodd : r % 2 = 1
      · have : ((rF e G T b).headD (const false)).eval x = true := by
          cases h : ((rF e G T b).headD (const false)).eval x
          · rw [h, Bool.toNat_false] at hhead; omega
          · rfl
        rw [if_pos hodd, if_pos this, val_cst]; rfl
      · have : ((rF e G T b).headD (const false)).eval x = false := by
          cases h : ((rF e G T b).headD (const false)).eval x
          · rfl
          · rw [h, Bool.toNat_true] at hhead; omega
        rw [if_neg hodd, if_neg (by rw [this]; decide), val_cst]; rfl
    have hjsf : (fun k : Fin 13 => val (muxList (flagF e G b) (field (b + jsOff e k) (W e)) (cst (W e) 0)) x) =
        fun _ => 0 := funext h_js
    rw [hflag, hansOk, h_tag, h_t, h_q, h_g, h_d, h_p, h_v, hjsf]
    simp only [Bool.not_false, Bool.true_and]
  · rw [if_pos (by simp)]
    rw [hb] at hflag hansOk
    have hmux : ∀ (as bs : List Fml) (h : as.length = bs.length),
        val (muxList (flagF e G b) as bs) x = val as x := fun as bs h => by
      rw [val_muxList _ _ _ h, hflag]; rfl
    have hjsf : (fun k : Fin 13 => val (muxList (flagF e G b) (field (b + jsOff e k) (W e)) (cst (W e) 0)) x) =
        fun k : Fin 13 => bitField (ibOf b (mOf e G) x) (jsOff e k) (W e) := by
      funext k; rw [hmux _ _ (by simp), hoff _ _ (hjs k)]
    rw [hflag, hansOk, hmux _ _ (by simp), hmux _ _ (by simp), hmux _ _ (by rw [length_dAns]; simp),
      hmux _ _ (by rw [length_pAnsF]; simp), hmux _ _ (by rw [length_vAns]; simp),
      hmux _ _ (by simp), hmux _ _ (by simp), hjsf,
      hoff _ _ (by unfold tagOff flagOff; omega), hoff _ _ (by unfold tOff flagOff; omega),
      hoff _ _ (by unfold dOff flagOff; omega), hoff _ _ (by unfold pOff flagOff; omega),
      hoff _ _ (by unfold vOff flagOff; omega), hoff _ _ (by unfold qOff flagOff; omega),
      hoff _ _ (by unfold gOff flagOff; omega)]
    simp only [Bool.not_true, Bool.false_and]

end Lit

end MIPRE.TM.CookLevin.Desc

end

/- MIPRE.TM.CookLevin.Kinds -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/


section

/-!
# The kinds of variables, on fields and as formulas

For the fields `F` of an index, the predicates `IsCell`, `IsHead`, … saying that `F` denotes a
variable of that kind (with its range checks), the characterization of `decodeVar` by them
(`decodeVar_cell_iff`, …), and the formulas computing all of these
on the field formulas of a literal (`isCellF`, `numEqF`, …) with their semantics
(`planning/succinct-cook-levin.md`, S3).
-/

namespace MIPRE.TM.CookLevin.Desc

open SAT Cost Fml

/-! ## Numeric equality of fields -/

/-- The lengths of the field formulas of a literal. -/
structure FieldsF.Lengths (e G : ℕ) (A : FieldsF) : Prop where
  tag : A.tag.length = 3
  t : A.t.length = W e
  d : A.d.length = 4
  p : A.p.length = W e
  v : A.v.length = 3
  q : A.q.length = Qb
  js : ∀ k, (A.js k).length = W e
  g : A.g.length = Gb G

theorem litFields_lengths (e G T b : ℕ) : (litFields e G T b).Lengths e G where
  tag := by simp [litFields, length_muxList]
  t := by simp [litFields, length_muxList]
  d := by simp only [litFields]; rw [length_muxList _ _ _ (by rw [length_dAns]; simp)]; simp
  p := by simp only [litFields]; rw [length_muxList _ _ _ (by rw [length_pAnsF]; simp)]; simp
  v := by simp only [litFields]; rw [length_muxList _ _ _ (by rw [length_vAns]; simp)]; simp
  q := by simp [litFields, length_muxList]
  js k := by simp [litFields, length_muxList]
  g := by simp [litFields, length_muxList]

/-- The formula: the numeric fields of `A` and `B` agree. -/
def numEqF (A B : FieldsF) : Fml :=
  andList ([eqFields A.tag B.tag, eqFields A.t B.t, eqFields A.d B.d, eqFields A.p B.p,
    eqFields A.v B.v, eqFields A.q B.q, eqFields A.g B.g] ++
    List.ofFn fun k : Fin 13 => eqFields (A.js k) (B.js k))

/-! ## Kinds -/

section Kinds

/-- The fields denote a cell variable. -/
def IsCell (e : ℕ) (F : Fields) : Prop :=
  (F.flag = true ∧ F.tag = 0 ∧ F.t ≤ Sof e ∧ F.d < 13 ∧ F.p < numCells (Sof e) ∧ F.v < 7) ∨
  (F.flag = false ∧ F.ansOk = true ∧ F.tag = 0 ∧ F.t = 0 ∧ F.d < 7 ∧ F.p < numCells (Sof e) ∧ F.v < 7)

/-- The fields denote a head variable. -/
def IsHead (e : ℕ) (F : Fields) : Prop :=
  F.flag = true ∧ F.tag = 1 ∧ F.t ≤ Sof e ∧ F.d < 13 ∧ F.p < numCells (Sof e)

/-- The fields denote a state variable. -/
def IsState (e : ℕ) (F : Fields) : Prop := F.flag = true ∧ F.tag = 2 ∧ F.t ≤ Sof e ∧ F.q < QC

/-- The fields denote an `emitOne` variable. -/
def IsEmitOne (e : ℕ) (F : Fields) : Prop := F.flag = true ∧ F.tag = 3 ∧ F.t < Sof e

/-- The fields denote an `emitBad` variable. -/
def IsEmitBad (e : ℕ) (F : Fields) : Prop := F.flag = true ∧ F.tag = 4 ∧ F.t < Sof e

/-- The fields denote an `emitted` variable. -/
def IsEmitted (e : ℕ) (F : Fields) : Prop := F.flag = true ∧ F.tag = 5 ∧ F.t ≤ Sof e

/-- The fields denote a gate variable. -/
def IsAux (e G : ℕ) (F : Fields) : Prop :=
  F.flag = true ∧ F.tag = 6 ∧ F.t < Sof e ∧ (∀ k, F.js k < 2 * Sof e + 3) ∧ F.g < G

theorem tape_eq_inl_of_lt (d : Tape 7 6) (h : tapeCode d < 7) : d = .inl ⟨tapeCode d, h⟩ := by
  rcases d with ⟨j, hj⟩ | ⟨j, hj⟩
  · rfl
  · simp [tapeCode] at h

/-! ### Decoding by kind -/

variable (e G : ℕ)

theorem decodeVar_cell_iff (F : Fields) (t : Fin (Sof e + 1)) (d : Tape 7 6) (p : Pos (Sof e))
    (v : CellVal Interp.Sym) :
    decodeVar e G F = some (.cell t d p v) ↔
      IsCell e F ∧ F.t = t ∧ F.d = tapeCode d ∧ F.p = p ∧ F.v = symCode v := by
  constructor
  · intro h
    unfold decodeVar at h
    split at h
    · rename_i hflag
      split at h
      · rename_i htag
        split at h
        · rename_i hb
          split at h
          · rename_i d' v' hd hv
            cases h
            have hd' := tapeOfCode_eq_some hd
            have hv' := symOfCode_eq_some hv
            refine ⟨Or.inl ⟨hflag, htag, hb.1, ?_, hb.2, ?_⟩, rfl, hd'.symm, rfl, hv'.symm⟩
            · rw [← hd']; exact tapeCode_lt _
            · rw [← hv']; exact symCode_lt _
          · cases h
        · cases h
      · exfalso; split_ifs at h <;> (try split at h) <;> cases h
    · rename_i hflag
      split at h
      · rename_i hok
        split at h
        · rename_i hb
          split at h
          · rename_i v' hv
            cases h
            have hv' := symOfCode_eq_some hv
            refine ⟨Or.inr ⟨by simpa using hflag, hok.1, hok.2.1, hok.2.2, hb.1, hb.2, ?_⟩,
              by rw [hok.2.2]; rfl, by simp [tapeCode], rfl, hv'.symm⟩
            rw [← hv']; exact symCode_lt _
          · cases h
        · cases h
      · cases h
  · rintro ⟨hk, ht, hd, hp, hv⟩
    unfold decodeVar
    rcases hk with ⟨hf, htag, hb1, hb2, hb3, hb4⟩ | ⟨hf, hok, htag, ht0, hb2, hb3, hb4⟩
    · rw [if_pos hf, if_pos htag, dif_pos ⟨hb1, hb3⟩, hd, hv, tapeOfCode_tapeCode, symOfCode_symCode]
      simp only [Option.some.injEq]
      congr 1 <;> ext <;> simp [ht, hp]
    · rw [if_neg (by simp [hf]), if_pos ⟨hok, htag, ht0⟩, dif_pos ⟨hb2, hb3⟩, hv, symOfCode_symCode]
      simp only [Option.some.injEq]
      have hd' : d = .inl ⟨tapeCode d, by omega⟩ := tape_eq_inl_of_lt d (by omega)
      rw [hd']
      congr 1
      · ext; simp [← ht, ht0]
      · congr 1; ext; simp [hd]
      · ext; simp [hp]

theorem decodeVar_head_iff (F : Fields) (t : Fin (Sof e + 1)) (d : Tape 7 6) (p : Pos (Sof e)) :
    decodeVar e G F = some (.head t d p) ↔
      IsHead e F ∧ F.t = t ∧ F.d = tapeCode d ∧ F.p = p := by
  constructor
  · intro h
    unfold decodeVar at h
    split at h
    · rename_i hflag
      split at h
      · exfalso; split_ifs at h <;> (try split at h) <;> cases h
      · split at h
        · rename_i htag
          split at h
          · rename_i hb
            split at h
            · rename_i d' hd
              cases h
              have hd' := tapeOfCode_eq_some hd
              exact ⟨⟨hflag, htag, hb.1, by rw [← hd']; exact tapeCode_lt _, hb.2⟩, rfl, hd'.symm, rfl⟩
            · cases h
          · cases h
        · exfalso; split_ifs at h <;> (try split at h) <;> cases h
    · exfalso; split_ifs at h <;> (try split at h) <;> cases h
  · rintro ⟨⟨hf, htag, hb1, hb2, hb3⟩, ht, hd, hp⟩
    unfold decodeVar
    rw [if_pos hf, if_neg (by rw [htag]; decide), if_pos htag, dif_pos ⟨hb1, hb3⟩, hd, tapeOfCode_tapeCode]
    simp only [Option.some.injEq]
    congr 1 <;> ext <;> simp [ht, hp]

theorem decodeVar_state_iff (F : Fields) (t : Fin (Sof e + 1)) (q : Option Interp.Ctl) :
    decodeVar e G F = some (.state t q) ↔ IsState e F ∧ F.t = t ∧ F.q = qCode q := by
  constructor
  · intro h
    unfold decodeVar at h
    split at h
    · rename_i hflag
      split at h
      · exfalso; split_ifs at h <;> (try split at h) <;> cases h
      · split at h
        · exfalso; split_ifs at h <;> (try split at h) <;> cases h
        · split at h
          · rename_i htag
            split at h
            · rename_i hb
              split at h
              · rename_i q' hq
                cases h
                have hq' := qOfCode_eq_some hq
                exact ⟨⟨hflag, htag, hb, by rw [← hq']; exact qCode_lt _⟩, rfl, hq'.symm⟩
              · cases h
            · cases h
          · exfalso; split_ifs at h <;> (try split at h) <;> cases h
    · exfalso; split_ifs at h <;> (try split at h) <;> cases h
  · rintro ⟨⟨hf, htag, hb1, hb2⟩, ht, hq⟩
    unfold decodeVar
    rw [if_pos hf, if_neg (by rw [htag]; decide), if_neg (by rw [htag]; decide), if_pos htag,
      dif_pos hb1, hq, qOfCode_qCode]
    simp only [Option.some.injEq]
    congr 1; ext; simp [ht]

theorem decodeVar_emitOne_iff (F : Fields) (t : Fin (Sof e)) :
    decodeVar e G F = some (.emitOne t) ↔ IsEmitOne e F ∧ F.t = t := by
  constructor
  · intro h
    unfold decodeVar at h
    split at h
    · rename_i hflag
      split at h
      · exfalso; split_ifs at h <;> (try split at h) <;> cases h
      · split at h
        · exfalso; split_ifs at h <;> (try split at h) <;> cases h
        · split at h
          · exfalso; split_ifs at h <;> (try split at h) <;> cases h
          · split at h
            · rename_i htag
              split at h
              · rename_i hb
                cases h
                exact ⟨⟨hflag, htag, hb⟩, rfl⟩
              · cases h
            · exfalso; split_ifs at h <;> (try split at h) <;> cases h
    · exfalso; split_ifs at h <;> (try split at h) <;> cases h
  · rintro ⟨⟨hf, htag, hb⟩, ht⟩
    unfold decodeVar
    rw [if_pos hf, if_neg (by rw [htag]; decide), if_neg (by rw [htag]; decide),
      if_neg (by rw [htag]; decide), if_pos htag, dif_pos hb]
    simp only [Option.some.injEq]
    congr 1; ext; simp [ht]

theorem decodeVar_emitBad_iff (F : Fields) (t : Fin (Sof e)) :
    decodeVar e G F = some (.emitBad t) ↔ IsEmitBad e F ∧ F.t = t := by
  constructor
  · intro h
    unfold decodeVar at h
    split at h
    · rename_i hflag
      split at h
      · exfalso; split_ifs at h <;> (try split at h) <;> cases h
      · split at h
        · exfalso; split_ifs at h <;> (try split at h) <;> cases h
        · split at h
          · exfalso; split_ifs at h <;> (try split at h) <;> cases h
          · split at h
            · exfalso; split_ifs at h <;> (try split at h) <;> cases h
            · split at h
              · rename_i htag
                split at h
                · rename_i hb
                  cases h
                  exact ⟨⟨hflag, htag, hb⟩, rfl⟩
                · cases h
              · exfalso; split_ifs at h <;> (try split at h) <;> cases h
    · exfalso; split_ifs at h <;> (try split at h) <;> cases h
  · rintro ⟨⟨hf, htag, hb⟩, ht⟩
    unfold decodeVar
    rw [if_pos hf, if_neg (by rw [htag]; decide), if_neg (by rw [htag]; decide),
      if_neg (by rw [htag]; decide), if_neg (by rw [htag]; decide), if_pos htag, dif_pos hb]
    simp only [Option.some.injEq]
    congr 1; ext; simp [ht]

theorem decodeVar_emitted_iff (F : Fields) (t : Fin (Sof e + 1)) :
    decodeVar e G F = some (.emitted t) ↔ IsEmitted e F ∧ F.t = t := by
  constructor
  · intro h
    unfold decodeVar at h
    split at h
    · rename_i hflag
      split at h
      · exfalso; split_ifs at h <;> (try split at h) <;> cases h
      · split at h
        · exfalso; split_ifs at h <;> (try split at h) <;> cases h
        · split at h
          · exfalso; split_ifs at h <;> (try split at h) <;> cases h
          · split at h
            · exfalso; split_ifs at h <;> (try split at h) <;> cases h
            · split at h
              · exfalso; split_ifs at h <;> (try split at h) <;> cases h
              · split at h
                · rename_i htag
                  split at h
                  · rename_i hb
                    cases h
                    exact ⟨⟨hflag, htag, hb⟩, rfl⟩
                  · cases h
                · exfalso; split_ifs at h <;> (try split at h) <;> cases h
    · exfalso; split_ifs at h <;> (try split at h) <;> cases h
  · rintro ⟨⟨hf, htag, hb⟩, ht⟩
    unfold decodeVar
    rw [if_pos hf, if_neg (by rw [htag]; decide), if_neg (by rw [htag]; decide),
      if_neg (by rw [htag]; decide), if_neg (by rw [htag]; decide), if_neg (by rw [htag]; decide),
      if_pos htag, dif_pos hb]
    simp only [Option.some.injEq]
    congr 1; ext; simp [ht]

theorem decodeVar_aux_iff (F : Fields) (t : Fin (Sof e)) (js : Tape 7 6 → Center (Sof e)) (g : Fin G) :
    decodeVar e G F = some (.aux t js g) ↔
      IsAux e G F ∧ F.t = t ∧ (∀ d, F.js ⟨tapeCode d, tapeCode_lt d⟩ = js d) ∧ F.g = g := by
  constructor
  · intro h
    unfold decodeVar at h
    split at h
    · rename_i hflag
      split at h
      · exfalso; split_ifs at h <;> (try split at h) <;> cases h
      · split at h
        · exfalso; split_ifs at h <;> (try split at h) <;> cases h
        · split at h
          · exfalso; split_ifs at h <;> (try split at h) <;> cases h
          · split at h
            · exfalso; split_ifs at h <;> (try split at h) <;> cases h
            · split at h
              · exfalso; split_ifs at h <;> (try split at h) <;> cases h
              · split at h
                · exfalso; split_ifs at h <;> (try split at h) <;> cases h
                · split at h
                  · rename_i htag
                    split at h
                    · rename_i hb
                      cases h
                      exact ⟨⟨hflag, htag, hb.1, hb.2.1, hb.2.2⟩, rfl, fun d => rfl, rfl⟩
                    · cases h
                  · cases h
    · exfalso; split_ifs at h <;> (try split at h) <;> cases h
  · rintro ⟨⟨hf, htag, hb1, hb2, hb3⟩, ht, hjs, hg⟩
    unfold decodeVar
    rw [if_pos hf, if_neg (by rw [htag]; decide), if_neg (by rw [htag]; decide),
      if_neg (by rw [htag]; decide), if_neg (by rw [htag]; decide), if_neg (by rw [htag]; decide),
      if_neg (by rw [htag]; decide), if_pos htag, dif_pos ⟨hb1, hb2, hb3⟩]
    simp only [Option.some.injEq]
    congr 1
    · ext; simp [ht]
    · funext d; ext; simp [hjs d]
    · ext; simp [hg]

/-! ### Kinds as formulas -/

/-- The formula: `A` denotes a cell variable. -/
def isCellF (A : FieldsF) : Fml :=
  or (andList [A.flag, eqConst A.tag (nbits 3 0), ltConst A.t (nbits (W e) (Sof e + 1)),
      ltConst A.d (nbits 4 13), ltConst A.p (nbits (W e) (numCells (Sof e))), ltConst A.v (nbits 3 7)])
    (andList [not A.flag, A.ansOk, eqConst A.tag (nbits 3 0), eqConst A.t (nbits (W e) 0),
      ltConst A.d (nbits 4 7), ltConst A.p (nbits (W e) (numCells (Sof e))), ltConst A.v (nbits 3 7)])

/-- The formula: `A` denotes a head variable. -/
def isHeadF (A : FieldsF) : Fml :=
  andList [A.flag, eqConst A.tag (nbits 3 1), ltConst A.t (nbits (W e) (Sof e + 1)),
    ltConst A.d (nbits 4 13), ltConst A.p (nbits (W e) (numCells (Sof e)))]

/-- The formula: `A` denotes a state variable. -/
def isStateF (A : FieldsF) : Fml :=
  andList [A.flag, eqConst A.tag (nbits 3 2), ltConst A.t (nbits (W e) (Sof e + 1)),
    ltConst A.q (nbits Qb QC)]

/-- The formula: `A` denotes an `emitOne` variable. -/
def isEmitOneF (A : FieldsF) : Fml :=
  andList [A.flag, eqConst A.tag (nbits 3 3), ltConst A.t (nbits (W e) (Sof e))]

/-- The formula: `A` denotes an `emitBad` variable. -/
def isEmitBadF (A : FieldsF) : Fml :=
  andList [A.flag, eqConst A.tag (nbits 3 4), ltConst A.t (nbits (W e) (Sof e))]

/-- The formula: `A` denotes an `emitted` variable. -/
def isEmittedF (A : FieldsF) : Fml :=
  andList [A.flag, eqConst A.tag (nbits 3 5), ltConst A.t (nbits (W e) (Sof e + 1))]

/-- The formula: `A` denotes a gate variable. -/
def isAuxF (A : FieldsF) : Fml :=
  andList ([A.flag, eqConst A.tag (nbits 3 6), ltConst A.t (nbits (W e) (Sof e)),
    ltConst A.g (nbits (Gb G) G)] ++
    List.ofFn fun k : Fin 13 => ltConst (A.js k) (nbits (W e) (2 * Sof e + 3)))

section KindFormulas

variable {A : FieldsF} (hA : A.Lengths e G) (x : ℕ → Bool)
include hA

theorem eval_eqTag (k : ℕ) (hk : k < 8) :
    (eqConst A.tag (nbits 3 k)).eval x = true ↔ val A.tag x = k := by
  rw [eval_eqConst_iff _ _ (by rw [hA.tag, length_nbits]), bitsVal_nbits_of_lt hk]

theorem eval_ltT (k : ℕ) (hk : k < 2 ^ W e) :
    (ltConst A.t (nbits (W e) k)).eval x = true ↔ val A.t x < k := by
  rw [eval_ltConst_iff _ _ (by rw [hA.t, length_nbits]), bitsVal_nbits_of_lt hk]

theorem eval_ltD (k : ℕ) (hk : k < 16) :
    (ltConst A.d (nbits 4 k)).eval x = true ↔ val A.d x < k := by
  rw [eval_ltConst_iff _ _ (by rw [hA.d, length_nbits]), bitsVal_nbits_of_lt hk]

theorem eval_ltP (k : ℕ) (hk : k < 2 ^ W e) :
    (ltConst A.p (nbits (W e) k)).eval x = true ↔ val A.p x < k := by
  rw [eval_ltConst_iff _ _ (by rw [hA.p, length_nbits]), bitsVal_nbits_of_lt hk]

theorem eval_ltV (k : ℕ) (hk : k < 8) :
    (ltConst A.v (nbits 3 k)).eval x = true ↔ val A.v x < k := by
  rw [eval_ltConst_iff _ _ (by rw [hA.v, length_nbits]), bitsVal_nbits_of_lt hk]

omit hA in
theorem S_succ_lt : Sof e + 1 < 2 ^ W e := by
  have := numCells_lt_two_pow_W e; unfold numCells at this; omega

theorem eval_isCellF : (isCellF e A).eval x = true ↔ IsCell e (evalFields A x) := by
  have hS := S_succ_lt e
  have hC := numCells_lt_two_pow_W e
  simp only [isCellF, IsCell, evalFields, eval, Bool.or_eq_true, eval_andList_eq_true,
    List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true, and_true, Bool.not_eq_true',
    eval_eqTag e G hA x 0 (by omega), eval_ltT e G hA x _ hS, eval_ltD e G hA x 13 (by omega),
    eval_ltD e G hA x 7 (by omega), eval_ltP e G hA x _ hC, eval_ltV e G hA x 7 (by omega),
    eval_eqConst_iff A.t (nbits (W e) 0) (by rw [hA.t, length_nbits]), bitsVal_nbits, Nat.zero_mod,
    Nat.lt_succ_iff]

theorem eval_isHeadF : (isHeadF e A).eval x = true ↔ IsHead e (evalFields A x) := by
  have hS := S_succ_lt e
  have hC := numCells_lt_two_pow_W e
  simp only [isHeadF, IsHead, evalFields, eval_andList_eq_true, List.forall_mem_cons,
    List.not_mem_nil, false_imp_iff, implies_true, and_true, eval_eqTag e G hA x 1 (by omega), eval_ltT e G hA x _ hS,
    eval_ltD e G hA x 13 (by omega), eval_ltP e G hA x _ hC, Nat.lt_succ_iff]

theorem eval_isStateF : (isStateF e A).eval x = true ↔ IsState e (evalFields A x) := by
  have hS := S_succ_lt e
  simp only [isStateF, IsState, evalFields, eval_andList_eq_true, List.forall_mem_cons,
    List.not_mem_nil, false_imp_iff, implies_true, and_true, eval_eqTag e G hA x 2 (by omega), eval_ltT e G hA x _ hS,
    eval_ltConst_iff A.q (nbits Qb QC) (by rw [hA.q, length_nbits]), bitsVal_nbits_of_lt QC_lt_two_pow_Qb,
    Nat.lt_succ_iff]

theorem eval_isEmitOneF : (isEmitOneF e A).eval x = true ↔ IsEmitOne e (evalFields A x) := by
  have hS := S_succ_lt e
  simp only [isEmitOneF, IsEmitOne, evalFields, eval_andList_eq_true, List.forall_mem_cons,
    List.not_mem_nil, false_imp_iff, implies_true, and_true, eval_eqTag e G hA x 3 (by omega), eval_ltT e G hA x (Sof e) (by omega)]

theorem eval_isEmitBadF : (isEmitBadF e A).eval x = true ↔ IsEmitBad e (evalFields A x) := by
  have hS := S_succ_lt e
  simp only [isEmitBadF, IsEmitBad, evalFields, eval_andList_eq_true, List.forall_mem_cons,
    List.not_mem_nil, false_imp_iff, implies_true, and_true, eval_eqTag e G hA x 4 (by omega), eval_ltT e G hA x (Sof e) (by omega)]

theorem eval_isEmittedF : (isEmittedF e A).eval x = true ↔ IsEmitted e (evalFields A x) := by
  have hS := S_succ_lt e
  simp only [isEmittedF, IsEmitted, evalFields, eval_andList_eq_true, List.forall_mem_cons,
    List.not_mem_nil, false_imp_iff, implies_true, and_true, eval_eqTag e G hA x 5 (by omega), eval_ltT e G hA x _ hS,
    Nat.lt_succ_iff]

theorem eval_isAuxF : (isAuxF e G A).eval x = true ↔ IsAux e G (evalFields A x) := by
  have hS := S_succ_lt e
  have hC := numCells_lt_two_pow_W e
  have h2 : 2 * Sof e + 3 < 2 ^ W e := by unfold numCells at hC; omega
  simp only [isAuxF, IsAux, evalFields, eval_andList_eq_true, List.mem_append, List.mem_cons,
    List.mem_ofFn, List.not_mem_nil, or_false]
  constructor
  · intro h
    refine ⟨h _ (Or.inl (Or.inl rfl)), ?_, ?_, fun k => ?_, ?_⟩
    · exact (eval_eqTag e G hA x 6 (by omega)).mp (h _ (Or.inl (Or.inr (Or.inl rfl))))
    · exact (eval_ltT e G hA x _ (by omega)).mp (h _ (Or.inl (Or.inr (Or.inr (Or.inl rfl)))))
    · have := h _ (Or.inr ⟨k, rfl⟩)
      rwa [eval_ltConst_iff _ _ (by rw [hA.js, length_nbits]), bitsVal_nbits_of_lt h2] at this
    · have := h _ (Or.inl (Or.inr (Or.inr (Or.inr rfl))))
      rwa [eval_ltConst_iff _ _ (by rw [hA.g, length_nbits]), bitsVal_nbits_of_lt (G_lt_two_pow_Gb G)] at this
  · rintro ⟨h1, h2', h3, h4, h5⟩ f hf
    rcases hf with (rfl | rfl | rfl | rfl) | ⟨k, rfl⟩
    · exact h1
    · exact (eval_eqTag e G hA x 6 (by omega)).mpr h2'
    · exact (eval_ltT e G hA x _ (by omega)).mpr h3
    · rw [eval_ltConst_iff _ _ (by rw [hA.g, length_nbits]), bitsVal_nbits_of_lt (G_lt_two_pow_Gb G)]
      exact h5
    · rw [eval_ltConst_iff _ _ (by rw [hA.js, length_nbits]), bitsVal_nbits_of_lt h2]
      exact h4 k

end KindFormulas

end Kinds

end MIPRE.TM.CookLevin.Desc

end

/- MIPRE.TM.CookLevin.PcpClauses -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/



section

/-!
# Clause indices and the five Boolean PCP blocks

The describer reads five little-endian indices followed by their signs. This
module identifies that input format with the Boolean coordinates used by the
low-degree PCP, including both directions of the index encoding.
-/

namespace MIPRE.SAT

open Cost LowDegree MvPolynomial

/-- A Boolean cube point as a little-endian index. -/
def cubeIndex {m : ℕ} (y : Fin m → Bool) : Fin (2 ^ m) :=
  ⟨bitsVal (List.ofFn y), by simpa using bitsVal_lt (List.ofFn y)⟩

/-- The Boolean cube point named by a little-endian index. -/
def indexCube {m : ℕ} (i : Fin (2 ^ m)) : Fin m → Bool := fun j => i.val.testBit j

@[simp] theorem bitsOfNat_cubeIndex {m : ℕ} (y : Fin m → Bool) :
    bitsOfNat m (cubeIndex y) = List.ofFn y := by
  simpa [cubeIndex] using TM.CookLevin.Desc.bitsOfNat_bitsVal (List.ofFn y)

@[simp] theorem cubeIndex_indexCube {m : ℕ} (i : Fin (2 ^ m)) : cubeIndex (indexCube i) = i := by
  apply Fin.ext
  change bitsVal (bitsOfNat m i) = i
  rw [TM.CookLevin.Desc.bitsVal_bitsOfNat, Nat.mod_eq_of_lt i.isLt]

@[simp] theorem indexCube_cubeIndex {m : ℕ} (y : Fin m → Bool) : indexCube (cubeIndex y) = y := by
  apply List.ofFn_injective
  exact bitsOfNat_cubeIndex y

/-- The concrete bijection used when decoding the five answer assignments. -/
def cubeIndexEquiv (m : ℕ) : (Fin m → Bool) ≃ Fin (2 ^ m) where
  toFun := cubeIndex
  invFun := indexCube
  left_inv := indexCube_cubeIndex
  right_inv := cubeIndex_indexCube

theorem bitsOfNat_injective_fin (m : ℕ) :
    Function.Injective (fun i : Fin (2 ^ m) => bitsOfNat m i) := by
  intro i j h
  apply Fin.ext
  have hv := congrArg bitsVal h
  simpa only [TM.CookLevin.Desc.bitsVal_bitsOfNat, Nat.mod_eq_of_lt i.isLt,
    Nat.mod_eq_of_lt j.isLt] using hv

/-- Equal-width clause encodings lose neither an index nor a sign. -/
theorem clauseInput5_injective (m : ℕ) : Function.Injective (clauseInput5 m m) := by
  rintro ⟨⟨a, sa⟩, ⟨b, sb⟩, ⟨c, sc⟩, ⟨d, sd⟩, ⟨e, se⟩⟩
    ⟨⟨a', sa'⟩, ⟨b', sb'⟩, ⟨c', sc'⟩, ⟨d', sd'⟩, ⟨e', se'⟩⟩ h
  simp only [clauseInput5, List.append_assoc] at h
  obtain ⟨ha, h⟩ := List.append_inj h (by simp)
  obtain ⟨hb, h⟩ := List.append_inj h (by simp)
  obtain ⟨hc, h⟩ := List.append_inj h (by simp)
  obtain ⟨hd, h⟩ := List.append_inj h (by simp)
  obtain ⟨he, h⟩ := List.append_inj h (by simp)
  have ha' := bitsOfNat_injective_fin m ha
  have hb' := bitsOfNat_injective_fin m hb
  have hc' := bitsOfNat_injective_fin m hc
  have hd' := bitsOfNat_injective_fin m hd
  have he' := bitsOfNat_injective_fin m he
  simp only [List.cons.injEq] at h
  obtain ⟨rfl, rfl, rfl, rfl, rfl, _⟩ := h
  subst a'; subst b'; subst c'; subst d'; subst e'
  rfl

namespace Clause5

variable {V : Type*}

/-- Uniformly indexed literals of a clause with equally sized variable blocks. -/
def literals (c : Clause5 V V V V V) : Fin 5 → Lit V :=
  ![c.l₁, c.l₂, c.l₃, c.l₄, c.l₅]

def ofLiterals (l : Fin 5 → Lit V) : Clause5 V V V V V :=
  ⟨l 0, l 1, l 2, l 3, l 4⟩

@[simp] theorem literals_ofLiterals (l : Fin 5 → Lit V) : (ofLiterals l).literals = l := by
  funext i
  fin_cases i <;> rfl

@[simp] theorem ofLiterals_literals (c : Clause5 V V V V V) : ofLiterals c.literals = c := by
  cases c
  rfl

theorem lit_true_iff (l : Lit V) (a : V → Bool) : l.eval a = true ↔ a l.var = l.pos := by
  cases h : l.pos <;> cases ha : a l.var <;> simp [Lit.eval, h, ha]

/-- The five Boolean disjuncts are precisely the satisfying-literal condition
in the algebraic PCP completeness and decoding lemmas. -/
theorem eval_iff_exists (c : Clause5 V V V V V) (a : Fin 5 → V → Bool) :
    c.eval (a 0) (a 1) (a 2) (a 3) (a 4) = true ↔
      ∃ i : Fin 5, a i (c.literals i).var = (c.literals i).pos := by
  simp only [Clause5.eval, Bool.or_eq_true, lit_true_iff]
  constructor
  · rintro ((((h | h) | h) | h) | h)
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩
    · exact ⟨3, h⟩
    · exact ⟨4, h⟩
  · rintro ⟨i, hi⟩
    fin_cases i <;> simp_all [literals]

end Clause5

namespace PcpParams

/-- The clause described by the first five blocks and sign coordinates of a point. -/
def pointClause (P : PcpParams) (y : Fin P.m' → Bool) :
    Clause5 (Fin (2 ^ P.m)) (Fin (2 ^ P.m)) (Fin (2 ^ P.m))
      (Fin (2 ^ P.m)) (Fin (2 ^ P.m)) :=
  Clause5.ofLiterals (fun i => ⟨cubeIndex (P.block i y), y (P.signIndex i)⟩)

@[simp] theorem pointClause_literals (P : PcpParams) (y : Fin P.m' → Bool) (i : Fin 5) :
    (P.pointClause y).literals i = ⟨cubeIndex (P.block i y), y (P.signIndex i)⟩ := by
  simp [pointClause]

/-- The circuit-input slice of a Boolean PCP point. -/
def inputSlice (P : PcpParams) (y : Fin P.m' → Bool) : List Bool :=
  List.ofFn (fun j : Fin (5 * P.m + 5) => y ⟨j, by have := j.isLt; unfold m'; omega⟩)

@[simp] theorem length_inputSlice (P : PcpParams) (y : Fin P.m' → Bool) :
    (P.inputSlice y).length = 5 * P.m + 5 := List.length_ofFn

/-- The describer's actual input order agrees with the five PCP blocks and signs. -/
theorem clauseInput5_pointClause (P : PcpParams) (y : Fin P.m' → Bool) :
    clauseInput5 P.m P.m (P.pointClause y) = P.inputSlice y := by
  have hb (i : Fin 5) : P.block i y = fun j => y (P.blockIndex i j) := rfl
  simp only [pointClause, Clause5.ofLiterals, clauseInput5, bitsOfNat_cubeIndex]
  unfold inputSlice
  rw [List.ofFn_add, List.ofFn_mul]
  simp only [List.ofFn_succ, List.ofFn_zero, List.flatten_cons, List.flatten_nil,
    List.append_nil, List.append_assoc]
  simp [hb, PcpParams.blockIndex, PcpParams.signIndex]

/-- Extend a described clause to a PCP point, initially setting all gate
coordinates to false. Those coordinates may subsequently be replaced by a witness. -/
def pointFromClause (P : PcpParams)
    (c : Clause5 (Fin (2 ^ P.m)) (Fin (2 ^ P.m)) (Fin (2 ^ P.m))
      (Fin (2 ^ P.m)) (Fin (2 ^ P.m))) : Fin P.m' → Bool :=
  fun j => (clauseInput5 P.m P.m c).getD j false

theorem inputSlice_pointFromClause (P : PcpParams)
    (c : Clause5 (Fin (2 ^ P.m)) (Fin (2 ^ P.m)) (Fin (2 ^ P.m))
      (Fin (2 ^ P.m)) (Fin (2 ^ P.m))) :
    P.inputSlice (P.pointFromClause c) = clauseInput5 P.m P.m c := by
  apply List.ext_getElem
  · simp only [length_inputSlice, length_clauseInput5]
    omega
  · intro i hi hj
    simp only [inputSlice, List.getElem_ofFn, pointFromClause,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]

@[simp] theorem pointClause_pointFromClause (P : PcpParams)
    (c : Clause5 (Fin (2 ^ P.m)) (Fin (2 ^ P.m)) (Fin (2 ^ P.m))
      (Fin (2 ^ P.m)) (Fin (2 ^ P.m))) : P.pointClause (P.pointFromClause c) = c := by
  apply clauseInput5_injective P.m
  rw [clauseInput5_pointClause, inputSlice_pointFromClause]

@[simp] theorem sign_pointFromClause (P : PcpParams)
    (c : Clause5 (Fin (2 ^ P.m)) (Fin (2 ^ P.m)) (Fin (2 ^ P.m))
      (Fin (2 ^ P.m)) (Fin (2 ^ P.m))) (i : Fin 5) :
    P.pointFromClause c (P.signIndex i) = (c.literals i).pos := by
  have h := congrArg (fun d => (d.literals i).pos) (P.pointClause_pointFromClause c)
  simpa only [pointClause_literals] using h

end PcpParams

end MIPRE.SAT

end


