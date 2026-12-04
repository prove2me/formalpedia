-- Prove2me | Definitions.hex_a7.hex_44.Def_BinUnique
-- name    : BinUnique
-- status  : Definition
-- author  : @loader3229
-- created : 2026-12-03T12:56:42.063011+00:00
-- url     : https://prove2.me/theorems/a744c3dc-50b4-5e4b-9b5f-2c11915fe9dc
-- title:
--   Uniqueness of binary words by length and value
-- statement:
--   Two bit lists of the same length with the same bit value are equal; equivalently, a multitape-tape word of a given length is determined by its bit value.
--
--   This elementary uniqueness lemma is used to identify the product word produced by the simulated machine with the canonical binary representation of the integer product.
-- source:
--   OpenAI, The logarithmic exponent of integer multiplication on tapes, November 24 2026, preprint, p. 5, Theorem 5.1; Lean formalization in ComparatorChallenges/NearSquareRootMultiplication.lean.

import Mathlib
import Definitions.hex_9f.hex_87.Def_OAIIntMulTapeModel
import Definitions.hex_47.hex_ff.Def_IntMul_MultitapeModel

/-!
Uniqueness of the big-endian binary representation used by the two integer-multiplication
models: a bit list is completely determined by its length and by its `bitValue`.
-/

open OAI.Computability.IntegerMultiplication

/-- Folding a singleton append applies the step function once at the end. -/
private lemma foldl_append_singleton (f : ℕ → Bool → ℕ) (a : ℕ) (b : Bool) (s : List Bool) :
    (s ++ [b]).foldl f a = f (s.foldl f a) b := by
  induction s generalizing a with
  | nil => simp
  | cons x xs ih => simp [ih (f a x)]

/-- Appending a least-significant bit shifts the value left and adds that bit. -/
private lemma bitValue_snoc (s : List Bool) (b : Bool) :
    bitValue (s ++ [b]) = 2 * bitValue s + b.toNat := by
  simp [bitValue]

/-- `bin k z` is big-endian, so appending one least-significant bit to the value appends
one bit to the right of the representation. -/
private lemma bin_snoc (k : ℕ) (w : ℕ) (b : Bool) :
    IntMul.bin (k + 1) (2 * w + b.toNat) = IntMul.bin k w ++ [b] := by
  rw [← Nat.bit_val b w]
  apply List.ext_getElem
  · simp [IntMul.bin]
  · intro i hi₁ hi₂
    simp [IntMul.bin] at hi₁ hi₂
    simp only [IntMul.bin, List.getElem_ofFn]
    by_cases hik : i < k
    · have hsub : k + 1 - 1 - i = (k - 1 - i) + 1 := by omega
      rw [hsub, Nat.testBit_bit_succ]
      simp [List.getElem_append_left, hik]
    · have hik_eq : i = k := by omega
      subst i
      simp

/-- Every bit list is exactly the `bin` encoding of its own length and value. -/
private lemma bin_bitValue (z : List Bool) :
    z = IntMul.bin z.length (bitValue z) := by
  induction z using List.reverseRecOn with
  | nil => simp [IntMul.bin, bitValue]
  | append_singleton s b ih =>
      rw [bitValue_snoc]
      simp only [List.length_append, List.length_singleton]
      calc
        s ++ [b] = IntMul.bin s.length (bitValue s) ++ [b] :=
          congrArg (fun l => l ++ [b]) ih
        _ = IntMul.bin (s.length + 1) (2 * bitValue s + b.toNat) :=
          (bin_snoc s.length (bitValue s) b).symm

lemma eq_bin_of_length_bitValue {z : List Bool} {n v : ℕ}
    (hz : z.length = n) (hv : bitValue z = v) :
    z = IntMul.bin n v := by
  subst n
  subst v
  exact bin_bitValue z

lemma tapeOf_eq_of_length_bitValue {z w : List Bool} (hz : z.length = w.length)
    (hv : bitValue z = bitValue w) : z = w := by
  calc
    z = IntMul.bin z.length (bitValue z) := bin_bitValue z
    _ = IntMul.bin w.length (bitValue w) := by rw [hz, hv]
    _ = w := (bin_bitValue w).symm


