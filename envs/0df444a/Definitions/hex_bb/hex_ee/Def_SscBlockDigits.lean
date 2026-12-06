-- Prove2me | Definitions.hex_bb.hex_ee.Def_SscBlockDigits
-- name    : SscBlockDigits
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:28:03.527195+00:00
-- url     : https://prove2.me/theorems/bbee30ae-a95a-5948-b631-ed89eea60e6a
-- title:
--   Bit widths for ranked subsets
-- statement:
--   The encoded width is the ceiling of the base-two logarithm of the binomial coefficient, including zero-width blocks.

import Definitions.hex_cf.hex_01.Def_SscUnrankWord
import Definitions.hex_ba.hex_7d.Def_SscModulusParameters

namespace Ssc.BlockDigits

open D1 WordCode WordFunction SetMask CoverTests

def width (n k : ℕ) := Nat.clog 2 (n.choose k)

theorem widthLe (n k : ℕ) : width n k≤n :=
  (Nat.clog_le_iff_le_pow (by decide : 1<2)).2 (Nat.choose_le_two_pow n k)

theorem below (n p : ℕ) : tally n (fun j=>decide (j<p))=min n p := by
  induction n with
  | zero => simp [tally,WordSelection.indices]
  | succ n ih =>
    change ((List.range (n+1)).filter (fun j=>decide (j<p))).length=_
    rw [List.range_succ,List.filter_append,List.length_append]
    change tally n (fun j=>decide (j<p))+_=_
    rw [ih]
    by_cases h : n<p <;> simp [h] <;> omega

theorem chooseValue (n k : ℕ) : bitsValue (PascalTape.digit (n+1) (n.choose k))=n.choose k := by
  apply UnrankWord.value
  have bound := Nat.choose_le_two_pow n k
  have h := Nat.two_pow_pos n
  rw [pow_succ]; omega

variable {b : ℕ} {n k : Store b→ℕ}

noncomputable def widthCode (alu : BinaryMagnitude.Sound) (N : Number n) (K : Number k) :
    Number (fun s=>width (n s) (k s)) := by
  let c := PascalTape.choose alu (plus N (constant 1)) N K
  let j := headIndex b
  let a := join (BinaryMagnitude.pad (literal []) j) (literal [true])
  apply (number (neg (BinaryMagnitude.atMost alu (lift c) a)) N).convert
  intro s
  apply congrArg natWord
  calc
    _ = tally (n s) (fun j=>decide (j<width (n s) (k s))) := by
      apply congrArg (tally (n s))
      funext i
      simp only [Fin.tail_cons,Fin.cons_zero,lengthNat,chooseValue]
      rw [show WordChunk.padded i []=List.replicate i false from by simpa using EntryEncoding.padZero [] i,
        ModulusParameters.highest]
      change (!decide ((n s).choose (k s)≤2^i))=decide (i<Nat.clog 2 ((n s).choose (k s)))
      by_cases h : 2^i<(n s).choose (k s) <;> simp [Nat.lt_clog_iff_pow_lt (by decide : 1<2),h,show ((n s).choose (k s)≤2^i) ↔ ¬2^i<(n s).choose (k s) from not_lt.symm]
    _ = _ := by rw [below,Nat.min_eq_right (widthLe ..)]

def slice (bits : List Bool) (off w : ℕ) := (bits.drop off).take w

def sliceCode {x : Store b→List Bool} {i w : Store b→ℕ} (X : Routine x) (I : Number i) (W : Number w) :
    Routine (fun s=>slice (x s) (i s) (w s)) :=
  (two (checked WordLimit.takePrefix) (BinaryMagnitude.skip X I) W).convert (fun s=>by
    change ((x s).drop (i s)).take (natWord (w s)).length=_
    rw [lengthNat]; rfl)

theorem segment (a x b : List Bool) : slice (a++x++b) a.length x.length=x := by simp [slice,List.append_assoc]

end Ssc.BlockDigits


