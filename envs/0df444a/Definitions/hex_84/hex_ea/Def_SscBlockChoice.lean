-- Prove2me | Definitions.hex_84.hex_ea.Def_SscBlockChoice
-- name    : SscBlockChoice
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:28:39.165517+00:00
-- url     : https://prove2.me/theorems/84eaf3ef-896f-5146-b2ef-d19740b12fda
-- title:
--   Block selections and their ranks
-- statement:
--   Every prescribed subset is represented by a bit string of binomial width.

import Definitions.hex_ef.hex_b4.Def_SscCoverPiece

namespace Ssc.BlockChoice

open D1 WordCode WordFunction SetMask UnrankCursor
attribute [local irreducible] UnrankWord.decoded

def take (n k : ℕ) (x : List Bool) := SetMask.read n
  (UnrankWord.decoded (TapeTask.threeWords (natWord n) (natWord k) x))

theorem spent (n : ℕ) (a : Acc) :
    (finish n a).quota+(finish n a).suffix.count true=a.quota+a.suffix.count true := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [finish,ih]
    unfold move
    split
    · rename_i h; simp; omega
    · simp

theorem exhausted (n : ℕ) (a : Acc) (hq : a.quota≤n) : (finish n a).quota=0 := by
  induction n generalizing a with
  | zero => simpa [finish] using hq
  | succ n ih =>
    rw [finish]; apply ih
    unfold move
    split
    · simp;omega
    · rename_i no
      by_cases big : a.quota=n+1
      · have value : n.choose a.quota=0 := Nat.choose_eq_zero_of_lt (by omega)
        exact (no ⟨by omega,by rw [value]; omega⟩).elim
      · simp;omega

theorem cardRead (n : ℕ) (xs : List Bool) (len : xs.length=n) :
    (SetMask.read n xs).card=xs.count true := by
  have fromBits : (List.range n).map (atBit xs)=xs := by
    apply List.ext_getElem
    · simp [len]
    · intro i _ hi; simp only [List.getElem_map,List.getElem_range]; exact atList xs i hi
  rw [←fromBits,List.count_eq_length_filter,List.filter_map,List.length_map]
  change (WordSelection.members n (atBit ((List.range n).map (atBit xs)))).card=_
  rw [fromBits,←WordSelection.cardinal]
  unfold WordSelection.indices
  congr 2
  funext i
  change atBit xs i=(atBit xs i == true)
  cases atBit xs i <;> rfl

theorem cardinality (alu : BinaryMagnitude.Sound) {n k : ℕ} (hk : k≤n) (x : List Bool)
    (size : x.length=BlockDigits.width n k) : (take n k x).card=k := by
  let a : Acc := ⟨k,bitsValue x,[]⟩
  have cost := WordCounter.below x
  rw [size] at cost
  have fits : bitsValue x<2^(n+1) := cost.trans_le (Nat.pow_le_pow_right (by decide) ((BlockDigits.widthLe n k).trans (Nat.le_succ _)))
  have l := (bounded n a n).2.2
  rw [completed] at l
  change (finish n a).suffix.length=0+n at l
  have completed := exhausted n a hk
  have total := spent n a
  change (finish n a).quota+(finish n a).suffix.count true=k+0 at total
  unfold take
  rw [UnrankWord.decode alu n k x fits]
  change (SetMask.read n (finish n a).suffix).card=k
  rw [cardRead n _ (by omega)]
  omega

theorem piece (p : CoverPiece.Piece) (x : List Bool) :
    CoverPiece.chosen p x=take p.n p.quota (BlockDigits.slice x p.offset p.width) := by
  rw [CoverPiece.chosen,CoverPiece.takes]; rfl

end Ssc.BlockChoice


