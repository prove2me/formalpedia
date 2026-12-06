-- Prove2me | Definitions.hex_27.hex_b3.Def_SscOrderMachine
-- name    : SscOrderMachine
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:09:44.00843+00:00
-- url     : https://prove2.me/theorems/27b3c0d3-c767-5014-9015-68d07d8c19e6
-- title:
--   Signed crossing offsets
-- statement:
--   Find the binary valuation of a signed row offset at a grouping phase and compute its exact odd quotient.

import Definitions.hex_6b.hex_e1.Def_SscBinaryRat
import Definitions.hex_08.hex_f2.Def_SscExplicitRows

namespace Ssc.D1.OrderMachine

open WordCode WordCode.WordFunction WordCode.WordRecords BinaryMagnitude

def test (v : ℕ) (h : ℤ) :=
  let k := 2^v
  decide (h.natAbs%k=0 ∧ (h.natAbs/k)%2=1)

theorem parity (z : ℤ) : z.natAbs%2=1 ↔ z%2=1 := by
  cases z with
  | ofNat k => change k%2=1 ↔ (k:ℤ)%2=1; omega
  | negSucc k => rw [Int.natAbs_negSucc,Int.negSucc_eq]; omega

theorem criterion (v : ℕ) (h : ℤ) : test v h=decide (h=(2:ℤ)^v*(h/2^v) ∧ (h/2^v)%2=1) := by
  let d := 2^v
  have cast : (2:ℤ)^v=(d:ℤ) := (Nat.cast_pow 2 v).symm
  change decide (h.natAbs%d=0 ∧ (h.natAbs/d)%2=1)=_
  rw [cast]; apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]
  by_cases hd : d∣h.natAbs
  · have ih := Int.ofNat_dvd_left.mpr hd
    have ab : (h/(d:ℤ)).natAbs=h.natAbs/d := by simpa using Int.natAbs_ediv_of_dvd ih
    constructor
    · rintro ⟨_,q⟩; exact ⟨(Int.mul_ediv_cancel' ih).symm,(parity _).mp (ab ▸ q)⟩
    · rintro ⟨_,q⟩; exact ⟨Nat.mod_eq_zero_of_dvd hd,ab ▸ (parity _).mpr q⟩
  · have non : ¬h=(d:ℤ)*(h/(d:ℤ)) := fun eq=>hd (Int.ofNat_dvd_left.mp ⟨_,eq⟩)
    have modNe : h.natAbs%d≠0 := fun eq=>hd (Nat.dvd_of_mod_eq_zero eq)
    simp [non,modNe]

variable {n : ℕ} {v i : Store n→ℕ} {h : Store n→ℤ}

noncomputable def power (sound : Sound) (V : Number v) : BinaryNat.Realizes (fun s=>2^v s) :=
  (BinaryNat.normalize sound (join (pad (literal []) V) (literal [true]))).convert (fun s=>by
    apply congrArg BinaryNat.write
    dsimp only
    rw [appendOne,WordChunk.length,padValue _ [] (by change 0<2^_; positivity),show bitsValue []=0 from rfl,Nat.zero_add])

noncomputable def pass (sound : Sound) (V : Number v) (H : BinaryInt.Parts h) : Truth (fun s=>test (v s) (h s)) := by
  let d := power sound V
  let x := BinaryInt.absolute sound H
  let resid := BinaryNat.mod sound x d
  let q := BinaryNat.quotient sound x d
  let empty := BinaryMagnitude.atMost sound resid (literal [])
  apply (whenTrue empty (front q) (literal [false])).convert
  intro s
  simp only [BinaryNat.read,show bitsValue []=0 from rfl,Nat.le_zero_eq,decide_eq_true_eq,←first,BinaryNat.read,Nat.testBit_zero,test]
  by_cases z : (h s).natAbs%2^(v s)=0 <;> simp [z]

theorem headIndex (ls : List ℕ) : (start (stream (ls.map natWord) [])).length=ls.head?.getD 0 := by
  cases ls with
  | nil => rfl
  | cons a as => change (start (framed (natWord a) _)).length=a; rw [(split ..).1,lengthNat]

noncomputable def order (sound : Sound) (I : Number i) (H : BinaryInt.Parts h) : Number (fun s=>oddOrder (i s) (h s)) := by
  let clock := size (argument (0:Fin (n+1)))
  let h' : BinaryInt.Parts (fun s : Store (n+1)=>h (Fin.tail s)) := ⟨lift H.positive,lift H.negative⟩
  let selected := WordSelection.collect (pass sound clock h') (plus I (constant 1))
  apply (size (firstWord selected)).convert
  intro s; apply congrArg natWord
  simp only [Fin.cons_zero,lengthNat,Fin.tail_cons,WordSelection.table,headIndex,WordSelection.indices,List.head?_filter,criterion,oddOrder]

theorem divisor (i : ℕ) (h : ℤ) : (2:ℤ)^(oddOrder i h)∣h := by
  let test' := fun v : ℕ=>decide (h=(2:ℤ)^v*(h/2^v) ∧ (h/2^v)%2=1)
  change (2:ℤ)^(((List.range (i+1)).find? test').getD 0)∣h
  cases found : (List.range (i+1)).find? test' with
  | none => simp
  | some v =>
    have both := of_decide_eq_true (show test' v=true from List.find?_some found)
    exact ⟨_,both.1⟩

noncomputable def oddPart (sound : Sound) (I : Number i) (H : BinaryInt.Parts h) :
    BinaryInt.Parts (fun s=>(h s)/(2:ℤ)^(oddOrder (i s) (h s))) := by
  let d := power sound (order sound I H)
  have dvd (s : Store n) : ((2^(oddOrder (i s) (h s)):ℕ):ℤ)∣h s := by simpa only [Nat.cast_pow,Nat.cast_ofNat] using divisor (i s) (h s)
  exact (BinaryInt.exactQuotient sound H d dvd).convert (fun s=>by simp)

end Ssc.D1.OrderMachine


