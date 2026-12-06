-- Prove2me | Definitions.hex_97.hex_35.Def_SscPlacementNumber
-- name    : SscPlacementNumber
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:06:51.820789+00:00
-- url     : https://prove2.me/theorems/973512a4-f108-59fe-9181-5c991f0ce008
-- title:
--   Complete packet key and slot in unary
-- statement:
--   Sums the weighted coordinates and adds the copy index, preserving every output within the available size bound.

import Definitions.hex_f0.hex_89.Def_SscPlacementArithmetic
import Definitions.hex_26.hex_2a.Def_SscWordBounded

namespace Ssc.D1.PlacementNumber

open WordCode WordCode.WordFunction PlacementArithmetic PlacementDigits

theorem capAdd (b x y : ℕ) : min b (min b x+min b y)=min b (x+y) := by omega

theorem capSum (b : ℕ) (f : ℕ→ℕ) (n : ℕ) :
    min b ((Finset.range n).sum (fun i=>min b (f i)))=min b ((Finset.range n).sum f) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have absorb (v : ℕ) : min b (min b v)=min b v := by omega
    rw [Finset.sum_range_succ,Finset.sum_range_succ,←capAdd b ((Finset.range n).sum (fun i=>min b (f i))),
      absorb,ih,capAdd]

def radix {n} {f : Store (n+1)→ℕ} {cap count : Store n→ℕ} (base : ℕ) (F : Number f) (C : Number cap) (D : Number count) :
    Number (fun s=>min (cap s) ((Finset.range (count s)).sum (fun i=>f (Fin.cons (natWord i) s)*base^i))) := by
  let clock : Number (fun s : Store (n+1)=>(s 0).length) := size (argument 0)
  let parts := times F (cappedPower (constant base) clock (lift C))
  apply (smaller C (sumWithin parts C D)).convert
  intro s
  apply congrArg natWord
  dsimp only
  simp only [Fin.tail_cons,Fin.cons_zero,lengthNat,clampProduct]
  apply capSum

def keyValue (x y rank H a : ℕ) :=
  let v := rank%(H*2^a)
  let raw := v%2^a
  (Finset.range a).sum (fun i=>PlacementDigits.keyDigit x y raw i*4096^i)+4096^a*(v/2^a)

def slotValue (x y rank H a : ℕ) :=
  let raw := rank%(H*2^a)%2^a
  (Finset.range a).sum (fun i=>outBit x y raw i*2^i)

variable {n : ℕ} {x y v h a c e : Store n→ℕ}

def copies (E : Number e) (A : Number a) : Number (fun s=>packetCopies (e s) (a s)) :=
  (plus (divPow (times (constant 2) E) (constant 8192) A) (constant 1)).convert (fun s=>by
    change natWord (2*e s / 8192^a s+1)=natWord (packetCopies (e s) (a s))
    unfold packetCopies; rw [←Nat.mul_pow,←Nat.mul_pow])

def key (X : Number x) (Y : Number y) (V : Number v) (H : Number h) (A : Number a) (C : Number c) :
    Number (fun s=>min (c s) (keyValue (x s) (y s) (v s) (h s) (a s))) := by
  let wrapped := wrap V H A
  let raw := modPow wrapped (constant 2) A
  let carry := divPow wrapped (constant 2) A
  let digit := PlacementArithmetic.keyDigit (lift X) (lift Y) (lift raw) (size (argument 0))
  let low := radix 4096 digit C A
  let high := smaller C (times carry (cappedPower (constant 4096) A C))
  apply (smaller C (plus low high)).convert
  intro s
  apply congrArg natWord
  dsimp only
  simp only [Fin.tail_cons,Fin.cons_zero,lengthNat,clampProduct,capAdd]
  dsimp only [keyValue]
  rw [Nat.mul_comm (4096^(a s))]

def slot (X : Number x) (Y : Number y) (V : Number v) (H : Number h) (A : Number a) (C : Number c) :
    Number (fun s=>min (c s) (slotValue (x s) (y s) (v s) (h s) (a s))) := by
  let raw := modPow (wrap V H A) (constant 2) A
  let digit := bitDigit (lift X) (lift Y) (lift raw) (size (argument 0))
  apply (radix 2 digit C A).convert
  intro s
  apply congrArg natWord
  dsimp only
  simp only [Fin.tail_cons,Fin.cons_zero,lengthNat,slotValue]

theorem numbered {n a H} (hp : 0<H) (colors : Fin n→Fin (64^a)×Fin (64^a)) (e : Fin n) :
    let labels := fun j=>labelDigits (colors j)
    let rank := (indexInClass labels e).val
    let loc := assignedSlot hp labels e
    keyValue (colors e).1.val (colors e).2.val rank H a=keyNumber loc.1 ∧
      slotValue (colors e).1.val (colors e).2.val rank H a=loc.2.val := by
  have h := PlacementDigits.placement hp colors e
  dsimp only at h ⊢
  let raw := (indexInClass (fun j=>labelDigits (colors j)) e).val%(H*2^a)%2^a
  let F (i : ℕ) := PlacementDigits.keyDigit (colors e).1.val (colors e).2.val raw i*4096^i
  let G (i : ℕ) := outBit (colors e).1.val (colors e).2.val raw i*2^i
  constructor
  · rw [h.1]
    exact congrArg (·+_) (Fin.sum_univ_eq_sum_range F a).symm
  · rw [h.2]
    exact (Fin.sum_univ_eq_sum_range G a).symm

end Ssc.D1.PlacementNumber


