-- Prove2me | Definitions.hex_f0.hex_89.Def_SscPlacementArithmetic
-- name    : SscPlacementArithmetic
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:06:33.026546+00:00
-- url     : https://prove2.me/theorems/f0890274-afb6-55de-b000-8b3d3f0fbbfb
-- title:
--   Arithmetic for individual placement coordinates
-- statement:
--   Computes base digits, the class wraparound and oriented key and slot digits without storing large uncapped powers.

import Definitions.hex_18.hex_3a.Def_SscWordNumbers
import Definitions.hex_82.hex_3d.Def_SscPlacementDigits

namespace Ssc.D1.PlacementArithmetic

open WordCode WordCode.WordFunction WordCode.WordProcedure

variable {n : ℕ} {x y b i a h : Store n→ℕ}

def predWord (X : Number x) : Number (fun s=>x s-1) :=
  (two (checked (binary BinaryWord.drop)) X (constant 1)).convert (fun s=>by
    change (List.replicate (x s) true).drop (natWord 1).length=_
    simp [natWord])

def ltTest (X : Number x) (Y : Number y) : Truth (fun s=>decide (x s<y s)) :=
  (leTest (plus X (constant 1)) Y).convert (fun s=>by simp [Nat.succ_le_iff])

private theorem divLimit (x m : ℕ) : x/min (x+1) m=x/m := by
  by_cases h : m≤x+1
  · rw [min_eq_right h]
  · rw [min_eq_left (by omega),Nat.div_eq_of_lt (by omega),Nat.div_eq_of_lt (by omega)]

private theorem modLimit (x m : ℕ) : x%min (x+1) m=x%m := by
  by_cases h : m≤x+1
  · rw [min_eq_right h]
  · rw [min_eq_left (by omega),Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]

theorem clampProduct (h x y : ℕ) : min h (x*min h y)=min h (x*y) := by
  by_cases ok : y≤h
  · rw [min_eq_right ok]
  · have small : h≤y := by omega
    rw [min_eq_left small]
    cases x with
    | zero => simp
    | succ x =>
      have big : h≤(x+1)*h := by rw [Nat.succ_mul]; omega
      rw [min_eq_left big,min_eq_left (big.trans (Nat.mul_le_mul_left _ small))]

def divPow (X : Number x) (B : Number b) (I : Number i) : Number (fun s=>x s/b s^i s) :=
  (quotient X (cappedPower B I (plus X (constant 1)))).convert (fun s=>congrArg natWord (divLimit ..))

def modPow (X : Number x) (B : Number b) (I : Number i) : Number (fun s=>x s%b s^i s) :=
  (remainder X (cappedPower B I (plus X (constant 1)))).convert (fun s=>congrArg natWord (modLimit ..))

def wrap (X : Number x) (H : Number h) (A : Number a) : Number (fun s=>x s%(h s*2^a s)) :=
  let cap := plus X (constant 1)
  (remainder X (smaller cap (times H (cappedPower (constant 2) A cap)))).convert (fun s=>by
    change natWord (x s%min (x s+1) (h s*min (x s+1) (2^a s)))=_
    rw [clampProduct,modLimit])

def digits (B : Number b) (X : Number x) (I : Number i) : Number (fun s=>PlacementDigits.digit (b s) (x s) (i s)) :=
  remainder (divPow X B I) B

def bit (X : Number x) (I : Number i) : Truth (fun s=>PlacementDigits.flag (x s) (i s)) :=
  eqTest (digits (constant 2) X I) (constant 1)

variable {z : Store n→ℕ}

def first (X : Number x) (Y : Number y) (Z : Number z) (I : Number i) :
    Number (fun s=>(PlacementDigits.coordinate (x s) (y s) (z s) (i s)).1.1) :=
  let L := digits (constant 64) X I
  let R := digits (constant 64) Y I
  (whenTrue (bit Z I) (larger L R) (smaller L R)).convert (fun s=>by
    cases e : PlacementDigits.flag (z s) (i s) <;> simp [PlacementDigits.coordinate,e])

def second (X : Number x) (Y : Number y) (Z : Number z) (I : Number i) :
    Number (fun s=>(PlacementDigits.coordinate (x s) (y s) (z s) (i s)).1.2) :=
  let L := digits (constant 64) X I
  let R := digits (constant 64) Y I
  (whenTrue (bit Z I) (smaller L R) (larger L R)).convert (fun s=>by
    cases e : PlacementDigits.flag (z s) (i s) <;> simp [PlacementDigits.coordinate,e])

def keyDigit (X : Number x) (Y : Number y) (Z : Number z) (I : Number i) :
    Number (fun s=>PlacementDigits.keyDigit (x s) (y s) (z s) (i s)) :=
  plus (second X Y Z I) (times (constant 64) (first X Y Z I))

def bitDigit (X : Number x) (Y : Number y) (Z : Number z) (I : Number i) :
    Number (fun s=>PlacementDigits.outBit (x s) (y s) (z s) (i s)) :=
  let L := digits (constant 64) X I
  let R := digits (constant 64) Y I
  let p := (whenTrue (eqTest L R) (bit Z I) (ltTest R L)).convert
    (fun s=>show _=[(PlacementDigits.coordinate (x s) (y s) (z s) (i s)).2] from by
      by_cases eq : PlacementDigits.digit 64 (x s) (i s)=PlacementDigits.digit 64 (y s) (i s) <;>
        simp [PlacementDigits.coordinate,eq])
  (whenTrue p (constant 1) (constant 0)).convert (fun s=>by
    cases eq : (PlacementDigits.coordinate (x s) (y s) (z s) (i s)).2 <;> simp [PlacementDigits.outBit,eq])

end Ssc.D1.PlacementArithmetic


