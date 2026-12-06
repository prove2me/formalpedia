-- Prove2me | Definitions.hex_3e.hex_7f.Def_SscHermiteIndices
-- name    : SscHermiteIndices
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:14:06.743733+00:00
-- url     : https://prove2.me/theorems/3e7f77c1-6d0c-555d-bf62-c05750ec7e29
-- title:
--   Coordinates and multiplicities of the binary grid
-- statement:
--   Compute a grid index's valuation, local Hermite order and centered rational slope.

import Definitions.hex_18.hex_b5.Def_SscPacketSource
import Definitions.hex_8b.hex_82.Def_SscGridKernel

namespace Ssc.D1.HermiteIndices

open WordCode WordFunction

theorem lessCount (n k : ℕ) :
    (WordSelection.indices n (fun j=>decide (j<k))).length=min n k := by
  induction n with
  | zero => simp [WordSelection.indices]
  | succ n ih =>
    unfold WordSelection.indices at ih ⊢
    rw [List.range_succ,List.filter_append,List.length_append,ih]
    by_cases h : n<k <;> simp [h] <;> omega

theorem levelBound (v : ℕ) : padicValNat 2 v≤v := by
  by_cases zero : v=0
  · simp [zero]
  · have dvd : 2^(padicValNat 2 v)∣v := (padicValNat_dvd_iff_le (p:=2) zero).mpr le_rfl
    exact (Nat.lt_two_pow_self (n:=padicValNat 2 v)).le.trans (Nat.le_of_dvd (Nat.pos_of_ne_zero zero) dvd)

theorem countLevel (v : ℕ) :
    (WordSelection.indices v (fun j=>decide (v%2^(j+1)=0))).length=padicValNat 2 v := by
  by_cases zero : v=0
  · simp [zero,WordSelection.indices]
  · have eq (j : ℕ) : decide (v%2^(j+1)=0)=decide (j<padicValNat 2 v) := by
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq,←Nat.dvd_iff_mod_eq_zero,padicValNat_dvd_iff_le zero]; rfl
    simp only [eq,lessCount,min_eq_right (levelBound v)]

variable {n : ℕ} {i t u h c N : Store n→ℕ}

noncomputable def level (V : Number i) : Number (fun s=>padicValNat 2 (i s)) := by
  let j := plus (size (argument (0:Fin (n+1)))) (constant 1)
  let pred := eqTest (PlacementArithmetic.modPow (lift V) (constant 2) j) (constant 0)
  apply (WordSelection.count pred V).convert
  intro s; apply congrArg natWord; simp only [Fin.tail_cons,Fin.cons_zero,lengthNat,countLevel]

def degree (u h t : ℕ) := h*(u-padicValNat 2 t)
noncomputable def degreeWord (U : Number u) (H : Number h) (V : Number i) :
    Number (fun s=>degree (u s) (h s) (i s)) := times H (GridConstruction.difference U (level V))

def slot (N c i : ℕ) := (c+i)%N
def difference (N c i j : ℕ) : ℤ := (slot N c i:ℤ)-(slot N c j:ℤ)
def slope (N c i j : ℕ) : ℚ := (N:ℚ)/(difference N c i j:ℚ)

noncomputable def diffWord (alu : BinaryMagnitude.Sound) (D : Number N) (C : Number c) (T : Number t) (J : Number i) :
    BinaryInt.Parts (fun s=>difference (N s) (c s) (t s) (i s)) :=
  BinaryInt.balance alu (BinaryNat.fromNumber alu (remainder (plus C T) D)) (BinaryNat.fromNumber alu (remainder (plus C J) D))

noncomputable def slopeWord (alu : BinaryMagnitude.Sound) (D : Number N) (C : Number c) (T : Number t) (J : Number i) :
    BinaryRat.Parts (fun s=>slope (N s) (c s) (t s) (i s)) :=
  (BinaryRat.divInt alu (BinaryInt.ofNat (BinaryNat.fromNumber alu D))
    (diffWord alu D C T J)).convert (fun s=>by simp [slope,Rat.divInt_eq_div])

theorem realSlope {a : ℕ} (c t j : Grid a) :
    slope (2^(a+1)) c.val t.val j.val=(2:ℚ)^(a+1)/((centeredGridRep c t:ℚ)-centeredGridRep c j) := by
  simp only [slope,difference,slot,centeredGridRep,ZMod.val_add,Nat.cast_pow,Nat.cast_ofNat,Int.cast_sub,Int.cast_natCast]
  congr 1; ring

end Ssc.D1.HermiteIndices


