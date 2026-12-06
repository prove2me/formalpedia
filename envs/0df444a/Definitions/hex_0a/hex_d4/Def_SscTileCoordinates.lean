-- Prove2me | Definitions.hex_0a.hex_d4.Def_SscTileCoordinates
-- name    : SscTileCoordinates
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:11:04.830099+00:00
-- url     : https://prove2.me/theorems/0ad4004e-b45f-5fa5-9624-5dde70000362
-- title:
--   Recovering group coordinates from physical packet numbers
-- statement:
--   Decodes a numerical packet key and slot into its row and column group labels at any coordinate.

import Definitions.hex_0f.hex_13.Def_SscPackingPlanMachine
import Definitions.hex_a2.hex_16.Def_SscWordSelection

namespace Ssc.D1.TileCoordinates

open WordCode WordCode.WordFunction WordCode.WordRecords PlacementDigits PlacementArithmetic

/-- Decode the ordered pair attached to one digit of a numerically indexed packet key. -/
def symbols (key a i : ℕ) :=
  let pair := digit 4096 (key%4096^a) i
  (pair/64,pair%64)

def sides (key slot a i : ℕ) :=
  let v := symbols key a i
  if flag slot i then (max v.1 v.2,min v.1 v.2) else (min v.1 v.2,max v.1 v.2)

theorem keySymbols {H a} (p : Fin H×Labels a 64) (i : Fin a) :
    symbols (keyNumber p) a i.val=((p.2 i).1.val,(p.2 i).2.val) := by
  let order := (NetworkOrder.keys H a 64).decode
  have h := congrArg (fun k : Fin H×Labels a 64=>((k.2 i).1.val,(k.2 i).2.val)) (order.apply_symm_apply p)
  exact h

theorem realSides {H n a} (place : Fin n→(Fin H×Labels a 64)×Fin (2^a)) (i : Fin a) (j : Fin n) :
    let L : TileLayout (Fin H×Labels a 64) n a 64 := ⟨place,fun k=>k.2 i,i⟩
    sides (keyNumber (place j).1) (place j).2.val a i.val=((L.rowSide j).val,(L.colSide j).val) := by
  have source := keySymbols (place j).1 i
  have bit : flag (place j).2.val i.val=(place j).2.val.testBit i.val := by rw [Nat.testBit_eq_decide_div_mod_eq]; rfl
  dsimp only [TileLayout.rowSide,TileLayout.colSide,TileLayout.endpoints,tileGroups,tileAt,sides]
  rw [source,bit,Nat.testBit_mod_two_pow]
  cases h : (place j).2.val.testBit i.val <;> simp [h]

variable {n : ℕ} {k z a i : Store n→ℕ}

def pairWord (K : Number k) (A : Number a) (I : Number i) :
    Number (fun s=>digit 4096 (k s%4096^a s) (i s)) :=
  digits (constant 4096) (modPow K (constant 4096) A) I

def rowWord (K : Number k) (Z : Number z) (A : Number a) (I : Number i) :
    Number (fun s=>(sides (k s) (z s) (a s) (i s)).1) :=
  let p := pairWord K A I
  let l := quotient p (constant 64)
  let r := remainder p (constant 64)
  (whenTrue (PlacementArithmetic.bit Z I) (larger l r) (smaller l r)).convert (fun s=>by
    cases h : flag (z s) (i s) <;> simp [sides,symbols,h])

def colWord (K : Number k) (Z : Number z) (A : Number a) (I : Number i) :
    Number (fun s=>(sides (k s) (z s) (a s) (i s)).2) :=
  let p := pairWord K A I
  let l := quotient p (constant 64)
  let r := remainder p (constant 64)
  (whenTrue (PlacementArithmetic.bit Z I) (smaller l r) (larger l r)).convert (fun s=>by
    cases h : flag (z s) (i s) <;> simp [sides,symbols,h])

theorem colorData {v k} (f : Fin v→Fin k) : ColorSweep.words f=packed (fun j=>natWord (f j).val) := by
  have all (ls : List (Fin v)) : ls.flatMap (fun i=>GreedyWords.label (f i))=stream (ls.map (fun j=>natWord (f j).val)) [] := by
    induction ls with
    | nil => rfl
    | cons j ls ih =>
      rw [List.flatMap_cons,ih]
      change framed (natWord (f j).val) []++stream (ls.map _) []=framed (natWord (f j).val) (stream (ls.map _) [])
      simp [framed,List.append_assoc]
  simpa only [ColorSweep.words,packed,List.ofFn_eq_map] using all (List.finRange v)

theorem colorValue {v k} (f : Fin v→Fin k) (i : Fin v) :
    (PackingPair.index i.val (ColorSweep.words f)).length=(f i).val := by
  rw [colorData,show PackingPair.index i.val (packed (fun j=>natWord (f j).val))=natWord (f i).val from PackingScore.atIndex _ i,lengthNat]

end Ssc.D1.TileCoordinates


