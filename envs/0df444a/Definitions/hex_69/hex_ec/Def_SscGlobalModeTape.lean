-- Prove2me | Definitions.hex_69.hex_ec.Def_SscGlobalModeTape
-- name    : SscGlobalModeTape
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:15:17.057592+00:00
-- url     : https://prove2.me/theorems/69ecb427-7a59-5ec6-974b-77d334fc8401
-- title:
--   Global order of exponent digits
-- statement:
--   Construct the ordered tier list, read weighted costs, and relate a streamed exponent word to the precise global code used by packets.

import Definitions.hex_0d.hex_9e.Def_SscModeCursorTape
import Definitions.hex_53.hex_a4.Def_SscPacketModeMachine

namespace Ssc.D1.GlobalModeTape

open WordCode WordFunction WordRecords ModeCoordinates
open ModeCursor ModeCursorTape

def tiers (v p : ℕ) := (List.range v).map (·%p)
def startQueue (v p : ℕ) := frontier [initial (tiers v p) (p-1)]
def sumCost (xs : List Bool) (v p : ℕ) :=
  ((List.range v).map (fun j=>(j%p+1)*(PackingPair.index j xs).length)).sum

variable {n : ℕ} {v p : Store n→ℕ} {x : Store n→List Bool}

noncomputable def queueWord (V : Number v) (P : Number p) : Routine (fun s=>startQueue (v s) (p s)) := by
  let js := writeArray (remainder (size (argument (0:Fin (n+1)))) (lift P)) V
  let entry := framedWord js (framedWord (ChildMembership.minus P (constant 1)) (literal []))
  apply (framedWord entry (literal [])).convert
  intro s
  change framed (framed (arrayWords _ _) (framed _ [])) []=framed (framed (nums (tiers _ _)) (framed _ [])) []
  simp only [Fin.cons_zero,Fin.tail_cons,lengthNat,tiers,nums,arrayWords,DirectoryOrder.framedMap,List.map_map]
  rfl

noncomputable def weight (X : Routine x) (V : Number v) (P : Number p) : Number (fun s=>sumCost (x s) (v s) (p s)) := by
  let j := size (argument (0:Fin (n+1)))
  let a := plus (remainder j (lift P)) (constant 1)
  let term := times a (size (selectWord (lift X) j))
  apply (size (tabulate term V)).convert
  intro s; apply congrArg natWord
  simp only [Fin.tail_cons,Fin.cons_zero,lengthNat,List.length_flatMap,Function.comp_def,sumCost,PackingPair.index]

variable {n' a H p'} (L : TileLayout (Fin H×Labels a 64) n' a 64)
abbrev labels := all H a L.coord.val p'
abbrev Ar := L.Addresses×Fin p'
noncomputable def order := (labels (p':=p') L).decode.trans (modeAddress (L.modeEnds p')).symm

theorem tiersCorrect :
    tiers (labels (p':=p') L).size p'=List.ofFn (fun i : Fin (labels (p':=p') L).size=>
      L.tier ((order L i).1) ((order L i).2.1) ((order L i).2.2)) := by
  rw [List.ofFn_eq_map]
  change (List.range _).map _=_
  rw [show List.range (labels (p':=p') L).size=(List.finRange (labels (p':=p') L).size).map Fin.val by simp,List.map_map]
  apply List.map_congr_left; intro i _
  change i.val%p'=(modeAddress (L.modeEnds p') ((order L) i)).2.val
  rw [show modeAddress (L.modeEnds p') (order L i)=(labels L).decode i from (modeAddress (L.modeEnds p')).apply_symm_apply _]
  rfl

def digits (xs : List ℕ) (x : Ar (p':=p') L) := Fin.ofNat (p'+1) (xs[((labels L).decode.symm x).val]?.getD 0)

theorem modeWord (xs : List ℕ) : readModeWord p' (order L) xs=code L (digits L xs) := by
  funext g q; rfl

theorem packedDigits (xs : List ℕ) (len : xs.length=(labels (p':=p') L).size) (small : ∀v∈xs,v<p'+1) :
    nums xs=packed (fun j=>natWord ((digits (p':=p') L xs) ((labels (p':=p') L).decode j)).val) := by
  change WordRecords.stream (xs.map natWord) []=WordRecords.stream (List.ofFn _) []
  apply congrArg (fun arr=>WordRecords.stream arr [])
  apply List.ext_getElem
  · simp [len]
  · intro j hj ht
    have h : j<xs.length := by simpa using hj
    have hl : j<(labels (p':=p') L).size := len ▸ h
    simp [digits,List.getElem?_eq_getElem h,Nat.mod_eq_of_lt (small _ (List.getElem_mem h)),hl]

theorem costs (v p : ℕ) (xs : List ℕ) (len : xs.length=v) :
    sumCost (nums xs) v p=exponentCost (tiers v p) xs := by
  unfold sumCost exponentCost tiers
  apply congrArg List.sum
  apply List.ext_getElem
  · simp [len]
  · intro j h _
    have bound : j<xs.length := by simpa [len] using h
    have get : PackingPair.index j (nums xs)=natWord (xs[j]'bound) := by
      rw [nums,CoefficientList.indexStream,List.getElem?_eq_getElem bound]; rfl
    simp [List.getElem_zipWith,get,lengthNat]

end Ssc.D1.GlobalModeTape


