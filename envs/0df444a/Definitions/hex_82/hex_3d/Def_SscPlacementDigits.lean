-- Prove2me | Definitions.hex_82.hex_3d.Def_SscPlacementDigits
-- name    : SscPlacementDigits
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:59:11.248362+00:00
-- url     : https://prove2.me/theorems/823d0f54-70b6-5632-aa2d-56f7d6a2fc63
-- title:
--   Numerical formulas for the oriented packet address
-- statement:
--   Identifies the digits of the mathematical placement with the oriented packet key and binary slot in the fixed tape numbering.

import Definitions.hex_ed.hex_95.Def_SscGreedySchedule
import Definitions.hex_60.hex_32.Def_SscNetworkOrder

namespace Ssc.D1.PlacementDigits

def digit (base x i : ℕ) := x/base^i%base

def flag (raw i : ℕ) := decide (digit 2 raw i=1)

def coordinate (x y raw i : ℕ) : (ℕ×ℕ)×Bool :=
  let l := digit 64 x i
  let r := digit 64 y i
  let bit := flag raw i
  ((if bit then max l r else min l r,if bit then min l r else max l r),
    if l=r then bit else decide (r<l))

def keyNumber {H a : ℕ} (key : Fin H×Labels a 64) := ((NetworkOrder.keys H a 64).decode.symm key).val

theorem numberKey {H a : ℕ} (p : Fin H×Labels a 64) :
    keyNumber p=(∑ j : Fin a,((p.2 j).2.val+64*(p.2 j).1.val)*4096^j.val)+4096^a*p.1.val := by
  rfl

theorem numberBits {a : ℕ} (bits : SlotBits a) :
    (slotDigits.symm bits).val=∑ j : Fin a,(if bits j then 1 else 0)*2^j.val := by
  change (∑ j : Fin a,(finTwoEquiv.symm (bits j)).val*2^j.val)=_
  apply Finset.sum_congr rfl
  intro j _
  cases h : bits j <;> rfl

theorem rawBit {a : ℕ} (z : Fin (2^a)) (i : Fin a) : slotDigits z i=flag z.val i.val := by
  let d := digit 2 z.val i.val
  have hd : d<2 := Nat.mod_lt _ (by decide)
  change ((⟨d,hd⟩ : Fin 2)==1)=decide (d=1)
  by_cases ok : d=1
  · simp [ok]
  · have ne : (⟨d,hd⟩ : Fin 2)≠1 := fun eq=>ok (congrArg Fin.val eq)
    simp [ne,ok]

theorem oneCoordinate {a : ℕ} (c : Fin (64^a)×Fin (64^a)) (z : Fin (2^a)) (i : Fin a) :
    let h := slotCoordinate (labelDigits c i,slotDigits z i)
    ((h.1.1.val,h.1.2.val),h.2)=coordinate c.1.val c.2.val z.val i.val := by
  rw [rawBit]
  let l := (labelDigits c i).1
  let r := (labelDigits c i).2
  have left : l.val=digit 64 c.1.val i.val := rfl
  have right : r.val=digit 64 c.2.val i.val := rfl
  change (((if flag z.val i.val then max l r else min l r).val,
    (if flag z.val i.val then min l r else max l r).val),
    (if l=r then flag z.val i.val else decide (r<l)))=_
  unfold coordinate
  rw [←left,←right]
  cases h : flag z.val i.val <;> simp [Fin.ext_iff,Fin.lt_def,-Fin.val_fin_lt,-Fin.val_inj]

def keyDigit (x y raw i : ℕ) := let coord := coordinate x y raw i; coord.1.2+64*coord.1.1
def outBit (x y raw i : ℕ) : ℕ := if (coordinate x y raw i).2 then 1 else 0

theorem placement {n a H : ℕ} (hp : 0<H) (colors : Fin n→Fin (64^a)×Fin (64^a)) (e : Fin n) :
    let labels := fun j=>labelDigits (colors j)
    let v := (indexInClass labels e).val%(H*2^a)
    let raw := v%2^a
    let x := (colors e).1.val
    let y := (colors e).2.val
    let loc := assignedSlot hp labels e
    keyNumber loc.1=(∑ j : Fin a,keyDigit x y raw j.val*4096^j.val)+4096^a*(v/2^a) ∧
      loc.2.val=∑ j : Fin a,outBit x y raw j.val*2^j.val := by
  let labels := fun j=>labelDigits (colors j)
  let v := (indexInClass labels e).val%(H*2^a)
  let raw : Fin (2^a) := ⟨v%2^a,Nat.mod_lt _ (Nat.two_pow_pos _)⟩
  let loc := assignedSlot hp labels e
  have coords := oneCoordinate (colors e) raw
  have cp : loc.1.1.val=v/2^a := rfl
  have field (i : Fin a) : ((loc.1.2 i).1.val,(loc.1.2 i).2.val)=(coordinate (colors e).1.val (colors e).2.val raw.val i.val).1 :=
    congrArg Prod.fst (coords i)
  let bits : SlotBits a := fun i=>(slotCoordinate (labels e i,slotDigits raw i)).2
  have bitsEq : loc.2=slotDigits.symm bits := rfl
  change keyNumber loc.1=_ ∧ loc.2.val=_
  constructor
  · rw [numberKey,cp]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [←show (coordinate (colors e).1.val (colors e).2.val raw.val i.val).1.1=(loc.1.2 i).1.val from (congrArg Prod.fst (field i)).symm,
      ←show (coordinate (colors e).1.val (colors e).2.val raw.val i.val).1.2=(loc.1.2 i).2.val from (congrArg Prod.snd (field i)).symm]
    rfl
  · rw [bitsEq,numberBits]
    apply Finset.sum_congr rfl
    intro i _
    have h : bits i=(coordinate (colors e).1.val (colors e).2.val raw.val i.val).2 := congrArg Prod.snd (coords i)
    rw [h]
    rfl

end Ssc.D1.PlacementDigits


