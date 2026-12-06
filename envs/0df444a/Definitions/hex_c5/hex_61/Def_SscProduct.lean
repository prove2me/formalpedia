-- Prove2me | Definitions.hex_c5.hex_61.Def_SscProduct
-- name    : SscProduct
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:55:28.895403+00:00
-- url     : https://prove2.me/theorems/c5614b1d-7614-50ef-b561-240922ad4d00
-- title:
--   Binary multiplication on a single tape
-- statement:
--   A shift-and-add machine stores the multiplier, multiplicand and accumulator in three interleaved little-endian lanes. Its forward and reverse passes form a finite-control loop.

import Definitions.hex_48.hex_69.Def_SscArithmetic
import Definitions.hex_6c.hex_ff.Def_SscRepeat
import Mathlib.Logic.Equiv.Fin.Basic

namespace Ssc

/-- One record holds a multiplier bit, a multiplicand bit and an accumulator bit. -/
abbrev ProductRow := Bool × Bool × Bool

def productBytes (r : ProductRow) : List Symbol := [bit r.1,bit r.2.1,bit r.2.2]
def productWord (rows : List ProductRow) := rows.flatMap productBytes

def productY (rows : List ProductRow) := bitsValue (rows.map Prod.fst)
def productX (rows : List ProductRow) := bitsValue (rows.map (fun r => r.2.1))
def productA (rows : List ProductRow) := bitsValue (rows.map (fun r => r.2.2))

abbrev ProductControl := Fin 11 × (Bool × Bool × Bool)

def productLabels : ProductControl ≃ Fin 88 :=
  ((Equiv.refl _).prodCongr
    ((finTwoEquiv.symm.prodCongr ((finTwoEquiv.symm.prodCongr finTwoEquiv.symm).trans finProdFinEquiv)).trans finProdFinEquiv)).trans finProdFinEquiv

def productLabel (phase : Fin 11) (a b c : Bool) := productLabels (phase,a,b,c)

def productAction (s : ProductControl) (sym : Symbol) : Option (ProductControl × Turing.TM0.Stmt Symbol) :=
  let (phase,a,b,c) := s
  let read := decide (sym=Symbol.one)
  match phase.val with
  | 0 => some ((1,false,false,false),.move .right)
  | 1 => some ((2,read,false,false),.write sym)
  | 2 => if sym=.sep then some ((7,false,false,false),.move .left) else some ((3,a,b,c),.move .right)
  | 3 => some ((4,a,read,c),.write (bit b))
  | 4 => some ((5,a,b,c),.move .right)
  | 5 => some ((6,a,b,bitCarry (a && b) read c),.write (bit (bitSum (a && b) read c)))
  | 6 => some ((2,a,b,c),.move .right)
  | 7 => if sym=.sep then none else some ((8,a,b,false),.move .left)
  | 8 => some ((9,a,b,false),.move .left)
  | 9 => some ((10,read,b || a,false),.write (bit a))
  | _ => some ((7,a,b,false),.move .left)

/-- A forward pass shifts the multiplicand and adds it when the current low multiplier bit
is one. The return pass shifts the multiplier and records whether more rounds are needed. -/
def productRoundMachine : Machine 87 := fun s sym =>
  (productAction (productLabels.symm s) sym).map (fun v => (productLabels v.1,v.2))

def productAgain (s : Fin 88) : Bool := let x := productLabels.symm s
  decide (x.1.val=7) && x.2.2.1

def multiplyMachine : Machine 87 := repeatTM productRoundMachine productAgain

def productCfg (stage : Fin 11) (a b c : Bool) (L R : List Symbol) (p : ℤ) : Cfg 87 × ℤ :=
  (⟨productLabel stage a b c,Turing.Tape.mk₂ L R⟩,p)

def forwardRows : List ProductRow → Bool → Bool → Bool → List ProductRow × (Bool × Bool)
  | [], _, prev, carry => ([],prev,carry)
  | (y,x,a)::rest, on, prev, carry =>
    let next := forwardRows rest on x (bitCarry (on && x) a carry)
    ((y,prev,bitSum (on && x) a carry)::next.1,next.2)

/-- This pass starts at the most significant record. Its result is also in reverse order. -/
def backwardRows : List ProductRow → Bool → Bool → List ProductRow × (Bool × Bool)
  | [], next, any => ([],next,any)
  | (y,x,a)::rest, next, any =>
    let tail := backwardRows rest y (any || next)
    ((next,x,a)::tail.1,tail.2)

def productPass (rows : List ProductRow) : List ProductRow × (Bool × Bool) :=
  let on := (rows.head?.map Prod.fst).getD false
  let first := (forwardRows rows on false false).1
  let last := backwardRows first.reverse false false
  (last.1.reverse,last.2)

end Ssc


