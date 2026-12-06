-- Prove2me | Definitions.hex_ea.hex_cb.Def_SscBinaryMagnitude
-- name    : SscBinaryMagnitude
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:07:15.680521+00:00
-- url     : https://prove2.me/theorems/eacb4457-6a43-5f08-836f-0e905da9cafc
-- title:
--   Exact binary magnitude arithmetic
-- statement:
--   Runs the residue arithmetic program at the requested precision and proves exact natural-number sums, products and differences whenever their values fit.

import Definitions.hex_1d.hex_44.Def_SscWordTabulation
import Definitions.hex_34.hex_e9.Def_SscScalarMachine
import Definitions.hex_aa.hex_c9.Def_SscChunkChoice
import Definitions.hex_cb.hex_4c.Def_SscPacketCodec

namespace Ssc.D1.BinaryMagnitude

open WordCode WordCode.WordProcedure WordCode.WordFunction WordCode.Resources WordRing

def top (xs : List Bool) := xs.headD false

theorem first (xs : List Bool) : (bitsValue xs).testBit 0=top xs := by
  cases xs with
  | nil => rfl
  | cons b xs => cases b <;> simp [top,bitsValue,Nat.testBit_zero]

theorem tail (xs : List Bool) : bitsValue xs/2=bitsValue xs.tail := by
  cases xs with
  | nil => rfl
  | cons b xs => cases b <;> simp [bitsValue] <;> omega

theorem padDigits (p : ℕ) (x : List Bool) : WordChunk.padded p x=ChunkChoice.digits p (bitsValue x) := by
  induction p generalizing x with
  | zero => rfl
  | succ p ih =>
    rw [ChunkChoice.digits,List.finRange_succ,List.map_cons,List.map_map]
    change top x::WordChunk.padded p x.tail=(bitsValue x).testBit 0::(List.finRange p).map (fun j=>(bitsValue x).testBit (j.val+1))
    rw [first,ih]; simp only [ChunkChoice.digits,Nat.testBit_succ,tail]

theorem padEncoding (p : ℕ) (x : List Bool) :
    WordChunk.padded p x=(TapeCodec.residue p).write (bitsValue x : ZMod (2^p)) := by
  rw [padDigits]
  change (List.finRange p).map _=(List.finRange p).map _
  apply congrArg ((List.finRange p).map)
  funext j
  simp [ZMod.val_natCast,Nat.testBit_mod_two_pow,j.isLt]

def prepare : WordProcedure.Command 11 5 := WordProcedure.sequence [
  call (binary BinaryWord.take) 6 ![0,2],call (binary BinaryWord.take) 7 ![1,2]]

def program (op : Op) := prepare.thenDo (WordProcedure.Command.onVisible (residues.code op) (residues.time op))

def arithmetic (op : Op) := exportWord (n:=3) (t:=8) (program op) 8

def applyWord (op : Op) (p : ℕ) (x y : List Bool) := (arithmetic op).eval ![x,y,natWord p]

def calculate {n} {x y : Store n→List Bool} {p : Store n→ℕ} (op : Op) (P : Number p) (X : Routine x) (Y : Routine y) :
    Routine (fun s=>applyWord op (p s) (x s) (y s)) := three (checked (arithmetic op)) X Y P

def Sound := ∀p : ℕ,Implements residues (fun _=>[]) (RingCode.residues p) (TapeCodec.residue p).write

theorem computed (sound : Sound) (op : Op) (p : ℕ) (x y : List Bool) :
    applyWord op p x y=(TapeCodec.residue p).write (act (RingCode.residues p) op (bitsValue x) (bitsValue y)) := by
  let s := WordProcedure.initial 8 (![x,y,natWord p] : Store 3)
  let t := prepare.eval s
  have a : s 0=x := rfl
  have b : s 1=y := rfl
  have c : s 2=natWord p := rfl
  have left : t 6=WordChunk.padded p x := by
    simp (disch := decide) [t,prepare,binary,BinaryWord.take,a,c,Function.update_of_ne]
  have right : t 7=WordChunk.padded p y := by
    simp (disch := decide) [t,prepare,binary,BinaryWord.take,a,b,c,Function.update_of_ne]
  change (residues.code op).proc.result t 8=_
  exact sound p op _ _ t (fun _ h=>False.elim (Finset.notMem_empty _ h))
    (left.trans (padEncoding p x)) (right.trans (padEncoding p y))

theorem valueEncoding (p : ℕ) (x : ZMod (2^p)) :
    bitsValue ((TapeCodec.residue p).write x)=x.val :=
  ChunkChoice.decode p x.val x.val_lt

theorem applyWidth (sound : Sound) (op : Op) (p : ℕ) (x y : List Bool) :
    (applyWord op p x y).length=p := by rw [computed sound]; simp [TapeCodec.residue]

theorem subtraction (sound : Sound) (p : ℕ) (x y : List Bool) (smaller : bitsValue y≤bitsValue x) (upper : bitsValue x<2^p) :
    bitsValue (applyWord .sub p x y)=bitsValue x-bitsValue y := by
  rw [computed sound,valueEncoding]
  change ((bitsValue x : ZMod (2^p))-(bitsValue y : ZMod (2^p))).val=_
  rw [←Nat.cast_sub smaller,ZMod.val_natCast,Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.sub_le ..) upper)]

theorem addition (sound : Sound) (p : ℕ) (x y : List Bool) (upper : bitsValue x+bitsValue y<2^p) :
    bitsValue (applyWord .add p x y)=bitsValue x+bitsValue y := by
  rw [computed sound,valueEncoding]
  change ((bitsValue x : ZMod (2^p))+(bitsValue y : ZMod (2^p))).val=_
  rw [←Nat.cast_add,ZMod.val_natCast,Nat.mod_eq_of_lt upper]

theorem product (sound : Sound) (p : ℕ) (x y : List Bool) (upper : bitsValue x*bitsValue y<2^p) :
    bitsValue (applyWord .mul p x y)=bitsValue x*bitsValue y := by
  rw [computed sound,valueEncoding]
  change ((bitsValue x : ZMod (2^p))*(bitsValue y : ZMod (2^p))).val=_
  rw [←Nat.cast_mul,ZMod.val_natCast,Nat.mod_eq_of_lt upper]

end Ssc.D1.BinaryMagnitude


