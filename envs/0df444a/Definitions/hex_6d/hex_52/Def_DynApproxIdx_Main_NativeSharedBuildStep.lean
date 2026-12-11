-- Prove2me | Definitions.hex_6d.hex_52.Def_DynApproxIdx_Main_NativeSharedBuildStep
-- name    : DynApproxIdx_Main_NativeSharedBuildStep
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T23:48:33.874406+00:00
-- url     : https://prove2.me/theorems/6d52d7b0-aa7d-5ce9-bd2a-c9116b3ba7fa
-- title:
--   Execute one instruction of a suspended shared-heap build
-- statement:
--   A static build instruction operates on the virtual register frame and the actual shared heap, then saves its continuation address.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_e3.hex_bb.Def_DynApproxIdx_Main_NativeSavedWordFrame

namespace DynApproxIdx.Main.NativeSharedBuildStep
open DynBrooks RangeTree.RAM
open NativeSavedWordFrame (slot fetch save setPC)

inductive Arithmetic
  | add | sub | mul | div | mod | shl

def Arithmetic.word {w : ℕ} : Arithmetic → BitVec w → BitVec w → BitVec w
  | .add => (·+·)
  | .sub => (·-·)
  | .mul => (·*·)
  | .div => BitVec.udiv
  | .mod => BitVec.umod
  | .shl => fun x y=>x <<< y.toNat

def Arithmetic.prim : Arithmetic → ℕ → ℕ → ℕ → Prim
  | .add => .add
  | .sub => .sub
  | .mul => .mul
  | .div => .div
  | .mod => .mod
  | .shl => .shift

inductive Op
  | one (d : ℕ)
  | copy (d r : ℕ)
  | arithmetic (kind : Arithmetic) (d x y : ℕ)
  | load (d ptr : ℕ)
  | store (ptr r : ℕ)
  | branch (r target : ℕ)
  | jump (target : ℕ)

/-- Decodes the instruction subset used by the static command compiler.
Outside this subset the source is not advanced by a static build task. -/
def decode : Instr → Option Op
  | .one d => some (.one d)
  | .bor d i j => if i=j then some (.copy d i) else none
  | .add d i j => some (.arithmetic .add d i j)
  | .sub d i j => some (.arithmetic .sub d i j)
  | .mul d i j => some (.arithmetic .mul d i j)
  | .udiv d i j => some (.arithmetic .div d i j)
  | .umod d i j => some (.arithmetic .mod d i j)
  | .shl d i j => some (.arithmetic .shl d i j)
  | .load d i => some (.load d i)
  | .store i j => some (.store i j)
  | .bltz i p => some (.branch i p)
  | .jmp p => some (.jump p)
  | _ => none

def Op.regs : Op → List ℕ
  | .one d => [d]
  | .copy d r | .load d r | .store d r => [d,r]
  | .arithmetic _ d x y => [d,x,y]
  | .branch r _ => [r]
  | .jump _ => []

def Op.jumps : Op → List ℕ
  | .branch _ j | .jump j => [j]
  | _ => []

def mapped (f i : ℕ) := if i < 128 then slot f i else i
def image {w : ℕ} (f : ℕ) (s : State w) (i : ℕ) := s.mem (mapped f i)

def accessible (f i : ℕ) := 128 ≤ i ∧ (i < f ∨ f+129 ≤ i)
def visible (f i : ℕ) := i < 128 ∨ accessible f i
def Op.indirect : Op → Option ℕ
  | .load _ p | .store p _ => some p
  | _ => none

def Op.destination {w : ℕ} (o : Op) (f : ℕ) (s : State w) (pc : ℕ) :=
  match o with
  | .branch r j => if (image f s r).msb then j else pc+1
  | .jump j => j
  | _ => pc+1

def Op.writes {w : ℕ} (o : Op) (f : ℕ) (s : State w) : Option (ℕ×BitVec w) :=
  let m:=image f s
  match o with
  | .one d => some (d,1)
  | .copy d r => some (d,m r)
  | .arithmetic kind d x y => some (d,kind.word (m x) (m y))
  | .load d p => some (d,m (m p).toNat)
  | .store p r => some ((m p).toNat,m r)
  | .branch .. | .jump .. => none

def Op.body : Op → Block
  | .one d => .seq (.prim (.one 2)) (save d 2)
  | .copy d r => .seq (fetch r 0) (save d 0)
  | .arithmetic kind d x y => .seq (fetch x 0) (.seq (fetch y 1)
      (.seq (.prim (kind.prim 2 0 1)) (save d 2)))
  | .load d p => .seq (fetch p 0) (.seq (.prim (.load 2 0)) (save d 2))
  | .store p r => .seq (fetch p 0) (.seq (fetch r 1) (.prim (.store 0 1)))
  | .branch .. | .jump .. => .skip

def Op.block (o : Op) (pc : ℕ) : Block :=
  match o with
  | .branch r j => .seq (fetch r 0) (.branch 0 (setPC j) (setPC (pc+1)))
  | .jump j => setPC j
  | _ => .seq o.body (setPC (pc+1))

def written {w : ℕ} (f : ℕ) (effect : Option (ℕ×BitVec w)) : List ℕ :=
  effect.toList.map (fun p=>mapped f p.1)

def update {w : ℕ} (m : ℕ → BitVec w) (effect : Option (ℕ×BitVec w)) : ℕ → BitVec w :=
  effect.elim m (fun x=>Function.update m x.1 x.2)

structure Ready {w : ℕ} (f pc : ℕ) (o : Op) (s : State w) : Prop where
  frame : 128 ≤ f ∧ f+129 < 2^w ∧ (s.mem 63).toNat=f
  regs : ∀j∈o.regs,j < 128
  jumpFits : pc+1 < 2^w ∧ ∀j∈o.jumps,j < 2^w
  heaps : ∀r,o.indirect=some r → accessible f (image f s r).toNat

def Result {w : ℕ} (f pc : ℕ) (o : Op) (s d : State w) :=
  (d.mem f).toNat=o.destination f s pc ∧ (d.mem 63).toNat=f ∧
  (∀i,visible f i → image f d i=update (image f s) (o.writes f s) i) ∧
  d.input=s.input ∧ d.output=s.output ∧
  ∀i,8 ≤ i → i≠f → i∉written f (o.writes f s) → d.mem i=s.mem i

def Spec : Prop :=
  ∀ (w f pc : ℕ) (o : Op) (s : State w),Ready f pc o s →
    ∃ (cost : ℕ) (d : State w),cost ≤ (o.block pc).size ∧ Exec (o.block pc) s cost d ∧ Result f pc o s d
end DynApproxIdx.Main.NativeSharedBuildStep


