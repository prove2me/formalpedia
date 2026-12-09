-- Prove2me | Definitions.hex_8a.hex_77.Def_DynApproxIdx_Main_RangeTreeProgram
-- name    : DynApproxIdx_Main_RangeTreeProgram
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T15:45:58.387763+00:00
-- url     : https://prove2.me/theorems/8a770b82-2d3b-5596-80ae-68a455a1ea30
-- title:
--   A bounded register program for dynamic planar range reporting
-- statement:
--   A structured register program builds a two-level range tree, erases identifiers and reports planar rectangles. Preprocessing stably merges the primary and secondary orders, links live catalog entries and installs occupancy bits. Queries select dyadic primary blocks and follow the live entries of their secondary catalogs. A bounded source execution counts assignments, reads, writes and guard evaluations.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, §8.1, p. 44 (PDF p. 46), lines 1778–1787 and Fact 8.3. https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf

import Definitions.hex_2f.hex_3b.Def_DynApproxIdx_Main_RangeTreeRAM

namespace DynApproxIdx.Main.RangeTree
open DynBrooks

namespace RAM

/-- Observable state of a deterministic fragment between control transfers. -/
structure State (w : ℕ) where
  mem : ℕ → BitVec w
  input : List ℕ
  output : List ℕ

def view {w : ℕ} (st : Config w) : State w := ⟨st.mem, st.input, st.output⟩

inductive Prim where
  | one (d : ℕ)
  | copy (d x : ℕ)
  | add (d x y : ℕ)
  | sub (d x y : ℕ)
  | mul (d x y : ℕ)
  | div (d x y : ℕ)
  | mod (d x y : ℕ)
  | shift (d x y : ℕ)
  | load (d ptr : ℕ)
  | store (ptr x : ℕ)
  | read (d : ℕ)
  | write (x : ℕ)
  deriving Repr

def Prim.instr : Prim → Instr
  | .one d => .one d
  | .copy d x => .bor d x x
  | .add d x y => .add d x y
  | .sub d x y => .sub d x y
  | .mul d x y => .mul d x y
  | .div d x y => .udiv d x y
  | .mod d x y => .umod d x y
  | .shift d x y => .shl d x y
  | .load d ptr => .load d ptr
  | .store ptr x => .store ptr x
  | .read d => .read d
  | .write x => .write x

def put {w : ℕ} (s : State w) (i : ℕ) (v : BitVec w) : State w :=
  {s with mem := Function.update s.mem i v}

def Prim.eval {w : ℕ} (p : Prim) (s : State w) : Option (State w) :=
  match p with
  | .one d => some (put s d 1)
  | .copy d x => some (put s d (s.mem x))
  | .add d x y => some (put s d (s.mem x + s.mem y))
  | .sub d x y => some (put s d (s.mem x - s.mem y))
  | .mul d x y => some (put s d (s.mem x * s.mem y))
  | .div d x y => some (put s d ((s.mem x).udiv (s.mem y)))
  | .mod d x y => some (put s d ((s.mem x).umod (s.mem y)))
  | .shift d x y => some (put s d ((s.mem x) <<< (s.mem y).toNat))
  | .load d ptr => some (put s d (s.mem (s.mem ptr).toNat))
  | .store ptr x => some (put s (s.mem ptr).toNat (s.mem x))
  | .read d => s.input.head?.map fun x => {put s d (BitVec.ofNat w x) with input := s.input.tail}
  | .write x => some {s with output := s.output ++ [(s.mem x).toNat]}

inductive Block where
  | skip
  | prim (op : Prim)
  | seq (first second : Block)
  | branch (test : ℕ) (negative nonnegative : Block)
  | loop (test : ℕ) (body : Block)
  deriving Repr

def Block.size : Block → ℕ
  | .skip => 0
  | .prim _ => 1
  | .seq x y => x.size + y.size
  | .branch _ x y => 2 + x.size + y.size
  | .loop _ body => 3 + body.size

/-- Branch targets are absolute instruction indices. The common exit is immediately
after the fragment. The loop tests before each iteration, including the first. -/
def Block.code : Block → ℕ → Program
  | .skip, _ => []
  | .prim op, _ => [op.instr]
  | .seq x y, pc => x.code pc ++ y.code (pc+x.size)
  | .branch reg x y, pc =>
    [.bltz reg (pc+2+y.size)] ++ y.code (pc+1) ++ [.jmp (pc+(2+x.size+y.size))] ++
    x.code (pc+2+y.size)
  | .loop reg body, pc =>
    [.bltz reg (pc+2), .jmp (pc+(3+body.size))] ++ body.code (pc+2) ++ [.jmp pc]

/-- Every derivation records the exact number of native instructions executed. -/
inductive Exec {w : ℕ} : Block → State w → ℕ → State w → Prop where
  | skip (s) : Exec .skip s 0 s
  | prim {op s t} (ok : op.eval s = some t) : Exec (.prim op) s 1 t
  | seq {x y s u t m n} (left : Exec x s m u) (right : Exec y u n t) :
      Exec (.seq x y) s (m+n) t
  | yes {r x y s t n} (test : (s.mem r).msb = true) (next : Exec x s n t) :
      Exec (.branch r x y) s (1+n) t
  | no {r x y s t n} (test : (s.mem r).msb = false) (next : Exec y s n t) :
      Exec (.branch r x y) s (1+n+1) t
  | stop {r x s} (test : (s.mem r).msb = false) : Exec (.loop r x) s 2 s
  | more {r x s u t m n} (test : (s.mem r).msb = true) (body : Exec x s m u)
      (rest : Exec (.loop r x) u n t) : Exec (.loop r x) s (1+m+1+n) t

/-- The surrounding code is arbitrary. -/
def At (P : Program) (pc : ℕ) (frag : Program) : Prop :=
  ∀ i < frag.length, P[pc+i]? = frag[i]?

end RAM
end DynApproxIdx.Main.RangeTree

namespace DynApproxIdx.Main.RangeTree.RAM

inductive Op where | add | sub | mul | div | mod | min | pair
  deriving Repr

def Op.nat : Op → ℕ → ℕ → ℕ
  | .add => Nat.add
  | .sub => Nat.sub
  | .mul => Nat.mul
  | .div => Nat.div
  | .mod => Nat.mod
  | .min => Nat.min
  | .pair => Nat.pair

inductive Expr where
  | lit (n : ℕ)
  | reg (r : ℕ)
  | load (addr : Expr)
  | bin (op : Op) (a b : Expr)
  deriving Repr

def Expr.eval (m : ℕ → ℕ) : Expr → ℕ
  | .lit n => n
  | .reg r => m r
  | .load a => m (a.eval m)
  | .bin op a b => op.nat (a.eval m) (b.eval m)

instance (n : ℕ) : OfNat Expr n := ⟨.lit n⟩
instance : Add Expr := ⟨.bin .add⟩
instance : Sub Expr := ⟨.bin .sub⟩
instance : Mul Expr := ⟨.bin .mul⟩
instance : Div Expr := ⟨.bin .div⟩
instance : Mod Expr := ⟨.bin .mod⟩

/-- The persistent table fields and the temporary sort arrays use this address
calculation. A heap access has a constant expression depth. -/
def address (f l b s : Expr) : Expr :=
  128 + .bin .pair f (.bin .pair l (.bin .pair b s))

def table (f l b s : Expr) := Expr.load (address f l b s)

def seqs (xs : List Block) : Block := xs.foldr Block.seq .skip

def constCode (r : ℕ) (n : ℕ) : Block :=
  if n = 0 then .prim (.sub r r r)
  else if n = 1 then .prim (.one r)
  else
    .seq (constCode r (n / 2)) <| .seq (.prim (.add r r r)) <|
      if n % 2 = 1 then .seq (.prim (.one (r+1))) (.prim (.add r r (r+1))) else .skip
termination_by n
decreasing_by omega

def Op.emit (r : ℕ) : Op → Block
  | .add => .prim (.add r r (r+1))
  | .sub => .seq (.prim (.sub r r (r+1))) (.branch r (.prim (.sub r r r)) .skip)
  | .mul => .prim (.mul r r (r+1))
  | .div => .prim (.div r r (r+1))
  | .mod => .prim (.mod r r (r+1))
  | .min => .seq (.prim (.sub (r+2) r (r+1)))
      (.branch (r+2) .skip (.prim (.copy r (r+1))))
  | .pair => .seq (.prim (.sub (r+2) r (r+1))) (.branch (r+2)
      (.seq (.prim (.mul (r+2) (r+1) (r+1))) (.prim (.add r (r+2) r)))
      (seqs [.prim (.mul (r+2) r r), .prim (.add r (r+2) r), .prim (.add r r (r+1))]))

def Expr.emit (r : ℕ) : Expr → Block
  | .lit n => constCode r n
  | .reg i => .prim (.copy r i)
  | .load a => .seq (a.emit r) (.prim (.load r r))
  | .bin op a b => .seq (a.emit r) (.seq (b.emit (r+1)) (op.emit r))

inductive Cmd where
  | skip
  | set (r : ℕ) (e : Expr)
  | store (addr value : Expr)
  | read (r : ℕ)
  | write (e : Expr)
  | seq (a b : Cmd)
  | ifLt (a b : Expr) (yes no : Cmd)
  | whileLt (a b : Expr) (body : Cmd)
  deriving Repr

/-- Local variables are below 64. Expressions use the scratch range starting at 64. -/
def testCode (a b : Expr) : Block :=
  .seq (a.emit 64) (.seq (b.emit 65) (.prim (.sub 64 64 65)))

def Cmd.emit : Cmd → Block
  | .skip => .skip
  | .set r e => .seq (e.emit 64) (.prim (.copy r 64))
  | .store a v => .seq (a.emit 64) (.seq (v.emit 65) (.prim (.store 64 65)))
  | .read r => .prim (.read r)
  | .write e => .seq (e.emit 64) (.prim (.write 64))
  | .seq x y => .seq x.emit y.emit
  | .ifLt a b x y => .seq (testCode a b) (.branch 64 x.emit y.emit)
  | .whileLt a b x => .seq (testCode a b) (.loop 64 (.seq x.emit (testCode a b)))

def cmds (xs : List Cmd) := xs.foldr Cmd.seq .skip

def setTable (f l b s v : Expr) : Cmd := .store (address f l b s) v

def incr (r : ℕ) : Cmd := .set r (.reg r + 1)

def forUp (r : ℕ) (lo hi : Expr) (body : Cmd) : Cmd :=
  .seq (.set r lo) (.whileLt (.reg r) hi (.seq body (incr r)))

end DynApproxIdx.Main.RangeTree.RAM

namespace DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)

private def xy (field i : Expr) := table field 0 0 i
private def sortSlot (field i : Expr) := table field 0 0 i
private def writeSort (field i v : Expr) := setTable field 0 0 i v

/-- Merge two runs, reading the right run first only for a strictly smaller key.
The cursors 30 and 31 and output index 32 start at zero. -/
def mergeRuns (nl nr : Expr) (left right key : Expr → Expr) (emit : Expr → Expr → Cmd) : Cmd :=
  let takeLeft := cmds [.set 33 (left (reg 30)), incr 30]
  let takeRight := cmds [.set 33 (right (reg 31)), incr 31]
  cmds [.set 30 0, .set 31 0,
    forUp 32 0 (nl + nr) (cmds [
      .ifLt (reg 30) nl
        (.ifLt (reg 31) nr
          (.ifLt (key (right (reg 31))) (key (left (reg 30))) takeRight takeLeft)
          takeLeft)
        takeRight,
      emit (reg 32) (reg 33)])]

def inputPoint : Cmd :=
  cmds [.read 6, setTable 0 0 0 (reg 5) (reg 6),
    .read 6, setTable 1 0 0 (reg 5) (reg 6),
    .read 6, writeSort 7 (reg 5) (reg 5)]

/-- Read n and its triples, storing both coordinates and the original order of identifiers. -/
def inputArrays : Cmd := .seq (.read 4) (forUp 5 0 (reg 4) inputPoint)

/-- Bottom-up stable x-sort. Register 7 records which of fields 7 and 8 holds the result. -/
def sortX : Cmd :=
  cmds [.set 7 7, .set 8 1, .whileLt (reg 8) (reg 4) (cmds [
    .set 9 0, .whileLt (reg 9) (reg 4) (cmds [
      .set 10 (.bin .min (reg 8) (reg 4 - reg 9)),
      .set 11 (.bin .min (reg 8) (reg 4 - (reg 9 + reg 10))),
      mergeRuns (reg 10) (reg 11)
        (fun i => sortSlot (reg 7) (reg 9+i))
        (fun i => sortSlot (reg 7) (reg 9+reg 10+i))
        (xy 0)
        (fun s i => writeSort (15-reg 7) (reg 9+s) i),
      .set 9 (reg 9 + 2*reg 8)]),
    .set 8 (2*reg 8), .set 7 (15-reg 7)])]

/-- Thread all slots and fill their inverse y-ranks. Then initialize one occupancy
bit per nonempty dyadic piece. Registers 8, 12, 13, 14 hold capacity, level,
primary block, and real length. -/
def initializeCatalog : Cmd :=
  let slot := fun s => table 3 (reg 12) (reg 13) s
  let putField := fun f s v => setTable f (reg 12) (reg 13) s v
  cmds [forUp 15 0 (reg 14) (cmds [
    putField 4 (slot (reg 15)) (reg 15),
    .ifLt (reg 15+1) (reg 14)
      (putField 5 (reg 15) (slot (reg 15+1)+1))
      (putField 5 (reg 15) 0)]),
    .set 16 0, .set 17 1, .set 18 (reg 8),
    .whileLt 0 (reg 18) (cmds [
      forUp 19 0 (reg 18) (.ifLt (reg 19*reg 17) (reg 14)
        (putField 6 (.bin .pair (reg 16) (reg 19)) 1) .skip),
      incr 16, .set 17 (2*reg 17), .set 18 (reg 18/2)])]

/-- Populate leaves from x-order and merge children's y-catalogs level by level. -/
def buildLevels : Cmd :=
  let fillLeaf := cmds [
    .set 20 (sortSlot (reg 7) (reg 9)),
    setTable 2 0 0 (reg 20) (reg 9),
    setTable 3 0 (reg 13) 0 (reg 20)]
  let fillParent := cmds [
    .set 10 (.bin .min (reg 14) (reg 8/2)),
    .set 11 (reg 14-reg 10),
    mergeRuns (reg 10) (reg 11)
      (table 3 (reg 12-1) (2*reg 13))
      (table 3 (reg 12-1) (2*reg 13+1))
      (xy 1)
      (fun s i => setTable 3 (reg 12) (reg 13) s i)]
  cmds [.set 12 0, .set 8 1, .set 21 1,
    .whileLt 0 (reg 21) (cmds [
      .set 9 0, .set 13 0,
      .whileLt (reg 9) (reg 4) (cmds [
        .set 14 (.bin .min (reg 8) (reg 4-reg 9)),
        .ifLt (reg 12) 1 fillLeaf fillParent,
        initializeCatalog,
        .set 9 (reg 9+reg 8), incr 13]),
      .ifLt (reg 8) (reg 4)
        (cmds [.set 8 (2*reg 8), incr 12])
        (.set 21 0)])]

def buildCmd : Cmd := cmds [inputArrays, sortX, buildLevels]

end DynApproxIdx.Main.RangeTree.RAM

namespace DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)

private def field (f s : Expr) := table f (reg 12) (reg 13) s
private def putField (f s v : Expr) := setTable f (reg 12) (reg 13) s v
private def occ (k node : Expr) := field 6 (.bin .pair k node)

/-- Search the live slots of the current catalog from slot 26, returning its
nearest live successor (including itself), or predecessor when forward is false.
The result in register 27 equals the catalog length if the search is empty. -/
def seekSlot (forward : Bool) : Cmd :=
  let hasSibling := if forward then 1 - reg 36%2 else reg 36%2
  let sibling := if forward then reg 36+1 else reg 36-1
  let preferred := if forward then 2*reg 36 else 2*reg 36+1
  let other := if forward then 2*reg 36+1 else 2*reg 36
  let probe := cmds [
    .set 40 sibling,
    .ifLt (reg 40*reg 37) (reg 14)
      (.ifLt 0 (occ (reg 35) (reg 40)) (cmds [.set 36 (reg 40), .set 38 1]) .skip)
      .skip]
  cmds [.set 27 (reg 14), .ifLt (reg 26) (reg 14) (cmds [
    .set 35 0, .set 36 (reg 26), .set 37 1, .set 38 (occ 0 (reg 26)), .set 39 1,
    .whileLt 0 (reg 39) (.ifLt 0 (reg 38) (.set 39 0)
      (.ifLt (reg 35) (reg 12)
        (cmds [.ifLt 0 hasSibling probe .skip,
          .ifLt (reg 38) 1
            (cmds [.set 36 (reg 36/2), incr 35, .set 37 (2*reg 37)]) .skip])
        (.set 39 0))),
    .ifLt 0 (reg 38) (cmds [
      .whileLt 0 (reg 35) (cmds [
        .set 35 (reg 35-1), .set 37 (reg 37/2), .set 40 preferred, .set 41 other,
        .ifLt (reg 40*reg 37) (reg 14)
          (.ifLt 0 (occ (reg 35) (reg 40)) (.set 36 (reg 40)) (.set 36 (reg 41)))
          (.set 36 (reg 41))]),
      .set 27 (reg 36)]) .skip]) .skip]

/-- Erase slot 25. Copy its successor into the predecessor's thread and repair
the occupancy bit on one ancestor at each secondary level. -/
def eraseSlot : Cmd :=
  cmds [.ifLt 0 (reg 25) (cmds [
    .set 26 (reg 25-1), seekSlot false,
    .ifLt (reg 27) (reg 14) (putField 5 (reg 27) (field 5 (reg 25))) .skip]) .skip,
    .set 35 0, .set 36 (reg 25), .set 37 1, .set 38 0,
    .whileLt (reg 35) (reg 12+1) (cmds [
      putField 6 (.bin .pair (reg 35) (reg 36)) (reg 38),
      .ifLt (reg 35) (reg 12)
        (.ifLt (reg 38) 1 (cmds [
          .ifLt (reg 36%2) 1 (.set 40 (reg 36+1)) (.set 40 (reg 36-1)),
          .ifLt (reg 40*reg 37) (reg 14) (.set 38 (occ (reg 35) (reg 40))) .skip]) .skip) .skip,
      incr 35, .set 36 (reg 36/2), .set 37 (2*reg 37)])]

def eraseCmd : Cmd :=
  cmds [.read 50, .set 51 (table 2 0 0 (reg 50)), .set 12 0, .set 8 1, .set 21 1,
    .whileLt 0 (reg 21) (cmds [
      .set 13 (reg 51/reg 8), .set 14 (.bin .min (reg 8) (reg 4-reg 13*reg 8)),
      .set 25 (field 4 (reg 50)), eraseSlot,
      .ifLt (reg 8) (reg 4) (cmds [.set 8 (2*reg 8), incr 12]) (.set 21 0)])]

/-- First index with key at least the threshold, in register 28. -/
def lowerBound (len threshold : Expr) (key : Expr → Expr) : Cmd :=
  cmds [.set 28 0, .set 29 len,
    .whileLt (reg 28) (reg 29) (cmds [
      .set 30 ((reg 28+reg 29)/2),
      .ifLt (key (reg 30)) threshold (.set 28 (reg 30+1)) (.set 29 (reg 30))])]

def reportNode : Cmd :=
  cmds [.set 14 (.bin .min (reg 8) (reg 4-reg 13*reg 8)),
    lowerBound (reg 14) (reg 53) (fun s => table 1 0 0 (field 3 s)),
    .set 26 (reg 28), seekSlot true,
    .ifLt (reg 27) (reg 14) (cmds [
      .set 45 (field 3 (reg 27)+1),
      .whileLt 0 (reg 45) (cmds [
        .set 46 (reg 45-1),
        .ifLt (reg 54) (table 1 0 0 (reg 46)) (.set 45 0)
          (cmds [.write (reg 46), .set 45 (field 5 (field 4 (reg 46)))])])]) .skip]

def reportCmd : Cmd :=
  let keyX := fun r => table 0 0 0 (table 3 0 r 0)
  cmds [.read 51, .read 52, .read 53, .read 54,
    lowerBound (reg 4) (reg 51) keyX, .set 55 (reg 28),
    lowerBound (reg 4) (reg 52+1) keyX, .set 56 (reg 28),
    .set 12 0, .set 8 1,
    .whileLt (reg 55) (reg 56) (cmds [
      .ifLt 0 (reg 55%2) (cmds [.set 13 (reg 55), reportNode]) .skip,
      .ifLt 0 (reg 56%2) (cmds [.set 13 (reg 56-1), reportNode]) .skip,
      .set 55 ((reg 55+1)/2), .set 56 (reg 56/2), incr 12, .set 8 (2*reg 8)])]

end DynApproxIdx.Main.RangeTree.RAM

namespace DynApproxIdx.Main.RangeTree.RAM
open DynBrooks

def Outside (r i : ℕ) : Prop := i < r ∨ 128 ≤ i


structure NatState where
  mem : ℕ → ℕ
  input : List ℕ
  output : List ℕ

def NatState.put (s : NatState) (i x : ℕ) : NatState := {s with mem := Function.update s.mem i x}


inductive Executes (check : NatState → Expr → Prop) (testOK : NatState → Expr → Expr → Prop)
    (readOK : ℕ → Prop) : Cmd → NatState → ℕ → NatState → Prop where
  | skip (s) : Executes check testOK readOK .skip s 0 s
  | set {r e s} (ok : check s e) : Executes check testOK readOK (.set r e) s 1 (s.put r (e.eval s.mem))
  | store {a e s} (addrOK : check s a) (ext : Outside 64 (a.eval s.mem))
      (ok : check s e) : Executes check testOK readOK (.store a e) s 1 (s.put (a.eval s.mem) (e.eval s.mem))
  | read {r s x xs} (hx : s.input = x :: xs) (bound : readOK x) :
      Executes check testOK readOK (.read r) s 1 {(s.put r x) with input := xs}
  | write {e s} (ok : check s e) :
      Executes check testOK readOK (.write e) s 1 {s with output := s.output ++ [e.eval s.mem]}
  | seq {a b s u t m n} (left : Executes check testOK readOK a s m u) (right : Executes check testOK readOK b u n t) : Executes check testOK readOK (.seq a b) s (m+n) t
  | yes {a b x y s n t} (ok : testOK s a b) (test : a.eval s.mem < b.eval s.mem)
      (next : Executes check testOK readOK x s n t) : Executes check testOK readOK (.ifLt a b x y) s (1+n) t
  | no {a b x y s n t} (ok : testOK s a b) (test : b.eval s.mem ≤ a.eval s.mem)
      (next : Executes check testOK readOK y s n t) : Executes check testOK readOK (.ifLt a b x y) s (1+n) t
  | stop {a b x s} (ok : testOK s a b) (test : b.eval s.mem ≤ a.eval s.mem) :
      Executes check testOK readOK (.whileLt a b x) s 1 s
  | more {a b x s u t m n} (ok : testOK s a b) (test : a.eval s.mem < b.eval s.mem)
      (body : Executes check testOK readOK x s m u) (rest : Executes check testOK readOK (.whileLt a b x) u n t) :
      Executes check testOK readOK (.whileLt a b x) s (1+m+n) t


def Expr.small (R : ℕ) (m : ℕ → ℕ) : Expr → Prop
  | .lit n => n < R
  | .reg i => Outside 64 i ∧ m i < R
  | .load a => a.small R m ∧ Outside 64 (a.eval m) ∧ m (a.eval m) < R
  | .bin _ a b => a.small R m ∧ b.small R m


abbrev BEval (R : ℕ) := Executes (fun s e => e.small R s.mem)
  (fun s a b => a.small R s.mem ∧ b.small R s.mem) (fun x => x < R)


def cap (σ : ℕ) := (σ+3)^8


def Layout (mem : ℕ → ℕ) (pts : Points) (S : Set ℕ) : Prop :=
  mem 4 = pts.length ∧
  (∀ i < pts.length, mem (addr 0 0 0 i) = (point pts i).1 ∧
    mem (addr 1 0 0 i) = (point pts i).2.1) ∧
  (∀ s i, (xOrder pts)[s]? = some i → mem (addr 2 0 0 i) = s) ∧
  ∀ l ≤ height pts.length, ∀ b, b * 2^l < pts.length →
    let ids := catalog pts l b
    (∀ s i, ids[s]? = some i →
      mem (addr 3 l b s) = i ∧ mem (addr 4 l b i) = s ∧
      (i ∈ S → mem (addr 5 l b s) = nextLive ids S s)) ∧
    ∀ k ≤ l, ∀ r, r * 2^k < ids.length →
      mem (addr 6 l b (Nat.pair k r)) = occupied ids S k r


def H (n : ℕ) := height n + 1

def zeroInput (pts : Points) : NatState := ⟨fun _ => 0,pointWords pts,[]⟩

def BuildTrace : Prop := ∃ B : ℕ, ∀ pts σ, BoundedWords (pointWords pts) σ →
  ∃ n s, BEval (cap σ) buildCmd (zeroInput pts) n s ∧
    n ≤ B*(pts.length+1)*H pts.length ∧ s.input = [] ∧ Layout s.mem pts {i | i < pts.length}

def EraseTrace : Prop := ∃ D : ℕ, ∀ (pts : Points) (S : Set ℕ) (i σ : ℕ) (s : NatState),
  S ⊆ {j | j < pts.length} → i ∈ S → BoundedWords (pointWords pts) σ →
  BoundedWords (RROp.del i).words σ → s.input = [i] → Layout s.mem pts S →
  ∃ n t, BEval (cap σ) eraseCmd s n t ∧ n ≤ D*(H pts.length)^2 ∧
    t.input = [] ∧ Layout t.mem pts ((RROp.del i).apply S)

def ReportTrace : Prop := ∃ Q : ℕ, ∀ (pts : Points) (S : Set ℕ) (a b c d σ : ℕ) (s : NatState),
  S ⊆ {j | j < pts.length} → BoundedWords (pointWords pts) σ →
  BoundedWords (RROp.report a b c d).words σ → s.input = [a,b,c,d] → Layout s.mem pts S →
  ∃ n t lo hi, BEval (cap σ) reportCmd s n t ∧ t.input = [] ∧ Layout t.mem pts S ∧
    hi ≤ pts.length ∧ (∀ i < pts.length, (lo ≤ (xOrder pts).idxOf i ∧ (xOrder pts).idxOf i < hi) ↔
      (a ≤ (point pts i).1 ∧ (point pts i).1 ≤ b)) ∧
    let nodes := cover (H pts.length) 0 lo hi
    let out := t.output.drop s.output.length
    (∀ i, out.count i = catalogHits pts S nodes c d i) ∧
    n ≤ Q*((nodes.length+1)*H pts.length + out.length)


abbrev BRun (R : ℕ) (c : Cmd) (s : NatState) (budget : ℕ) (post : NatState → Prop) : Prop :=
  ∃ n t, BEval R c s n t ∧ n ≤ budget ∧ post t


def InputPrefix (pts : Points) (i : ℕ) (s : NatState) : Prop :=
  i ≤ pts.length ∧ s.mem 4 = pts.length ∧ s.mem 5 = i ∧
  s.input = (pts.drop i).flatMap (fun p => [p.1,p.2.1,p.2.2]) ∧ s.output = [] ∧
  ∀ j < i, s.mem (addr 0 0 0 j) = (point pts j).1 ∧
    s.mem (addr 1 0 0 j) = (point pts j).2.1 ∧ s.mem (addr 7 0 0 j) = j


def SortedInput (pts : Points) (s : NatState) : Prop :=
  s.mem 4 = pts.length ∧ (s.mem 7 = 7 ∨ s.mem 7 = 8) ∧ s.input = [] ∧ s.output = [] ∧
  (∀ i < pts.length, s.mem (addr 0 0 0 i) = (point pts i).1 ∧ s.mem (addr 1 0 0 i) = (point pts i).2.1) ∧
  ∀ r i, (xOrder pts)[r]? = some i → s.mem (addr (s.mem 7) 0 0 r) = i

def SortXTrace : Prop := ∃ C : ℕ, ∀ pts σ, BoundedWords (pointWords pts) σ →
  ∀ s, InputPrefix pts pts.length s →
    BRun (cap σ) sortX s (C*(pts.length+1)*H pts.length) (SortedInput pts)

def LevelTrace : Prop := ∃ C : ℕ, ∀ pts σ, BoundedWords (pointWords pts) σ →
  ∀ s, SortedInput pts s →
    BRun (cap σ) buildLevels s (C*(pts.length+1)*H pts.length)
      (fun t => t.input = [] ∧ Layout t.mem pts {i | i < pts.length})


def buildProgram := buildCmd.emit.code 0
def eraseProgram := eraseCmd.emit.code 0
def reportProgram := reportCmd.emit.code 0


def BuildNative (build : Program) : Prop :=
    ∃ (B : ℝ) (u : ℕ), 0 ≤ B ∧
    ∀ (erase query : Program) (pts : Points) (σ w : ℕ),
      BoundedWords (pointWords pts) σ → u * Nat.clog 2 (σ + 3) ≤ w →
      ∀ ω : ℕ → BitVec w,
        let P := link build erase query
        let start := initConfig w (pointWords pts)
        LeReal (time P ω start) (B * ((pts.length : ℝ) + 1) * L pts) ∧
        ∃ st, complete P ω start = some st ∧ Ready build.length st pts {i | i < pts.length}

def EraseNative (erase : Program) : Prop :=
    ∃ (D : ℝ) (u : ℕ), 0 ≤ D ∧
    ∀ (build query : Program) (pts : Points) (S : Set ℕ) (i σ w : ℕ),
      S ⊆ {j | j < pts.length} → i ∈ S →
      BoundedWords (pointWords pts) σ → BoundedWords (RROp.del i).words σ →
      u * Nat.clog 2 (σ + 3) ≤ w → ∀ (ω : ℕ → BitVec w) (st : Config w),
      Ready build.length st pts S →
        let P := link build erase query
        let start := feed st (RROp.del i).words
        LeReal (time P ω start) (D * L pts ^ 2) ∧
        ∃ st', complete P ω start = some st' ∧ Ready build.length st' pts ((RROp.del i).apply S)

def ReportNative (query : Program) : Prop :=
    ∃ (Q : ℝ) (u : ℕ), 0 ≤ Q ∧
    ∀ (build erase : Program) (pts : Points) (S : Set ℕ) (a b c d σ w : ℕ),
      S ⊆ {j | j < pts.length} →
      BoundedWords (pointWords pts) σ → BoundedWords (RROp.report a b c d).words σ →
      u * Nat.clog 2 (σ + 3) ≤ w → ∀ (ω : ℕ → BitVec w) (st : Config w),
      Ready build.length st pts S →
        let P := link build erase query
        let start := feed st (RROp.report a b c d).words
        ∃ (lo hi : ℕ) (st' : Config w), hi ≤ pts.length ∧
          (∀ i < pts.length,
            (lo ≤ (xOrder pts).idxOf i ∧ (xOrder pts).idxOf i < hi) ↔
              (a ≤ (point pts i).1 ∧ (point pts i).1 ≤ b)) ∧
          complete P ω start = some st' ∧ Ready build.length st' pts S ∧
          let nodes := cover (height pts.length + 1) 0 lo hi
          let out := st'.output.drop st.output.length
          (∀ i, out.count i = catalogHits pts S nodes c d i) ∧
          LeReal (time P ω start) (Q * (((nodes.length : ℝ) + 1) * L pts + out.length))


end DynApproxIdx.Main.RangeTree.RAM


