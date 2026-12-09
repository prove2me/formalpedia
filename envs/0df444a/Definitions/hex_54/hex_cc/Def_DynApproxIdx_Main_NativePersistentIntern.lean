-- Prove2me | Definitions.hex_54.hex_cc.Def_DynApproxIdx_Main_NativePersistentIntern
-- name    : DynApproxIdx_Main_NativePersistentIntern
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T19:45:59.137423+00:00
-- url     : https://prove2.me/theorems/54cc60a1-776a-543c-b56e-f1b8279fed79
-- title:
--   Persistent native signature interning and exact word-RAM execution
-- statement:
--   The native interner takes an ordered signature key and a persistent balanced root. Its compiled word-RAM execution returns the canonical numeric name and exactly the abstract updated table. A hit returns the original root and allocates no words. A miss inserts at the exact rank. With L = 1 + floor(log₂(population + 2)), at most 1800 L² bounded instructions and 1120 L² fresh words suffice. The original arena and both tapes are preserved, and all physical instruction prefixes satisfy coin and support-space bounds.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Sections 3 and 7–8, local parsing and persistent signature dictionaries.

import Definitions.hex_75.hex_19.Def_DynApproxIdx_Main_NativePersistentSplice

namespace DynApproxIdx.Main.SignatureArena
open RangeTree.RAM MeasuredSequence OrderedNameTable NativeOrderedLookup
open RangeTree.RAM.Expr (reg)

def keyNumber := (reg 7*reg 1+reg 8)*reg 1+reg 9

def lookupTable := Cmd.seq (.set 2 keyNumber) (.ifLt 0 (reg 50) (.seq (.set 0 (reg 50)) command)
  (.seq (.set 3 0) (.set 4 0)))

def keepName := Cmd.seq (.set 56 (reg 4-1)) (.set 54 (reg 50))

def getPopulation := Cmd.ifLt 0 (reg 50) (.set 10 (cell 50 12)) (.set 10 0)

def internFresh := Cmd.seq getPopulation (.seq leafCmd (.seq (.set 51 (reg 6)) (.seq (.set 6 (reg 6+13))
  (.seq (.set 56 (reg 10)) (.seq (.set 52 (reg 3)) (.seq (.set 53 0) nativeSplice))))))

def nativeIntern := Cmd.seq lookupTable (.ifLt 0 (reg 4) keepName internFresh)

def internRegs := insert 0 (insert 2 (insert 3 (insert 4 (insert 5 (insert 10 (insert 51 (insert 52 (insert 53 (insert 56 spliceRegisters)))))))))

def nameLog (t : Table) := Nat.log 2 (optCount t+2)+1

/-- A fixed native interning operation searches the persistent ordered signature
table. A hit returns its existing root without allocating. A miss allocates a
single new named leaf and inserts it at the exact reported rank. -/
def NativePersistentInternSpec : Prop :=
  (∀ (R B top : ℕ) (t : Table) (k : Key) (s : NatState), B^3<R → B<R → below B k → 128 ≤ top →
    top+1120*(nameLog t)^2<R → optCount t+1<R → Sound orderOps t → s.mem 6=top → s.mem 1=B →
    s.mem 7=(parts k).1 → s.mem 8=(parts k).2.1 → s.mem 9=(parts k).2.2 → optionPlaced B R top s 50 t →
    ∃ (cost words : ℕ) (d : NatState),cost≤1800*(nameLog t)^2 ∧ words≤1120*(nameLog t)^2 ∧ BEval R nativeIntern s cost d ∧
      d.input=s.input ∧ d.output=s.output ∧ d.mem 6=top+words ∧ d.mem 56=(intern t k).1 ∧
      optionPlaced B R (top+words) d 54 (intern t k).2 ∧ Sound orderOps (intern t k).2 ∧
      ((lookup k t).found.isSome → words=0 ∧ d.mem 54=s.mem 50) ∧
      ∀j,j∉internRegs → (j<top ∨ top+words≤j) → d.mem j=s.mem j) ∧ nativeIntern.room


open DynBrooks

def observe {w} (c : Config w) : NatState := ⟨fun i => (c.mem i).toNat,c.input,c.output⟩

/-- Running the compiled interner from a physical machine state preserves the
input and output streams and all earlier arena records. Each prefix stays inside
the command until the specified exit, consumes no random words, and has the
stated live-cell bound. -/
def NativeInternRAMSpec : Prop :=
  ∀ (σ w B top : ℕ) (t : Table) (k : Key) (P : Program) (ω : ℕ → BitVec w) (pc : ℕ) (c : Config w),
    (8*(nativeIntern.degree+1))*Nat.clog 2 (σ+3) ≤ w → c.pc=pc → At P pc (nativeIntern.emit.code pc) →
    B^3<cap σ → B<cap σ → below B k → 128 ≤ top → top+1120*(nameLog t)^2<cap σ → optCount t+1<cap σ →
    Sound orderOps t → (c.mem 6).toNat=top → (c.mem 1).toNat=B →
    (c.mem 7).toNat=(parts k).1 → (c.mem 8).toNat=(parts k).2.1 → (c.mem 9).toNat=(parts k).2.2 →
    optionPlaced B (cap σ) top (observe c) 50 t →
    ∃ (steps words : ℕ), steps ≤ (nativeIntern.emit.size+2)*(1800*(nameLog t)^2) ∧ words≤1120*(nameLog t)^2 ∧
      let out:=run P ω c steps
      out.pc=pc+nativeIntern.emit.size ∧ (out.mem 6).toNat=top+words ∧ (out.mem 56).toNat=(intern t k).1 ∧
      optionPlaced B (cap σ) (top+words) (observe out) 54 (intern t k).2 ∧ Sound orderOps (intern t k).2 ∧
      out.input=c.input ∧ out.output=c.output ∧
      ((lookup k t).found.isSome → words=0 ∧ out.mem 54=c.mem 50) ∧
      (∀ j, Outside 64 j → j∉internRegs → (j<top ∨ top+words≤j) → out.mem j=c.mem j) ∧
      (∀ j, j<steps → pc ≤ (run P ω c j).pc ∧ (run P ω c j).pc<pc+nativeIntern.emit.size ∧ ¬ IsCompleted P (run P ω c j)) ∧
      ∀ j ≤ steps, (run P ω c j).coinPos=c.coinPos ∧ usedCells (run P ω c j)≤usedCells c+j

end DynApproxIdx.Main.SignatureArena


