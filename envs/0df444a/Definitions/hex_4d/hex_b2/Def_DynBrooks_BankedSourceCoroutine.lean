-- Prove2me | Definitions.hex_4d.hex_b2.Def_DynBrooks_BankedSourceCoroutine
-- name    : DynBrooks_BankedSourceCoroutine
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T15:30:36.012354+00:00
-- url     : https://prove2.me/theorems/4db2fff8-996b-5fbf-a05f-7b78fbc458dd
-- title:
--   A finite one-hot coroutine image for pausing and resuming any source program
-- statement:
--   Each in-range source location has one sign-bit marker and a fixed-size record containing its native opcode and continuation stubs. The dispatcher selects and clears the old mark. On return the code marks the new location and distinguishes input consumption, blocked reads, stuck states, and other progress.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf, Appendix A, pp. 56–57 (PDF pp. 58–59), proof of Lemma 3.4. Finite coroutine implementation for interleaved source lanes.

import Definitions.hex_ce.hex_45.Def_DynBrooks_BankedSourceStep

namespace DynBrooks

/-- The caller selects a disjoint set of statically encoded core marks, one per
in-range source program location. A nonexistent source location has no mark. -/
def SourcePCMarks {w : ℕ} (c : BankConfig w) (base size pc : ℕ) : Prop :=
  ∀ i < size, c.cpu.mem (base+i) = if i=pc then 0-1 else 0

structure CoroutineLayout where
  entry : ℕ
  base : ℕ
  bank : ℕ
  advanced : ℕ
  consumed : ℕ
  blocked : ℕ
  stuck : ℕ
  ready : Bool
  expose : Bool

def CoroutineLayout.body (α : CoroutineLayout) (size p : ℕ) := α.entry+size+1+16*p

def CoroutineLayout.save (α : CoroutineLayout) (size p : ℕ) :=
  if p < size then α.body size p+8 else α.advanced

def CoroutineLayout.saveRead (α : CoroutineLayout) (size p : ℕ) :=
  if p < size then α.body size p+14 else α.consumed

def CoroutineLayout.resume (α : CoroutineLayout) (size : ℕ) (o : VirtualStep) :=
  if o.isInput then α.saveRead size else α.save size

def CoroutineLayout.slot (α : CoroutineLayout) (R : Program) (p i : ℕ) : BankInstr :=
  let loc:=α.body R.length p
  let o:=VirtualStep.decode R[p]?
  let piece:=o.block α.bank p (α.resume R.length o) (loc+10) (loc+12) α.ready α.expose
  if i=0 then .core (.add (α.base+p) 5 5)
  else if i < 8 then piece[i-1]?.getD (.core .halt)
  else if i=8 ∨ i=10 ∨ i=12 ∨ i=14 then .core (.sub (α.base+p) 5 4)
  else if i=9 then .core (.jmp α.advanced)
  else if i=11 then .core (.jmp α.blocked)
  else if i=13 then .core (.jmp α.stuck)
  else if i=15 then .core (.jmp α.consumed)
  else .core .halt

/-- A single finite program first searches for the marked source PC, then
executes its opcode. Each record has fixed size, including its continuation
stubs. Control returns to the scheduler with the new virtual PC marked. -/
def CoroutineLayout.code (α : CoroutineLayout) (R : Program) : BankProgram :=
  let n:=R.length
  List.ofFn fun i : Fin (n+1+16*n) =>
    if i.val < n then .core (.bltz (α.base+i.val) (α.body n i.val))
    else if i.val=n then .core (.jmp α.stuck)
    else α.slot R ((i.val-n-1)/16) ((i.val-n-1)%16)

def CoroutineLayout.exit (α : CoroutineLayout) : VirtualStep → ℕ
  | .input _ => if α.ready then α.consumed else α.blocked
  | .halt | .outside => α.stuck
  | _ => α.advanced

/-- A completed coroutine call advances one virtual source instruction or
returns its precise blocked/stuck status. Its layout uniformly handles source
PCs of any magnitude and any positive word width. -/
def SourceCoroutineSpec : Prop :=
  ∀ (α : CoroutineLayout) (R : Program),
    (α.code R).direct ∧
    ∀ (L : BankProgram), (∀ i < (α.code R).length, L[α.entry+i]?=(α.code R)[i]?) →
    ∀ (w : ℕ) (ω η : ℕ → BitVec w) (c : BankConfig w) (s : Config w),
    0 < w → 6 ≤ α.base → c.cpu.pc=α.entry → c.cpu.mem 4=1 → c.cpu.mem 5=0 →
    SourcePCMarks c α.base R.length s.pc → α.ready = !s.input.isEmpty →
    (∀ a, c.cells (α.bank,a)=s.mem a) →
    (∀ i x xs, R[s.pc]?=some (.read i) → s.input=x::xs → c.cpu.mem 1=BitVec.ofNat w x) →
    (∀ i, R[s.pc]?=some (.coin i) → ω c.cpu.coinPos=η s.coinPos) →
    let v:=step R η s;
    ∃ t, 1 ≤ t ∧ t ≤ R.length+9 ∧ let d:=bankRun L ω c t;
      d.cpu.pc=α.exit (VirtualStep.decode R[s.pc]?) ∧ SourcePCMarks d α.base R.length v.pc ∧
      (∀ a, d.cells (α.bank,a)=v.mem a) ∧ (∀ b ≠ α.bank, ∀ a, d.cells (b,a)=c.cells (b,a)) ∧
      (∀ i, 2 ≤ i → (i < α.base ∨ α.base+R.length ≤ i) → d.cpu.mem i=c.cpu.mem i) ∧
      d.cpu.input=c.cpu.input ∧ d.cpu.output=c.cpu.output++(if α.expose then v.output.drop s.output.length else []) ∧
      d.cpu.coinPos=c.cpu.coinPos+(v.coinPos-s.coinPos) ∧
      ∀ a ≤ t, (bankRun L ω c a).cells.support.card ≤ c.cells.support.card+1

end DynBrooks


