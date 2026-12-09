-- Prove2me | Definitions.hex_ce.hex_45.Def_DynBrooks_BankedSourceStep
-- name    : DynBrooks_BankedSourceStep
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T14:33:41.853916+00:00
-- url     : https://prove2.me/theorems/ce451d81-6a60-5ce4-8988-004c36676ff3
-- title:
--   Cooperative execution of complete source programs in a sparse bank
-- statement:
--   The decode table covers every source instruction and out-of-range execution. The compiled finite image has a block for each source PC, parameterized by resume, blocked and stuck continuations. Input is supplied in a scratch register, live output can be exposed, and a simulated source coin reads the next actual host coin. All entries use at most two scratch registers; the specification tracks every intermediate bank support.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf, Appendix A, pp. 56–57 (PDF pp. 58–59), proof of Lemma 3.4. Sparse-bank implementation of independent, suspendible word-RAM copies in Appendix A.

import Definitions.hex_ce.hex_6e.Def_DynBrooks_BankedSourceData

namespace DynBrooks

/-- All source program locations, including a halted or out-of-range location. -/
inductive VirtualStep where
  | data (o : BankDataOp)
  | branch (i l : ℕ)
  | jump (l : ℕ)
  | coin (i : ℕ)
  | input (i : ℕ)
  | output (i : ℕ)
  | halt
  | outside
  deriving DecidableEq

def VirtualStep.original : VirtualStep → Option Instr
  | .data o => some o.source
  | .branch i l => some (.bltz i l)
  | .jump l => some (.jmp l)
  | .coin i => some (.coin i)
  | .input i => some (.read i)
  | .output i => some (.write i)
  | .halt => some .halt
  | .outside => none

def VirtualStep.decode : Option Instr → VirtualStep
  | some (.one i) => .data (.one i)
  | some (.add i j k) => .data (.binary .add i j k)
  | some (.sub i j k) => .data (.binary .sub i j k)
  | some (.mul i j k) => .data (.binary .mul i j k)
  | some (.udiv i j k) => .data (.binary .udiv i j k)
  | some (.umod i j k) => .data (.binary .umod i j k)
  | some (.band i j k) => .data (.binary .band i j k)
  | some (.bor i j k) => .data (.binary .bor i j k)
  | some (.bxor i j k) => .data (.binary .bxor i j k)
  | some (.shl i j k) => .data (.binary .shl i j k)
  | some (.shr i j k) => .data (.binary .shr i j k)
  | some (.load i j) => .data (.load i j)
  | some (.store i j) => .data (.store i j)
  | some (.bltz i l) => .branch i l
  | some (.jmp l) => .jump l
  | some (.coin i) => .coin i
  | some (.read i) => .input i
  | some (.write i) => .output i
  | some .halt => .halt
  | none => .outside

/-- The wrapper links one version for each of the two I/O modes. Input is supplied
in scratch register 1, so a synthetic read does not consume any external host input.
Suspension, a blocked read, and a stuck program use named continuation labels. -/
def VirtualStep.block (o : VirtualStep) (b pc : ℕ) (resume : ℕ → ℕ) (blocked stuck : ℕ)
    (ready expose : Bool) : BankProgram :=
  let next := BankInstr.core (.jmp (resume (pc+1)))
  match o with
  | .data inst => inst.block b ++ [next]
  | .branch i l => [.fetch b (.lit i) 0,.core (.bltz 0 (resume l)),next]
  | .jump l => [.core (.jmp (resume l))]
  | .coin i => [.core (.coin 0),.put b (.lit i) 0,next]
  | .input i => if ready then [.put b (.lit i) 1,next] else [.core (.jmp blocked)]
  | .output i => if expose then [.fetch b (.lit i) 0,.core (.write 0),next] else [next]
  | .halt | .outside => [.core (.jmp stuck)]

def VirtualStep.exit (o : VirtualStep) (ready : Bool) (resume : ℕ → ℕ) (blocked stuck pc' : ℕ) : ℕ :=
  match o with
  | .input _ => if ready then resume pc' else blocked
  | .halt | .outside => stuck
  | _ => resume pc'

def VirtualStep.isInput : VirtualStep → Bool
  | .input _ => true
  | _ => false

/-- A linked instruction implements the actual source transition at its width.
Chronological randomness is consulted only for a source coin, and can be coupled to
the virtual coin at its current cursor. Output may be forwarded or suppressed. -/
def BankSourceStepSpec : Prop :=
  (∀ raw : Option Instr, (VirtualStep.decode raw).original = raw) ∧
  ∀ (o : VirtualStep) (b pc entry : ℕ) (resume : ℕ → ℕ) (blocked stuck : ℕ) (ready expose : Bool)
    (L : BankProgram),
    (∀ i < (o.block b pc resume blocked stuck ready expose).length,
      L[entry+i]? = (o.block b pc resume blocked stuck ready expose)[i]?) →
    ∀ (w : ℕ) (ω η : ℕ → BitVec w) (c : BankConfig w) (R : Program) (s : Config w),
      c.cpu.pc = entry → s.pc = pc → R[s.pc]? = o.original →
      ready = !s.input.isEmpty → (∀ a, c.cells (b,a) = s.mem a) →
      (∀ i x xs, o = .input i → s.input = x::xs → c.cpu.mem 1 = BitVec.ofNat w x) →
      (∀ i, o = .coin i → ω c.cpu.coinPos = η s.coinPos) →
      let v := step R η s
      ∃ ticks : ℕ, 1 ≤ ticks ∧ ticks ≤ 5 ∧
        let d := bankRun L ω c ticks
        d.cpu.pc = o.exit ready resume blocked stuck v.pc ∧
        (∀ a, d.cells (b,a) = v.mem a) ∧ (∀ b' ≠ b, ∀ a, d.cells (b',a) = c.cells (b',a)) ∧
        (∀ a ≥ 2, d.cpu.mem a = c.cpu.mem a) ∧ d.cpu.input = c.cpu.input ∧
        d.cpu.output = c.cpu.output ++ (if expose then v.output.drop s.output.length else []) ∧
        d.cpu.coinPos = c.cpu.coinPos + (v.coinPos-s.coinPos) ∧
        v.input = (if o.isInput && ready then s.input.drop 1 else s.input) ∧
        ∀ t ≤ ticks, (bankRun L ω c t).cells.support.card ≤ c.cells.support.card+1

/-- Compile all source program counters consecutively, followed by a handler for
out-of-range counters. The emitted image contains real bank instructions. -/
def sourceImage (b : ℕ) (resume : ℕ → ℕ) (blocked stuck : ℕ) (ready expose : Bool) :
    ℕ → Program → BankProgram
  | _,[] => [.core (.jmp stuck)]
  | pc,op::rest => (VirtualStep.decode (some op)).block b pc resume blocked stuck ready expose ++
      sourceImage b resume blocked stuck ready expose (pc+1) rest

/-- Offset of a virtual location within the compiled image. Every out-of-range
counter resolves to the common final handler. -/
def sourceOffset (b : ℕ) (resume : ℕ → ℕ) (blocked stuck : ℕ) (ready expose : Bool) :
    ℕ → Program → ℕ → ℕ
  | _,_,0 => 0
  | _,[],_+1 => 0
  | pc,op::rest,i+1 => ((VirtualStep.decode (some op)).block b pc resume blocked stuck ready expose).length +
      sourceOffset b resume blocked stuck ready expose (pc+1) rest i

def BankSourceImageSpec : Prop :=
  ∀ (R : Program) (start b : ℕ) (resume : ℕ → ℕ) (blocked stuck : ℕ) (ready expose : Bool),
    let image := sourceImage b resume blocked stuck ready expose start R
    image.direct ∧ ∀ p,
      let block := (VirtualStep.decode R[p]?).block b (start+p) resume blocked stuck ready expose
      let off := sourceOffset b resume blocked stuck ready expose start R p
      off+block.length ≤ image.length ∧ ∀ i < block.length, image[off+i]? = block[i]?

end DynBrooks


