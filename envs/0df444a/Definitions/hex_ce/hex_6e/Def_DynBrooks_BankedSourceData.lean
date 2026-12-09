-- Prove2me | Definitions.hex_ce.hex_6e.Def_DynBrooks_BankedSourceData
-- name    : DynBrooks_BankedSourceData
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T13:42:01.247366+00:00
-- url     : https://prove2.me/theorems/ce6eb11f-0a91-50f2-b1d4-5c483c9d9431
-- title:
--   Banked macros for all source word-RAM data instructions
-- statement:
--   Explicit short instruction sequences simulate source constants, all binary word operations and indirect loads and stores in one of the virtual banks. A linked-block specification compares the executed macro with an actual original-machine step and bounds its scratch registers, bank changes, external streams and intermediate support.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf, Appendix A, pp. 56–57 (PDF pp. 58–59), proof of Lemma 3.4. Formal RAM implementation for the simultaneously simulated instances in Appendix A.

import Definitions.hex_79.hex_02.Def_DynBrooks_SparseBankMachine

namespace DynBrooks

/-- Binary data instructions of the fixed-width source word RAM. -/
inductive BankALU where
  | add | sub | mul | udiv | umod | band | bor | bxor | shl | shr
  deriving DecidableEq

def BankALU.code (op : BankALU) (i j k : ℕ) : Instr :=
  match op with
  | .add => .add i j k | .sub => .sub i j k | .mul => .mul i j k
  | .udiv => .udiv i j k | .umod => .umod i j k | .band => .band i j k
  | .bor => .bor i j k | .bxor => .bxor i j k | .shl => .shl i j k | .shr => .shr i j k

def BankALU.eval {w : ℕ} (op : BankALU) (x y : BitVec w) : BitVec w :=
  match op with
  | .add => x+y | .sub => x-y | .mul => x*y | .udiv => BitVec.udiv x y | .umod => BitVec.umod x y
  | .band => x &&& y | .bor => x ||| y | .bxor => x ^^^ y
  | .shl => x <<< y.toNat | .shr => x >>> y.toNat

/-- All source instructions that update memory without an input, output, coin, or branch. -/
inductive BankDataOp where
  | one (i : ℕ)
  | binary (op : BankALU) (i j k : ℕ)
  | load (i j : ℕ)
  | store (i j : ℕ)
  deriving DecidableEq

def BankDataOp.source : BankDataOp → Instr
  | .one i => .one i
  | .binary op i j k => op.code i j k
  | .load i j => .load i j
  | .store i j => .store i j

/-- Bank 0 and register 0 are separate. Registers 0 and 1 are temporary
word registers of the banked machine, independent of all virtual source addresses. -/
def BankDataOp.block (b : ℕ) : BankDataOp → BankProgram
  | .one i => [.core (.one 0), .put b (.lit i) 0]
  | .binary op i j k =>
    [.fetch b (.lit j) 0, .fetch b (.lit k) 1, .core (op.code 0 0 1), .put b (.lit i) 0]
  | .load i j =>
    [.fetch b (.lit j) 0, .fetch b (.reg 0) 0, .put b (.lit i) 0]
  | .store i j =>
    [.fetch b (.lit i) 0, .fetch b (.lit j) 1, .put b (.reg 0) 1]

/-- At every width, the linked block implements the actual source memory transition,
preserves every other bank and all external streams, and uses at most two scratch registers. -/
def BankDataBlockSpec : Prop :=
  ∀ (o : BankDataOp) (b : ℕ) (L : BankProgram) (entry : ℕ),
    (∀ i < (o.block b).length, L[entry+i]? = (o.block b)[i]?) →
    ∀ (w : ℕ) (ω η : ℕ → BitVec w) (c : BankConfig w) (R : Program) (s : Config w),
      c.cpu.pc = entry → R[s.pc]? = some o.source → (∀ a, c.cells (b,a) = s.mem a) →
      let d := bankRun L ω c (o.block b).length
      let v := step R η s
      (o.block b).length ≤ 4 ∧ v.pc = s.pc+1 ∧ d.cpu.pc = entry+(o.block b).length ∧
        (∀ a, d.cells (b,a) = v.mem a) ∧ (∀ b' ≠ b, ∀ a, d.cells (b',a) = c.cells (b',a)) ∧
        (∀ a ≥ 2, d.cpu.mem a = c.cpu.mem a) ∧
        d.cpu.input = c.cpu.input ∧ d.cpu.output = c.cpu.output ∧ d.cpu.coinPos = c.cpu.coinPos ∧
        ∀ t ≤ (o.block b).length, (bankRun L ω c t).cells.support.card ≤ c.cells.support.card+1

end DynBrooks


