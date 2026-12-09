-- Prove2me | Definitions.hex_e2.hex_ad.Def_DynBrooks_RelocateBankRegisters
-- name    : DynBrooks_RelocateBankRegisters
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T15:12:23.210498+00:00
-- url     : https://prove2.me/theorems/e2ad2950-840d-51d7-964d-7cc52434d41b
-- title:
--   Relocation and register-state projection for direct sparse-bank fragments
-- statement:
--   A fixed offset is added to static core registers, including the registers holding dynamic bank keys. Immediate virtual keys and program labels stay fixed. A local linking condition allows the containing program to differ outside the current component's executed path.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf, Appendix A, pp. 56–57 (PDF pp. 58–59), proof of Lemma 3.4. Assembly linking and scratch-register separation for the multi-component word-RAM implementation.

import Definitions.hex_79.hex_02.Def_DynBrooks_SparseBankMachine

namespace DynBrooks

/-- Shift statically named core registers, preserving branch labels. Native
indirect accesses are excluded by directness; bank indirect keys read their
translated registers and continue to denote the original full word. -/
def Instr.offsetRegs (b : ℕ) : Instr → Instr
  | .one i => .one (b+i)
  | .add i j k => .add (b+i) (b+j) (b+k)
  | .sub i j k => .sub (b+i) (b+j) (b+k)
  | .mul i j k => .mul (b+i) (b+j) (b+k)
  | .udiv i j k => .udiv (b+i) (b+j) (b+k)
  | .umod i j k => .umod (b+i) (b+j) (b+k)
  | .band i j k => .band (b+i) (b+j) (b+k)
  | .bor i j k => .bor (b+i) (b+j) (b+k)
  | .bxor i j k => .bxor (b+i) (b+j) (b+k)
  | .shl i j k => .shl (b+i) (b+j) (b+k)
  | .shr i j k => .shr (b+i) (b+j) (b+k)
  | .load i j => .load (b+i) (b+j)
  | .store i j => .store (b+i) (b+j)
  | .bltz i loc => .bltz (b+i) loc
  | .jmp loc => .jmp loc
  | .coin i => .coin (b+i)
  | .read i => .read (b+i)
  | .write i => .write (b+i)
  | .halt => .halt

def BankKey.offsetRegs (b : ℕ) : BankKey → BankKey
  | .lit a => .lit a
  | .reg i => .reg (b+i)

def BankInstr.offsetRegs (b : ℕ) : BankInstr → BankInstr
  | .core i => .core (i.offsetRegs b)
  | .fetch j key i => .fetch j (key.offsetRegs b) (b+i)
  | .put j key i => .put j (key.offsetRegs b) (b+i)
  | .count j i => .count j (b+i)
  | .pop j => .pop j

def BankInstr.direct : BankInstr → Prop
  | .core (.load _ _) | .core (.store _ _) => False
  | _ => True

/-- The state projection needed by every direct banked block. The core write
history is bookkeeping and is never read by any instruction. -/
structure BankRegView {w : ℕ} (b : ℕ) (v h : BankConfig w) : Prop where
  pc : h.cpu.pc=v.cpu.pc
  regs : ∀ i, h.cpu.mem (b+i)=v.cpu.mem i
  cells : h.cells=v.cells
  input : h.cpu.input=v.cpu.input
  output : h.cpu.output=v.cpu.output
  coins : h.cpu.coinPos=v.cpu.coinPos

/-- This local linking rule only inspects the addresses actually executed by the
source fragment. Both programs may contain unrelated code at other locations. -/
def BankRegLinkSpec : Prop :=
  ∀ (L H : BankProgram) (b w : ℕ) (ω : ℕ → BitVec w) (c d : BankConfig w) (n : ℕ),
    BankRegView b c d →
    (∀ i<n, let pos := (bankRun L ω c i).cpu.pc
      (∀ op ∈ L[pos]?, op.direct) ∧ H[pos]? = (L[pos]?).map (BankInstr.offsetRegs b)) →
    ∀ i ≤ n, BankRegView b (bankRun L ω c i) (bankRun H ω d i) ∧
      ∀ a<b, (bankRun H ω d i).cpu.mem a=d.cpu.mem a

end DynBrooks


