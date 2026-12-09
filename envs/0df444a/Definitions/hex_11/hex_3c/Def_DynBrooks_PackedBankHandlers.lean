-- Prove2me | Definitions.hex_11.hex_3c.Def_DynBrooks_PackedBankHandlers
-- name    : DynBrooks_PackedBankHandlers
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T15:26:03.445628+00:00
-- url     : https://prove2.me/theorems/113cf0d4-281c-5442-840b-fd70c153485d
-- title:
--   Four primitive storage handlers for a finite fixed-slot word-RAM linker
-- statement:
--   Use one fixed physical instruction slot per source program counter and reserve the finite even interval $32+2i$ for source core registers. The linker handles all direct source instructions plus native jumps, blocking reads, coins, and output. It requires width-independent raw code and a common physical memory invariant for exactly the four remaining bank operations. The handler interface states the cap trap, input/output frame, first exit, and per-prefix limits $C(1+\lceil\log_2(z+2)\rceil)^2$ ticks and $C(1+z)$ cells, where $z$ is the larger adjacent source population.
-- source:
--   Original linker and storage-handler interface for the banked word-RAM lowering. P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf, Appendix A, pp. 56–57 (PDF pp. 58–59), proof of Lemma 3.4.

import Definitions.hex_ac.hex_8a.Def_DynBrooks_BankStepEncoding

namespace DynBrooks

open DynApproxIdx.Main

/-- The direct source registers occupy a fixed initial interval of the even addresses.
The remaining even fields and all odd directory keys are available to the packed banks. -/
def packedCoreReg (i : ℕ) : ℕ := 32+2*i

/-- A bound for the statically named registers of an ordinary instruction. -/
def Instr.linkRegBound : Instr → ℕ
  | .one i | .coin i | .read i | .write i | .bltz i _ => i+1
  | .load i j | .store i j => max i j+1
  | .add i j k | .sub i j k | .mul i j k | .udiv i j k | .umod i j k
  | .band i j k | .bor i j k | .bxor i j k | .shl i j k | .shr i j k => max i (max j k)+1
  | .jmp _ | .halt => 0

/-- Translate registers into the even prefix and branch labels into fixed-size code slots. -/
def Instr.linkPacked (span : ℕ) : Instr → Instr
  | .one i => .one (packedCoreReg i)
  | .add i j k => .add (packedCoreReg i) (packedCoreReg j) (packedCoreReg k)
  | .sub i j k => .sub (packedCoreReg i) (packedCoreReg j) (packedCoreReg k)
  | .mul i j k => .mul (packedCoreReg i) (packedCoreReg j) (packedCoreReg k)
  | .udiv i j k => .udiv (packedCoreReg i) (packedCoreReg j) (packedCoreReg k)
  | .umod i j k => .umod (packedCoreReg i) (packedCoreReg j) (packedCoreReg k)
  | .band i j k => .band (packedCoreReg i) (packedCoreReg j) (packedCoreReg k)
  | .bor i j k => .bor (packedCoreReg i) (packedCoreReg j) (packedCoreReg k)
  | .bxor i j k => .bxor (packedCoreReg i) (packedCoreReg j) (packedCoreReg k)
  | .shl i j k => .shl (packedCoreReg i) (packedCoreReg j) (packedCoreReg k)
  | .shr i j k => .shr (packedCoreReg i) (packedCoreReg j) (packedCoreReg k)
  | .load i j => .load (packedCoreReg i) (packedCoreReg j)
  | .store i j => .store (packedCoreReg i) (packedCoreReg j)
  | .bltz i loc => .bltz (packedCoreReg i) (span*loc)
  | .jmp loc => .jmp (span*loc)
  | .coin i => .coin (packedCoreReg i)
  | .read i => .read (packedCoreReg i)
  | .write i => .write (packedCoreReg i)
  | .halt => .halt

def isPackedBankOp : BankInstr → Prop
  | .core _ => False
  | _ => True

/-- A memory invariant for packed bank data, apart from the finite direct registers. -/
abbrev PackedMemPred := (w : ℕ) → ((ℕ × ℕ) →₀ BitVec w) → (ℕ → BitVec w) → Prop

structure PackedRegData {w : ℕ} (R : ℕ) (valid : PackedMemPred) (b : BankConfig w)
    (s : Config w) : Prop where
  regs : ∀ i<R, s.mem (packedCoreReg i) = b.cpu.mem i
  cells : valid w b.cells s.mem
  input : s.input = b.cpu.input
  output : s.output = b.cpu.output
  coins : s.coinPos = b.cpu.coinPos

/-- The handler is embedded in an arbitrary surrounding word program at this address. -/
def PackedCodeAt (P : Program) (start : ℕ) (code : Program) : Prop :=
  ∀ offset<code.length, P[start+offset]?=code[offset]?

/-- A certificate for only the four sparse bank primitives. The common finite linker supplies
all other source instructions, native jumps, blocking reads, stuttering at undefined labels,
and the complete step encoding. Handler code has one fixed size bound independent of width.
A capacity failure may trap inside the block. -/
structure PackedBankHandlers (L : BankProgram) where
  span : ℕ
  registers : ℕ
  E : ℕ
  w₀ : ℕ
  C : ℝ
  code : ℕ → BankInstr → Program
  valid : PackedMemPred
  width : 2 ≤ span
  factor : 2 ≤ C
  bound : ∀ (pc : ℕ) (op : Instr), L[pc]?=some (.core op) → op.linkRegBound ≤ registers
  size : ∀ (pc : ℕ) (op : BankInstr), L[pc]?=some op → isPackedBankOp op → (code pc op).length ≤ span
  entry : ∀ (pc : ℕ) (op : BankInstr), L[pc]?=some op → isPackedBankOp op →
    0 < (code pc op).length ∧ ∀ a, (code pc op)[0]? ≠ some (.read a)
  zero : ∀ w, w₀ ≤ w → valid w 0 (fun _ => 0)
  preserve : ∀ {w} {cells : (ℕ × ℕ) →₀ BitVec w} {mem : ℕ → BitVec w}, w₀ ≤ w →
    valid w cells mem → ∀ i<registers, ∀ v, valid w cells (Function.update mem (packedCoreReg i) v)
  space : ∀ {w} {cells : (ℕ × ℕ) →₀ BitVec w} {s : Config w}, w₀ ≤ w →
    valid w cells s.mem → LeReal (usedCells s) (C*(1+cells.support.card))
  execute : ∀ {w} (ω : ℕ → BitVec w) (b : BankConfig w) (s : Config w) (op : BankInstr)
    (P : Program), w₀ ≤ w → L[b.cpu.pc]? = some op → isPackedBankOp op →
    s.pc = span*b.cpu.pc → PackedRegData registers valid b s →
    PackedCodeAt P s.pc (code b.cpu.pc op) →
    let b' := bankStep L ω b
    let j := b.cells.support.card
    let j' := b'.cells.support.card
    let cap := bankFits E w j ∧ bankFits E w j'
    ((∀ n, ¬ IsCompleted P (run P ω s n)) ∧ ¬cap) ∨
    ∃ t : ℕ, 0 < t ∧
      (run P ω s t).pc = span*b'.cpu.pc ∧ PackedRegData registers valid b' (run P ω s t) ∧
      (∀ u < t, ¬IsCompleted P (run P ω s u)) ∧
      (cap → (t : ℝ) ≤ C*((Nat.clog 2 (max j j'+2) : ℝ)+1)^2 ∧
        ∀ u ≤ t, LeReal (usedCells (run P ω s u)) (C*(1+max j j')))

/-- Two instructions suffice for every direct native operation. In particular a blocking
read is the first physical instruction in its slot. -/
def packedLinkChunk (span : ℕ) (code : ℕ → BankInstr → Program) (pc : ℕ) : BankInstr → Program
  | .core op => [op.linkPacked span, .jmp (span*(pc+1))]
  | op => code pc op

def packedLinkFrom (span : ℕ) (code : ℕ → BankInstr → Program) (pc : ℕ) : BankProgram → Program
  | [] => []
  | op :: more =>
    let block := packedLinkChunk span code pc op
    (block ++ List.replicate (span-block.length) Instr.halt) ++ packedLinkFrom span code (pc+1) more

/-- The public linker compiles the complete control-flow graph to this one ordinary
width-independent RAM program. -/
def linkPackedBanks {L : BankProgram} (H : PackedBankHandlers L) : Program :=
  packedLinkFrom H.span H.code 0 L

end DynBrooks


