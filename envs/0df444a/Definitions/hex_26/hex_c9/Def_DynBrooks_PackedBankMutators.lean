-- Prove2me | Definitions.hex_26.hex_c9.Def_DynBrooks_PackedBankMutators
-- name    : DynBrooks_PackedBankMutators
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T15:42:56.823657+00:00
-- url     : https://prove2.me/theorems/26c97a01-87f7-5f7a-b602-8a49540f023f
-- title:
--   Packed-bank mutators with frame, static read operands, count and payload views
-- statement:
--   The implementation needs sparse put and pop plus a common memory invariant. The caller supplies fetch and count, using a straight-line binary compiler for natural literals and the odd-address directory fetch. The contract reserves even temporaries below 28, puts direct core registers at $32+2i$, and stores individual bank lengths immediately after those registers. It tracks the fixed linked slot size, a capacity constant, finite addressable literals, and both input-independent time and pointwise space bounds.
-- source:
--   Original two-mutator compiler interface for packed sparse-bank storage. P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf, Appendix A, pp. 56–57 (PDF pp. 58–59), proof of Lemma 3.4.

import Definitions.hex_11.hex_3c.Def_DynBrooks_PackedBankHandlers
import Definitions.hex_48.hex_ff.Def_DynBrooks_BankDirectory

namespace DynBrooks

open DynApproxIdx.Main

/-- Load the binary digits of a fixed natural number into a register initially
zero. Register zero contains one. The emitted word-RAM code doubles the prefix
and adds the next bit. Its length depends only on the source constant. -/
def packedLiteralDigits (dst n : ℕ) : Program :=
  if h : n=0 then [] else
    packedLiteralDigits dst (n/2) ++
    (if n%2=0 then [.add dst dst dst] else [.add dst dst dst,.add dst dst 0])
termination_by n
decreasing_by omega

def packedLiteral (dst n : ℕ) : Program :=
  [.sub dst dst dst,.one 0] ++ packedLiteralDigits dst n

def packedReadKey : BankKey → Program
  | .lit n => packedLiteral 6 n
  | .reg i => [.bor 6 (packedCoreReg i) (packedCoreReg i)]

/-- Direct register holding the population of bank b, beyond all source registers. -/
def packedCountReg (R b : ℕ) : ℕ := packedCoreReg (R+b)

def packedReadBody (base R : ℕ) : BankInstr → Program
  | .fetch b key dst => packedReadKey key ++ (packedLiteral 8 (payloadLane base b) ++ bankFetchBlock (packedCoreReg dst))
  | .count b dst => [.bor (packedCoreReg dst) (packedCountReg R b) (packedCountReg R b)]
  | _ => []

def isPackedRead : BankInstr → Prop
  | .fetch .. | .count .. => True
  | _ => False

def isPackedMutation : BankInstr → Prop
  | .put .. | .pop .. => True
  | _ => False

def packedReadOperands (w banks R : ℕ) : BankInstr → Prop
  | .fetch b key dst => b<banks ∧ dst<R ∧ (match key with | .lit n => n<2^w | .reg i => i<R)
  | .count b dst => b<banks ∧ dst<R
  | _ => True

/-- Exactly the independent scratch and translated direct registers which may be
changed arbitrarily without affecting the sparse storage invariant. -/
def packedWorkingReg (R a : ℕ) : Prop :=
  (a%2=0 ∧ a<28) ∨ ∃ i<R, a=packedCoreReg i

/-- Storage supplies the common payload and count interpretations and physical
mutators for put and pop. Fetch and count, their literal preparation, and the
source-linking jump are supplied by the generic compiled program. -/
structure PackedBankMutators (L : BankProgram) where
  span : ℕ
  registers : ℕ
  banks : ℕ
  base : ℕ
  E : ℕ
  w₀ : ℕ
  C : ℝ
  code : ℕ → BankInstr → Program
  valid : PackedMemPred
  width : 2 ≤ span
  factor : (span : ℝ) ≤ C
  regSpace : 32+2*registers ≤ 2*base
  bound : ∀ (pc : ℕ) (op : Instr), L[pc]?=some (.core op) → op.linkRegBound ≤ registers
  operands : ∀ (w pc : ℕ) (op : BankInstr), w₀ ≤ w → L[pc]?=some op → packedReadOperands w banks registers op
  positive : 0 < w₀
  readSize : ∀ (pc : ℕ) (op : BankInstr), L[pc]?=some op → isPackedRead op →
    (packedReadBody base registers op).length+1 ≤ span
  writeSize : ∀ (pc : ℕ) (op : BankInstr), L[pc]?=some op → isPackedMutation op → (code pc op).length ≤ span
  writeEntry : ∀ (pc : ℕ) (op : BankInstr), L[pc]?=some op → isPackedMutation op →
    0 < (code pc op).length ∧ ∀ a, (code pc op)[0]? ≠ some (.read a)
  zero : ∀ w, w₀ ≤ w → valid w 0 (fun _ => 0)
  preserve : ∀ {w} {cells : (ℕ × ℕ) →₀ BitVec w} {m m' : ℕ → BitVec w},
    w₀ ≤ w → valid w cells m → (∀ a, ¬packedWorkingReg registers a → m' a=m a) → valid w cells m'
  space : ∀ {w} {cells : (ℕ × ℕ) →₀ BitVec w} {s : Config w}, w₀ ≤ w →
    valid w cells s.mem → LeReal (usedCells s) (C*(1+cells.support.card))
  payload : ∀ {w} (b : BankConfig w) (s : Config w), w₀ ≤ w → valid w b.cells s.mem →
    BankPayloadView base banks s b.cells
  counts : ∀ {w} (b : BankConfig w) (s : Config w), w₀ ≤ w → valid w b.cells s.mem →
    ∀ k<banks, s.mem (packedCountReg registers k)=BitVec.ofNat w (bankKeys b k).card
  execute : ∀ {w} (ω : ℕ → BitVec w) (b : BankConfig w) (s : Config w) (op : BankInstr)
    (P : Program), w₀ ≤ w → L[b.cpu.pc]? = some op → isPackedMutation op →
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

end DynBrooks


