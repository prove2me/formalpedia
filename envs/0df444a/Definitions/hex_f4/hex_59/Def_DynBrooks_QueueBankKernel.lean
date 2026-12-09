-- Prove2me | Definitions.hex_f4.hex_59.Def_DynBrooks_QueueBankKernel
-- name    : DynBrooks_QueueBankKernel
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T14:15:52.24101+00:00
-- url     : https://prove2.me/theorems/f4595038-1e3f-5770-89f0-e41564c369b5
-- title:
--   A three-bank FIFO for word-coded edit records
-- statement:
--   Two direct linked RAM blocks append and remove three-word edit records. A representation invariant states exact head and tail registers, the words of every occupied slot and the zeros outside the live interval. The specification includes exact state changes and a bound at every instruction.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf, Appendix A, pp. 56–57 (PDF pp. 58–59), proof of Lemma 3.4. Actual sparse-bank RAM implementation of the edit FIFO used in Appendix A.

import Definitions.hex_79.hex_02.Def_DynBrooks_SparseBankMachine

namespace DynBrooks

/-- The three words of an external edit record: operation tag, position, and
the letter for an insertion (zero for a deletion). -/
structure QueueSlot (w : ℕ) where
  tag : BitVec w
  pos : BitVec w
  letter : BitVec w
  deriving DecidableEq

instance {w : ℕ} : Inhabited (QueueSlot w) := ⟨⟨0,0,0⟩⟩

def queueRead {w : ℕ} (f : (ℕ × ℕ) →₀ BitVec w) (b a : ℕ) : QueueSlot w :=
  ⟨f (b,a), f (b+1,a), f (b+2,a)⟩

noncomputable def queueWrite {w : ℕ} (f : (ℕ × ℕ) →₀ BitVec w) (b a : ℕ)
    (x : QueueSlot w) : (ℕ × ℕ) →₀ BitVec w :=
  ((f.update (b,a) x.tag).update (b+1,a) x.pos).update (b+2,a) x.letter

/-- Every slot outside the live interval is physically zero. Head is held in
core register 0, tail in 1, unity in 2 and zero in 3. Registers 4..6 transfer
the record. Storage in other banks is arbitrary. -/
def QueuePhysical {w : ℕ} (c : BankConfig w) (b head : ℕ) (jobs : List (QueueSlot w)) : Prop :=
  c.cpu.mem 0 = BitVec.ofNat w head ∧ c.cpu.mem 1 = BitVec.ofNat w (head+jobs.length) ∧
  c.cpu.mem 2 = 1 ∧ c.cpu.mem 3 = 0 ∧
  ∀ a, queueRead c.cells b a = if head ≤ a then (jobs[a-head]?).getD default else default

def queuePayload {w : ℕ} (c : BankConfig w) : QueueSlot w := ⟨c.cpu.mem 4,c.cpu.mem 5,c.cpu.mem 6⟩

/-- Append one record, then advance the tail. -/
def queuePush (b : ℕ) : BankProgram :=
  [.put b (.reg 1) 4,.put (b+1) (.reg 1) 5,.put (b+2) (.reg 1) 6,.core (.add 1 1 2)]

/-- Return the first record, clear its three words, then advance the head. -/
def queuePop (b : ℕ) : BankProgram :=
  [.fetch b (.reg 0) 4,.fetch (b+1) (.reg 0) 5,.fetch (b+2) (.reg 0) 6,
   .put b (.reg 0) 3,.put (b+1) (.reg 0) 3,.put (b+2) (.reg 0) 3,.core (.add 0 0 2)]

def QueueFrame {w : ℕ} (c d : BankConfig w) (entry ticks : ℕ) : Prop :=
  d.cpu.pc = entry+ticks ∧ d.cpu.input = c.cpu.input ∧ d.cpu.output = c.cpu.output ∧
  d.cpu.coinPos = c.cpu.coinPos ∧ ∀ a ≥ 7, d.cpu.mem a = c.cpu.mem a

/-- Linked append and removal blocks implement FIFO at all full-width
addresses below the first wrap. Every unrelated bank cell is framed by the
exact update equation, and every intermediate support is charged. -/
def QueueBankKernelSpec : Prop :=
  ∀ (L : BankProgram) (entry b w : ℕ) (ω : ℕ → BitVec w) (c : BankConfig w) (head : ℕ),
    c.cpu.pc = entry →
    (∀ jobs : List (QueueSlot w), QueuePhysical c b head jobs → head+jobs.length+1<2^w →
      (∀ i < (queuePush b).length, L[entry+i]? = (queuePush b)[i]?) →
      let d := bankRun L ω c 4
      QueuePhysical d b head (jobs++[queuePayload c]) ∧ d.cells =
        queueWrite c.cells b (head+jobs.length) (queuePayload c) ∧
      QueueFrame c d entry 4 ∧ ∀ i≤4, (bankRun L ω c i).cells.support.card ≤ c.cells.support.card+3) ∧
    (∀ (x : QueueSlot w) (xs : List (QueueSlot w)), QueuePhysical c b head (x::xs) →
      head+xs.length+1<2^w → (∀ i < (queuePop b).length, L[entry+i]? = (queuePop b)[i]?) →
      let d := bankRun L ω c 7
      QueuePhysical d b (head+1) xs ∧ queuePayload d = x ∧ d.cells =
        queueWrite c.cells b head default ∧ QueueFrame c d entry 7 ∧
      ∀ i≤7, (bankRun L ω c i).cells.support.card ≤ c.cells.support.card)

end DynBrooks


