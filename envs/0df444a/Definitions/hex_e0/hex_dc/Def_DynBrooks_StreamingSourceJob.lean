-- Prove2me | Definitions.hex_e0.hex_dc.Def_DynBrooks_StreamingSourceJob
-- name    : DynBrooks_StreamingSourceJob
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T15:41:24.508149+00:00
-- url     : https://prove2.me/theorems/e0dc180a-8943-57e5-9794-3070d9c8aa8e
-- title:
--   A complete streaming source-job assembly image and its all-prefix resource semantics
-- statement:
--   Two relocatable native coroutine images share one persistent source program-counter file. A guarded prefetch, three-word header and consumed-word return implement both fixed edits and arbitrary-length externally streamed patterns. The associated execution predicate measures all prefixes by the actual nonzero source memory plus the remaining banks.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf, Appendix A, pp. 56–57 (PDF pp. 58–59), proof of Lemma 3.4. Per-job physical execution of both copies in Appendix A.

import Definitions.hex_4d.hex_b2.Def_DynBrooks_BankedSourceCoroutine
import Definitions.hex_9a.hex_3c.Def_DynApproxIdx_Main_BankReplayIngress

namespace DynBrooks

/-- Two source images share their one-hot PC file. The job header uses three
word registers (16–18), and consumes the raw host payload only when needed. -/
structure JobLayout where
  entry : ℕ
  base : ℕ
  bank : ℕ
  advanced : ℕ
  consumed : ℕ
  blocked : ℕ
  stuck : ℕ
  expose : Bool

def JobLayout.image (θ : JobLayout) (size : ℕ) (ready : Bool) : CoroutineLayout :=
  ⟨θ.entry+16+(if ready then size+1+16*size else 0),θ.base,θ.bank,
    θ.advanced,θ.entry+12,θ.blocked,θ.stuck,ready,θ.expose⟩

def JobLayout.pre (θ : JobLayout) (size : ℕ) : BankProgram :=
  [.core (.sub 19 21 4),.core (.bltz 19 (θ.entry+4)),.core (.add 1 16 5),.core (.jmp (θ.image size true).entry)] ++
  DynApproxIdx.Main.replayPayload (θ.entry+4) (θ.entry+9) (θ.image size false).entry ++
  [.core (.add 16 1 5),.core (.add 21 4 5),.core (.jmp (θ.image size true).entry),
   .core (.add 16 17 5),.core (.add 17 18 5),.core (.sub 21 21 4),.core (.jmp θ.consumed)]

def JobLayout.code (θ : JobLayout) (R : Program) : BankProgram :=
  θ.pre R.length ++ (θ.image R.length false).code R ++ (θ.image R.length true).code R

/-- Pending virtual words split into a constant-size staged header and the
unread external input. Only their word-size encodings need to be held in RAM. -/
def JobInput {w : ℕ} (c : BankConfig w) (s : Config w) (header : List ℕ) : Prop :=
  header.length ≤ 3 ∧ c.cpu.mem 21=BitVec.ofNat w header.length ∧
  c.cpu.mem 20=BitVec.ofNat w c.cpu.input.length ∧
  (∀ i < header.length, c.cpu.mem (16+i)=BitVec.ofNat w (header[i]?.getD 0)) ∧
  s.input=header++c.cpu.input

def JobLayout.exit (θ : JobLayout) (input : List ℕ) : VirtualStep → ℕ
  | .input _ => if input.isEmpty then θ.blocked else θ.consumed
  | .halt | .outside => θ.stuck
  | _ => θ.advanced

/-- One complete invocation of the assembled source-job image, including a
guarded input prefetch and the conditional removal of a consumed word. -/
def StreamingJobStepSpec : Prop :=
  ∀ (θ : JobLayout) (R : Program), (θ.code R).direct ∧
    ∀ (L : BankProgram), (∀ i < (θ.code R).length, L[θ.entry+i]?=(θ.code R)[i]?) →
    ∀ (w : ℕ) (ω η : ℕ → BitVec w) (c : BankConfig w) (s : Config w) (header : List ℕ),
    22 ≤ θ.base → 5 < 2^(w-1) → c.cpu.input.length+1 < 2^(w-1) →
    c.cpu.pc=θ.entry → c.cpu.mem 4=1 → c.cpu.mem 5=0 →
    SourcePCMarks c θ.base R.length s.pc → JobInput c s header →
    (∀ a, c.cells (θ.bank,a)=s.mem a) →
    (∀ i, R[s.pc]?=some (.coin i) → ω c.cpu.coinPos=η s.coinPos) →
    let v:=step R η s;
    ∃ t, 1 ≤ t ∧ t ≤ R.length+25 ∧ let d:=bankRun L ω c t;
      d.cpu.pc=θ.exit s.input (VirtualStep.decode R[s.pc]?) ∧ SourcePCMarks d θ.base R.length v.pc ∧
      (∃ h, JobInput d v h) ∧ d.cpu.input.length ≤ c.cpu.input.length ∧
      (∀ a,d.cells (θ.bank,a)=v.mem a) ∧ (∀ b≠θ.bank, ∀ a,d.cells (b,a)=c.cells (b,a)) ∧
      (∀ i, 2 ≤ i → (i < 16 ∨ 22 ≤ i) → (i < θ.base ∨ θ.base+R.length ≤ i) → d.cpu.mem i=c.cpu.mem i) ∧
      d.cpu.output=c.cpu.output++(if θ.expose then v.output.drop s.output.length else []) ∧
      d.cpu.coinPos=c.cpu.coinPos+(v.coinPos-s.coinPos) ∧
      ∀ a ≤ t, (bankRun L ω c a).cells.support.card ≤ c.cells.support.card+1

/-- A source instruction which makes progress before its next operation boundary. -/
def jobRunning {w : ℕ} (R : Program) (s : Config w) : Prop :=
  match R[s.pc]? with
  | none | some .halt => False
  | some (.read _) => s.input ≠ []
  | _ => True

def otherBankCells {w : ℕ} (c : BankConfig w) (b : ℕ) :=
  (c.cells.support.filter fun x => x.1 ≠ b).card

/-- Run as many source steps as requested, optionally detecting the final source
input boundary. Time is linear in executed source instructions, and each banked
space prefix is charged to the live support of one actual source configuration. -/
def StreamingJobRunSpec : Prop :=
  ∀ (θ : JobLayout) (R : Program) (L : BankProgram),
    (∀ i < (θ.code R).length, L[θ.entry+i]?=(θ.code R)[i]?) →
    θ.advanced=θ.entry → θ.consumed=θ.entry →
    ∀ (w : ℕ) (ω η : ℕ → BitVec w) (c : BankConfig w) (s : Config w) (header : List ℕ),
    22 ≤ θ.base → 5 < 2^(w-1) → c.cpu.input.length+1 < 2^(w-1) →
    c.cpu.pc=θ.entry → c.cpu.mem 4=1 → c.cpu.mem 5=0 → SourcePCMarks c θ.base R.length s.pc →
    JobInput c s header → (∀ a, c.cells (θ.bank,a)=s.mem a) →
    ∀ (n : ℕ) (finish : Bool), (∀ i < n, jobRunning R (run R η s i)) →
    (finish=true → IsCompleted R (run R η s n)) →
    (∀ i < n, ∀ z, R[(run R η s i).pc]?=some (.coin z) →
      ω (c.cpu.coinPos+((run R η s i).coinPos-s.coinPos))=η (run R η s i).coinPos) →
    let v:=run R η s n;
    ∃ t, n ≤ t ∧ t ≤ (n+(if finish then 1 else 0))*(R.length+25) ∧ let d:=bankRun L ω c t;
      d.cpu.pc=(if finish then θ.blocked else θ.entry) ∧ SourcePCMarks d θ.base R.length v.pc ∧
      (∃ h, JobInput d v h) ∧ d.cpu.input.length ≤ c.cpu.input.length ∧
      (∀ a, d.cells (θ.bank,a)=v.mem a) ∧ (∀ b≠θ.bank, ∀ a, d.cells (b,a)=c.cells (b,a)) ∧
      (∀ i, 2 ≤ i → (i < 16 ∨ 22 ≤ i) → (i < θ.base ∨ θ.base+R.length ≤ i) → d.cpu.mem i=c.cpu.mem i) ∧
      d.cpu.output=c.cpu.output++(if θ.expose then v.output.drop s.output.length else []) ∧
      d.cpu.coinPos=c.cpu.coinPos+(v.coinPos-s.coinPos) ∧
      ∀ a ≤ t, ∃ i ≤ n, ((bankRun L ω c a).cells.support.card : ℕ∞) ≤
        (otherBankCells c θ.bank : ℕ∞)+DynApproxIdx.Main.usedCells (run R η s i)+1

end DynBrooks


