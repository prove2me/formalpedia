-- Prove2me | Definitions.hex_9a.hex_3c.Def_DynApproxIdx_Main_BankReplayIngress
-- name    : DynApproxIdx_Main_BankReplayIngress
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T15:21:00.323877+00:00
-- url     : https://prove2.me/theorems/9a3c3568-4127-5d94-82ee-1a7de0d4e418
-- title:
--   Native operation-header parsing and query streaming
-- statement:
--   Thirteen native instructions classify each external operation and collect its constant-size header. Five instructions guard and forward one pending query character to the virtual source input register when required. An empty virtual input returns control to the scheduler without blocking physical host input.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf, Appendix A, pp. 56–57 (PDF pp. 58–59), proof of Lemma 3.4. Streaming externally supplied query patterns in the phase-rebuilding machine.

import Definitions.hex_3e.hex_88.Def_DynApproxIdx_Main_OnlineReplayController
import Definitions.hex_79.hex_02.Def_DynBrooks_SparseBankMachine

namespace DynApproxIdx.Main
open DynBrooks

/-- Read the external header and distinguish an insertion, deletion and query.
The two header words persist in registers 16 and 17. Register 18 holds the
edit letter, register 3 tracks the updated length, 4 and 5 hold one and zero.
A query keeps its entire pattern on the host's read-only input stream. -/
def replayIngress (entry edit query : ℕ) : BankProgram :=
  [.core (.read 16),.core (.read 17),.core (.sub 19 16 4),.core (.bltz 19 (entry+7)),
   .core (.sub 19 19 4),.core (.bltz 19 (entry+10)),.core (.jmp query),
   .core (.read 18),.core (.add 3 3 4),.core (.jmp edit),
   .core (.add 18 5 5),.core (.sub 3 3 4),.core (.jmp edit)]

/-- Guard an actual host read with the number of unforwarded pattern characters.
A virtual empty read returns control to the scheduler without blocking the host.
The supplied character goes to scratch 1 of the verified source-step microcode. -/
def replayPayload (_entry supplied empty : ℕ) : BankProgram :=
  [.core (.sub 19 20 4),.core (.bltz 19 empty),.core (.read 1),
   .core (.add 20 19 5),.core (.jmp supplied)]

def IngressParsed {w : ℕ} (st : BankConfig w) (o : Op) (edit query : ℕ) : Prop :=
  match o with
  | .ins i x => st.cpu.pc=edit ∧ st.cpu.input=[] ∧ st.cpu.mem 16=0 ∧
      st.cpu.mem 17=BitVec.ofNat w i ∧ st.cpu.mem 18=BitVec.ofNat w x
  | .del i => st.cpu.pc=edit ∧ st.cpu.input=[] ∧ st.cpu.mem 16=1 ∧
      st.cpu.mem 17=BitVec.ofNat w i ∧ st.cpu.mem 18=0
  | .qry κ P => st.cpu.pc=query ∧ st.cpu.input=P ∧
      st.cpu.mem 16=BitVec.ofNat w (2+κ.code) ∧ st.cpu.mem 17=BitVec.ofNat w P.length

/-- Both blocks have a constant instruction cost, leave all bank storage and
output streams untouched, and never reach a premature input boundary. -/
def ReplayIngressSpec : Prop :=
  (∀ (L : BankProgram) (entry edit query : ℕ),
    (∀ i < 13, L[entry+i]?=(replayIngress entry edit query)[i]?) →
    ∀ (w : ℕ) (ω : ℕ → BitVec w) (c : BankConfig w) (n : ℕ) (o : Op),
      c.cpu.pc=entry → c.cpu.input=o.words → c.cpu.mem 3=BitVec.ofNat w n →
      c.cpu.mem 4=1 → c.cpu.mem 5=0 → 6<2^(w-1) →
      (∀ i, o=.del i → i<n) →
      ∃ t, t≤9 ∧ let d:=bankRun L ω c t;
        IngressParsed d o edit query ∧ d.cpu.mem 3=BitVec.ofNat w (TextScan.nextLength n o) ∧
        (∀ i, i≠3 → (i < 16 ∨ 19 < i) → d.cpu.mem i=c.cpu.mem i) ∧
        (∀ a≤t, let z:=bankRun L ω c a;
          z.cells=c.cells ∧ z.cpu.output=c.cpu.output ∧ z.cpu.coinPos=c.cpu.coinPos) ∧
        ∀ a<t, ¬ BankCompleted L (bankRun L ω c a)) ∧
  (∀ (L : BankProgram) (entry supplied empty : ℕ),
    (∀ i < 5, L[entry+i]?=(replayPayload entry supplied empty)[i]?) →
    ∀ (w : ℕ) (ω : ℕ → BitVec w) (c : BankConfig w), c.cpu.pc=entry →
      c.cpu.mem 20=BitVec.ofNat w c.cpu.input.length → c.cpu.mem 4=1 → c.cpu.mem 5=0 →
      c.cpu.input.length+1<2^(w-1) →
      ∃ t, t≤5 ∧ let d:=bankRun L ω c t;
        (match c.cpu.input with
          | [] => d.cpu.pc=empty ∧ d.cpu.input=[]
          | x::xs => d.cpu.pc=supplied ∧ d.cpu.input=xs ∧ d.cpu.mem 1=BitVec.ofNat w x) ∧
        d.cpu.mem 20=BitVec.ofNat w d.cpu.input.length ∧
        (∀ i, i≠1 → i≠19 → i≠20 → d.cpu.mem i=c.cpu.mem i) ∧
        (∀ a≤t, let z:=bankRun L ω c a;
          z.cells=c.cells ∧ z.cpu.output=c.cpu.output ∧ z.cpu.coinPos=c.cpu.coinPos) ∧
        ∀ a<t, ¬ BankCompleted L (bankRun L ω c a))

end DynApproxIdx.Main


