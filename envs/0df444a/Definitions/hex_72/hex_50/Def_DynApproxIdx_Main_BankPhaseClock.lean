-- Prove2me | Definitions.hex_72.hex_50.Def_DynApproxIdx_Main_BankPhaseClock
-- name    : DynApproxIdx_Main_BankPhaseClock
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T15:06:37.717076+00:00
-- url     : https://prove2.me/theorems/72504aca-569f-5bb9-adc1-eae566d88446
-- title:
--   Native phase age, service quota and three-role switching
-- statement:
--   A finite direct block advances the local phase clock, determines whether background replay has started, and rotates three bank IDs at a phase boundary. A switch computes the next fixed scale and phase length. No absolute phase number is encoded in memory.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf, Appendix A, pp. 56–57 (PDF pp. 58–59), proof of Lemma 3.4. Appendix A: start of background service, phase boundaries, and source instance rotation.

import Definitions.hex_3e.hex_88.Def_DynApproxIdx_Main_OnlineReplayController
import Definitions.hex_79.hex_02.Def_DynBrooks_SparseBankMachine

namespace DynApproxIdx.Main

open DynBrooks

/-- Advance one operation. Register 8 receives its background job quota. A
normal operation exits at normal; at a switch, the three bank IDs rotate,
the age resets, and the next phase scale and length are computed before
exiting at switched. This block does not consult the number of earlier phases. -/
def phaseClockCode (entry normal switched : ℕ) : BankProgram :=
  [.core (.add 0 0 4),.core (.add 7 0 0),.core (.sub 7 7 1),.core (.add 8 5 5),
   .core (.bltz 7 (entry+6)),.core (.add 8 6 5),.core (.sub 7 0 1),.core (.bltz 7 normal),
   .core (.add 12 9 5),.core (.add 9 10 5),.core (.add 10 11 5),.core (.add 11 12 5),
   .core (.add 0 5 5),.core (.add 15 2 5),.core (.sub 7 3 2),.core (.bltz 7 (entry+17)),
   .core (.add 15 3 5),.core (.add 1 15 13),.core (.udiv 1 1 14),.core (.jmp switched)]

def PhaseClockHeader {w : ℕ} (c : BankConfig w) (s : ReplayController) : Prop :=
  c.cpu.mem 0 = BitVec.ofNat w s.age ∧
  c.cpu.mem 1 = BitVec.ofNat w (phaseLength s.baseSize) ∧
  c.cpu.mem 9 = BitVec.ofNat w s.roles.live.val ∧
  c.cpu.mem 10 = BitVec.ofNat w s.roles.background.val ∧
  c.cpu.mem 11 = BitVec.ofNat w s.roles.retired.val ∧
  c.cpu.mem 15 = BitVec.ofNat w s.baseSize

/-- A constant-size native clock step refines the online phase controller,
including both background service and an instantaneous rotation of the bank IDs.
The caller supplies the new text length in register 3 after parsing its operation. -/
def PhaseClockSpec : Prop :=
  ∀ (L : BankProgram) (entry normal switched : ℕ),
    (∀ i < 20, L[entry+i]? = (phaseClockCode entry normal switched)[i]?) →
    ∀ (w : ℕ) (ω : ℕ → BitVec w) (c : BankConfig w) (s : ReplayController)
      (k cap : ℕ) (o : Op),
    c.cpu.pc = entry → PhaseClockHeader c s →
    c.cpu.mem 2 = BitVec.ofNat w (2^k) →
    c.cpu.mem 3 = BitVec.ofNat w (TextScan.nextLength s.textLength o) →
    c.cpu.mem 4 = 1 → c.cpu.mem 5 = 0 → c.cpu.mem 6 = BitVec.ofNat w cap →
    c.cpu.mem 13 = BitVec.ofNat w 7 → c.cpu.mem 14 = BitVec.ofNat w 8 →
    2*(s.age+1)+8 < 2^(w-1) → s.baseSize+8 < 2^(w-1) →
    max (TextScan.nextLength s.textLength o) (2^k)+8 < 2^(w-1) →
    ∃ t, 7 ≤ t ∧ t ≤ 20 ∧
      let d := bankRun L ω c t
      d.cpu.pc = (if s.switches then switched else normal) ∧
      PhaseClockHeader d (s.advance k cap o) ∧ d.cpu.mem 8 = BitVec.ofNat w (s.quota cap) ∧
      (∀ a ≥ 16, d.cpu.mem a = c.cpu.mem a) ∧
      ∀ a ≤ t, let st := bankRun L ω c a
        st.cells = c.cells ∧ st.cpu.input=c.cpu.input ∧ st.cpu.output=c.cpu.output ∧
        st.cpu.coinPos=c.cpu.coinPos

end DynApproxIdx.Main


