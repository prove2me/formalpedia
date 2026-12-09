-- Prove2me | Definitions.hex_19.hex_9f.Def_DynApproxIdx_Main_NativeBatchLane
-- name    : DynApproxIdx_Main_NativeBatchLane
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T19:43:58.606587+00:00
-- url     : https://prove2.me/theorems/199fc69d-7762-575c-975a-5504e3e7971f
-- title:
--   The actual source state and bystander banks at background job boundaries
-- statement:
--   In a reached service interval, every staged edit from the fixed source history runs to its native return instruction. Its completed source memory, source PC and chronological coin position are exact. All unrelated banks, persistent registers and other lane counters retain their previous values. The actual elapsed time is at most the source edit bound plus one times the interpreter expansion. At every prefix, the other banks and the current source are counted once, with constant staging space.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Servicing an implicit snapshot and the chronological queue of external edits.

import Definitions.hex_c1.hex_6e.Def_DynApproxIdx_Main_NativeServiceBatch
namespace DynApproxIdx.Main.NativeFIFO.ServiceBatch
open DynBrooks
/-- Persistent source and host data at a boundary between two edits in the same service interval.
The completed history is a prefix of the fixed external script. The other banks, persistent
control registers, and the coin counters of other lanes are framed against the interval start. -/
structure Lane {w} (R : Program) (η : ℕ→BitVec w) (k s : ℕ) (plan : List Op) (bg : Fin 3)
    (id O : ℕ) (seen : ℕ→ℕ→ℕ) (reach : BankConfig w→Prop) (base : BankConfig w)
    (prior : List Op) (c : BankConfig w) : Prop where
  reached : reach c
  input : c.cpu.input=[]
  one : c.cpu.mem Reg.one=1
  zero : c.cpu.mem Reg.zero=0
  others : otherBankCells c bg.val≤O
  banks : ∀ b≠bg.val,b∉([4,5,6]:List ℕ) → ∀i,c.cells (b,i)=base.cells (b,i)
  regs : ∀ r,2≤r → (r<16 ∨ 22≤r) → r∉([24,25,64,68,69,70,98,109]:List ℕ) →
    (r<sourceMarks R bg ∨ sourceMarks R bg+R.length≤r) → c.cpu.mem r=base.cpu.mem r
  coins : ∀ j≠id,seen c.cpu.coinPos j=seen base.cpu.coinPos j
  source : ∃x,stateAt R η [k,s] (plan.map Op.words) prior.length=some x ∧ IsCompleted R x ∧
    SourcePCMarks c (sourceMarks R bg) R.length x.pc ∧ (∀i,c.cells (bg.val,i)=x.mem i) ∧ seen c.cpu.coinPos id=x.coinPos
end DynApproxIdx.Main.NativeFIFO.ServiceBatch


