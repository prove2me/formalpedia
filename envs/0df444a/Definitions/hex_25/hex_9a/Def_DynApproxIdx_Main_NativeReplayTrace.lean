-- Prove2me | Definitions.hex_25.hex_9a.Def_DynApproxIdx_Main_NativeReplayTrace
-- name    : DynApproxIdx_Main_NativeReplayTrace
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T17:04:15.384566+00:00
-- url     : https://prove2.me/theorems/259a1092-1939-5507-be41-68a2b738fcde
-- title:
--   Inter-coin executions and measured retirement of the concrete supervisor
-- statement:
--   Feed the fixed external prefix at input boundaries and find the next physical coin. Its containing source image supplies the mathematical lane tag. Pairing consecutive uses constructs a concrete fresh demand. The retired-size witness is the number of occupied entries measured at the phase boundary.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf, Appendix A, pp. 56–57 (PDF pp. 58–59), proof of Lemma 3.4. Native realization of two-phase replay.

import Definitions.hex_c3.hex_23.Def_DynApproxIdx_Main_NativeFIFOController
import Definitions.hex_44.hex_4f.Def_DynBrooks_ChronologicalLaneRequests
import Definitions.hex_37.hex_e1.Def_DynApproxIdx_Main_SnapshotScript

namespace DynApproxIdx.Main.NativeFIFO
open DynBrooks Classical

/-- An operation counter used only in the semantics of inter-coin traces. The
machine itself stores the phase-local registers in its compiled layout. -/
structure HostCursor (w : ℕ) where
  operation : ℕ
  machine : BankConfig w

noncomputable def hostTick {w : ℕ} (L : BankProgram) (ops : List (List ℕ)) (last : ℕ)
    (ω : ℕ→BitVec w) (s : HostCursor w) : HostCursor w :=
  if BankCompleted L s.machine then
    if s.operation < last then
      match ops[s.operation]? with
      | some x => ⟨s.operation+1,bankFeed s.machine x⟩
      | none => s
    else s
  else ⟨s.operation,bankStep L ω s.machine⟩

def coinHere {w : ℕ} (L : BankProgram) (s : HostCursor w) : Bool :=
  match L[s.machine.cpu.pc]? with | some (.core (.coin _))=>true | _=>false

/-- Search only the silent prefix preceding the next coin. If a silent execution
never reaches a coin, this next-request oracle is undefined at that cursor. -/
noncomputable def hostOracle {w : ℕ} (L : BankProgram) (ops : List (List ℕ)) (last : ℕ)
    (tag : ℕ→ℕ→ℕ) : LaneOracle (HostCursor w) w := fun s=>
  let tick:=hostTick L ops last (fun _=>0)
  if h : ∃ t, coinHere L (tick^[t] s)=true then
    let atCoin:=tick^[Nat.find h] s
    some ⟨tag atCoin.operation atCoin.machine.cpu.pc,fun x=>hostTick L ops last (fun _=>x) atCoin⟩
  else none

/-- Coin sites in the three live images use the canonical live lane. The other
random images execute background initialization and background edit jobs. -/
noncomputable def laneAt (R : Program) (cap initSteps k : ℕ) (σ : List Op) (op pc : ℕ) : ℕ :=
  let loc:=address R cap initSteps
  if ∃ b : Fin 3, loc (.liveImage b) ≤ pc ∧
      pc<loc (.liveImage b)+(block R cap initSteps loc (.liveImage b)).length
  then (liveScript k σ op).tag else (backgroundScript k σ op).tag

noncomputable def oracle (R : Program) (cap initSteps k : ℕ) (σ : List Op) (last w : ℕ) :
    LaneOracle (HostCursor w) w :=
  hostOracle (program R cap initSteps) (σ.map Op.words) last (laneAt R cap initSteps k σ)

def initialCursor (w k : ℕ) : HostCursor w := ⟨0,bankInit w [k]⟩

noncomputable def demand (R : Program) (cap initSteps k : ℕ) (σ : List Op) (last w : ℕ) : CoinDemand w :=
  pairedLaneDemand (oracle R cap initSteps k σ last w) (initialCursor w k)

/-- Actual occupied source slots in the retired lane immediately after the
named phase boundary and before its first round of incremental garbage collection. -/
noncomputable def retiredCells {w : ℕ} (L : BankProgram) (ω : ℕ→BitVec w) (k : ℕ) (σ : List Op) (boundary : ℕ) : ℕ :=
  let c:=bankStateFrom L ω (bankComplete L ω (bankInit w [k])) ((σ.map Op.words).take boundary)
  c.elim 0 (fun s=>(bankKeys s (s.cpu.mem Reg.retired).toNat).card)

end DynApproxIdx.Main.NativeFIFO

namespace DynApproxIdx.Main.NativeFIFO
open DynBrooks

/-- Coin-by-coin compression of actual execution, including host input boundaries.
Between consecutive requests every tape agrees on the entire machine state. -/
def OracleScanSpec : Prop := ∀ (w : ℕ) (L : BankProgram) (ops : List (List ℕ)) (last : ℕ)
    (tag : ℕ→ℕ→ℕ) (s : HostCursor w) (ω : ℕ→BitVec w),
    let tick:=hostTick L ops last ω;
    match hostOracle L ops last tag s with
    | none => ∀ n, coinHere L (tick^[n] s)=false ∧ (tick^[n] s).machine.cpu.coinPos=s.machine.cpu.coinPos
    | some call => ∃ n, (∀ i<n, coinHere L (tick^[i] s)=false) ∧ coinHere L (tick^[n] s)=true ∧
        call.lane=tag (tick^[n] s).operation (tick^[n] s).machine.cpu.pc ∧
        (tick^[n] s).machine.cpu.coinPos=s.machine.cpu.coinPos ∧
        (tick^[n+1] s)=call.resume (ω s.machine.cpu.coinPos)

end DynApproxIdx.Main.NativeFIFO


