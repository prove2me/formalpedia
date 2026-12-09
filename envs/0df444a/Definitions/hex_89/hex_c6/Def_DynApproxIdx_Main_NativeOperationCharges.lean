-- Prove2me | Definitions.hex_89.hex_c6.Def_DynApproxIdx_Main_NativeOperationCharges
-- name    : DynApproxIdx_Main_NativeOperationCharges
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T20:35:32.092303+00:00
-- url     : https://prove2.me/theorems/89c63ec8-c859-50b9-9936-46085f4f621d
-- title:
--   Four measured intervals preceding the native service boundary
-- statement:
--   From an external input boundary, execute the live operation, grant the service credit, advance the snapshot worker and run the scheduled background initialization. The four physical instruction counts obey their phase budgets. All finite prefixes charge the two represented source memories once plus the remaining retired bank and a linear number of temporary words. Even if initialization only has a qualitative termination guarantee, the same prefix space bound holds.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. The two initializer slices after an external operation.

import Definitions.hex_a5.hex_ed.Def_DynApproxIdx_Main_NativeOperationServiceBoundary
import Definitions.hex_b1.hex_11.Def_DynApproxIdx_Main_PhaseOperationCharges
namespace DynApproxIdx.Main.NativeFIFO
open DynBrooks
/-- Actual execution lengths through the live operation, the quota grant, the
snapshot worker, and the background initializer. The last slice may take longer
when only termination is known. Its memory estimate applies to both cases. -/
def ChargedToService {w:ℕ} (cst:ℝ) (e:ℕ) (K:ℝ) (R:Program) (cap slice k d:ℕ)
    (σ:List Op) (last:ℕ) (ω v:ℕ→BitVec w) : Prop :=
  let L:=program R cap slice
  ∀ i,last=i+1 → ∀ prev:BankConfig w,
    bankStateFrom L ω (bankComplete L ω (bankInit w [k])) ((σ.map Op.words).take i)=some prev →
    PhysicalBoundary cst e K R cap slice k σ last i ω v prev → ∀ o,σ[i]?=some o → lanesFinish R k d w v →
    let st:=bankFeed prev o.words;let A:=liveScript k σ last;let B:=backgroundScript k σ last
    let s:=prefixSize k σ A.start;let t:=prefixSize k σ B.start;let ctl:=(onlineReplay k cap σ i).1
    let m:=retiredCells L ω k σ B.start;let old:=m-sweptSlots m (phaseLength t) ctl.age
    let α:=laneWords A.tag v;let β:=laneWords B.tag v
    ∀ I U Q S T:ℝ,0≤Q → SourceJobTimes R α k s A.history I U →
      (∀ κ pat,o=.qry κ pat → LeReal (opTime R α [k,s] (A.history.map Op.words) A.history.length) (U+Q)) →
      SourceJobCells R α k s A.history S → SourceJobCells R β k t B.history T →
      ∃ live credit worker ini:ℕ,let ticks:=live+credit+worker+ini;let mid:=bankRun L ω st ticks
        ServiceBoundary R cap slice k σ last i ω v o mid ∧
        live≤54+(⌊U+Q⌋₊+1)*(R.length+25) ∧ credit≤10 ∧ worker≤300*(131072*(1+Nat.clog 2 t)+2) ∧
        (LeReal (time R β (initConfig w [k,t])) (K*t) → ini≤(slice+1)*(R.length+48)) ∧
        ∀j≤ticks,¬BankCompleted L (bankRun L ω st j) ∧
          (bankRun L ω st j).cells.support.card≤610*(1+nAt k σ last)+⌊S⌋₊+⌊T⌋₊+old
end DynApproxIdx.Main.NativeFIFO


