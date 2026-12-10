-- Prove2me | Definitions.hex_25.hex_66.Def_DynApproxIdx_Main_ForestPartitionTape
-- name    : DynApproxIdx_Main_ForestPartitionTape
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T09:24:03.15214+00:00
-- url     : https://prove2.me/theorems/25665dd8-d865-5c19-9c9b-fb977cde81ee
-- title:
--   Uniform shared partition tables for fixed-workload recompression
-- statement:
--   For every finite parse forest, independent uniform tables over round and canonical signature induce exactly the rational failure probability in the shared-recompression recurrence. For a restricted workload, any physical adaptive transcript event dominated by an unfinished workload forest at the prescribed logarithmic depth has probability at most the inverse scale to the requested power.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 5 and Appendix B, consistent randomized half-compression partitions for dynamically interned canonical signatures.

import Definitions.hex_a3.hex_35.Def_DynApproxIdx_Main_PhysicalParseCoins
import Definitions.hex_c6.hex_56.Def_DynApproxIdx_Main_FixedParseFamily
namespace DynApproxIdx.Main.ForestPartitionTape
open DeferredParseSides
/-- The finite set of canonical symbols that may request a side in any of
the remaining rounds, over all outcomes of the shared partitions. -/
def possibleSymbols : ℕ→ParseForest→Finset ParseSymbol
  | 0,_=>∅
  | r+1,f=>forestAlphabet f ∪ (forestAlphabet f).powerset.biUnion (fun side=>possibleSymbols r (nextForest f side))
def select (U A:Finset ParseSymbol) (env:World U):Finset ParseSymbol:=
  A.filter (fun x=>if h:x∈U then env ⟨x,h⟩ else false)
def simulate (U:Finset ParseSymbol): (r:ℕ)→(Fin r→World U)→ParseForest→ParseForest
  | 0,_,f=>f
  | r+1,w,f=>simulate U r (fun i=>w i.succ) (nextForest f (select U (forestAlphabet f) (w 0)))
def failed (U:Finset ParseSymbol) (r:ℕ) (f:ParseForest) (env:Fin r→World U):Bool:=
  decide (0<forestEdges (simulate U r env f))
/-- Transfer the simultaneous fixed-workload depth estimate to an adaptive
event on the actual word tape whenever its transcript can be bad only if the
shared full-workload forest still contains an unfinished word. -/
def WorkloadEventBound:Prop:=
  ∀ (k s b:ℕ) (ops:List Op),1 ≤ k → RestrictedSeq k s ops →
    let r:=3*((b+16)*Nat.clog 2 s)
    let f:=workloadForest s ops
    let U:=possibleSymbols r f
    ∀ (plan:Plan (Fin r × ↥U)) (n w:ℕ) (addr:Fin n→ℕ) (bad:Transcript (Fin r × ↥U)→Bool),
      Function.Injective addr → 0<w → depth plan ≤ n →
      (∀env:World (Fin r × ↥U),bad (inspect env plan)=true → failed U r f (fun i a=>env (i,a))=true) →
      DynBrooks.coinMeasure w {ω | bad (execute plan (fun _=>none) (List.ofFn (PhysicalParseCoins.bits addr ω)))=true} ≤
        ENNReal.ofReal (1/(s:ℝ)^b)
end DynApproxIdx.Main.ForestPartitionTape


