-- Prove2me | Definitions.hex_90.hex_32.Def_DynApproxIdx_Main_NativeIntervalSeedPrepare
-- name    : DynApproxIdx_Main_NativeIntervalSeedPrepare
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-12T00:51:56.412975+00:00
-- url     : https://prove2.me/theorems/90328f0d-92ee-56f1-9063-ccb0262f8ab9
-- title:
--   Native interval query to ready seed-probe state
-- statement:
--   For a valid native interval query with its register inputs and query context established, the fixed preparation code places the interval bounds and seed-array metadata in RAM and produces a state satisfying the seed-probe readiness invariant. The preparation uses a fixed number of RAM steps and preserves the query frame, input, and output.
-- source:
--   Dynamic Approximate Text Indexing, indexed seed interval reporting construction.

import Definitions.hex_48.hex_71.Def_DynApproxIdx_Main_NativeIntervalLookup

namespace DynApproxIdx.Main.NativeIntervalSeedPrepare
open RangeTree.RAM NativeIntervalLookup NativeSeedProbe

def Spec : Prop :=
  ∀ (σ : ℕ) (a : Query) (s : NatState),
    a.valid (cap σ) → Context a (cap σ) s → s.mem 50=a.lo → s.mem 51=a.hi →
    ∃ d, BEval (cap σ) prep s 4 d ∧ Ready a.catalog.seedBase a.lo a.hi a.catalog.seeds d ∧
      d.mem (a.q+50)=a.lo ∧ d.mem (a.q+51)=a.hi ∧ frame a.q s d ∧ d.input=s.input ∧ d.output=s.output
end DynApproxIdx.Main.NativeIntervalSeedPrepare


