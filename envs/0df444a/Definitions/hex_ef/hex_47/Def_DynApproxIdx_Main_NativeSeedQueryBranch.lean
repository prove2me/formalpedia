-- Prove2me | Definitions.hex_ef.hex_47.Def_DynApproxIdx_Main_NativeSeedQueryBranch
-- name    : DynApproxIdx_Main_NativeSeedQueryBranch
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-12T00:57:44.246075+00:00
-- url     : https://prove2.me/theorems/ef472c1c-9836-53d3-9317-2217e6f10320
-- title:
--   Native interval lookup on a positive seed branch
-- statement:
--   For a valid interval query, if the global seed search finds a key in the query interval, then the native interval lookup takes its seed branch. The RAM execution returns one, preserves the query frame and I/O, and leaves register 60 holding the lower-bound position in the seed array. Its operation count is bounded by the query work budget.
-- source:
--   Dynamic Approximate Text Indexing, indexed seed interval reporting construction.

import Definitions.hex_90.hex_32.Def_DynApproxIdx_Main_NativeIntervalSeedPrepare
import Definitions.hex_af.hex_95.Def_DynApproxIdx_Main_NativeIntervalSeedPosition

namespace DynApproxIdx.Main.NativeSeedQueryBranch
open RangeTree.RAM NativeIntervalLookup

def Spec : Prop :=
  ∀ (σ : ℕ) (a : Query) (s : NatState),
    a.valid (cap σ) → Context a (cap σ) s → s.mem 50=a.lo → s.mem 51=a.hi →
    (ReportingIntervals.seedProbe a.catalog.seeds a.lo a.hi).1=true →
    ∃ n d, n≤a.work ∧ BEval (cap σ) program s n d ∧ d.mem 22=1 ∧
      d.mem 60=(TerminalPrefixSearch.seek (Nat.clog 2 (a.catalog.seeds.size+1)) 0 a.catalog.seeds.size
        (fun j=>decide (a.lo≤a.catalog.seeds[j]?.getD 0))).1 ∧
      d.input=s.input ∧ d.output=s.output ∧ frame a.q s d
end DynApproxIdx.Main.NativeSeedQueryBranch


