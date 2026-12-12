-- Prove2me | Definitions.hex_86.hex_5d.Def_DynApproxIdx_Main_NativeSeedProbeWitness
-- name    : DynApproxIdx_Main_NativeSeedProbeWitness
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-12T00:26:17.223455+00:00
-- url     : https://prove2.me/theorems/865d1b2c-f462-565c-ac46-08a466488674
-- title:
--   Native seed-probe lower-bound witness for approximate interval reporting
-- statement:
--   For a native seed-probe program on a ready sorted key array, the execution returns the binary-search lower-bound index in register 60. Its Boolean answer agrees with the abstract seed interval probe, and if positive then the returned index addresses a stored key in the requested interval.
-- source:
--   Dynamic Approximate Text Indexing, indexed seed interval reporting construction.

import Definitions.hex_33.hex_19.Def_DynApproxIdx_Main_NativeSeedProbe
import Definitions.hex_7e.hex_6f.Def_DynApproxIdx_Main_TerminalPrefixSearch

namespace DynApproxIdx.Main.NativeSeedProbeWitness
open RangeTree.RAM NativeSeedProbe TerminalPrefixSearch

def Spec : Prop :=
  ∀ (σ base lo hi : ℕ) (keys : Array ℕ) (s : NatState),
    128 ≤ base → base+keys.size<cap σ → lo<cap σ → hi<cap σ →
    (∀ i (h:i<keys.size),keys[i]<cap σ) → Ready base lo hi keys s →
    let ans:=ReportingIntervals.seedProbe keys lo hi
    ∃ (n : ℕ) (v : NatState),
      BEval (cap σ) program s n v ∧ n≤7+8*ans.2.length ∧
      ans.2.length≤Nat.clog 2 (keys.size+1) ∧
      v.mem 22=(if ans.1 then 1 else 0) ∧
      v.mem 60=(TerminalPrefixSearch.seek (Nat.clog 2 (keys.size+1)) 0 keys.size
        (fun j => decide (lo≤keys[j]?.getD 0))).1 ∧
      (ans.1=true → ∃ x,keys[(TerminalPrefixSearch.seek (Nat.clog 2 (keys.size+1)) 0 keys.size
        (fun j => decide (lo≤keys[j]?.getD 0))).1]?=some x ∧ lo≤x ∧ x≤hi)
end DynApproxIdx.Main.NativeSeedProbeWitness


