-- Prove2me | Definitions.hex_77.hex_c3.Def_DynApproxIdx_Main_NativeFringeCacheArguments
-- name    : DynApproxIdx_Main_NativeFringeCacheArguments
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T18:05:55.593086+00:00
-- url     : https://prove2.me/theorems/77c3639e-60ec-562b-8d95-427d9b375eff
-- title:
--   Reload cache plane pointers for a sampled substring level
-- statement:
--   Reload the four plane pointers from the fixed header while preserving the ongoing query journal cursor and all higher memory.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Substring query-side cache controller.

import Definitions.hex_41.hex_bc.Def_DynApproxIdx_Main_NativeHalfFringeDispatch

namespace DynApproxIdx.Main.NativeFringeCacheArguments
open RangeTree.RAM SignatureArena NativeFragmentSplit TemporarySideJournal

def fields : List (ℕ×Expr) := [(40,cell 63 13),(41,cell 63 14),(42,cell 63 15),(43,cell 63 16)]
def program := assigns fields
def changed : Finset ℕ := {40,41,42,43}

/-- Each half pass selects its own persistent and query-side cache planes.
The journal cursor in register sixty continues across passes. -/
def Spec := (∀ (R h : ℕ) (p : Planes) (s : NatState),
  128 ≤ h → h+17<R → s.mem 63=h →
  s.mem (h+13)=p.persistentSide → s.mem (h+14)=p.persistentFlag →
  s.mem (h+15)=p.querySide → s.mem (h+16)=p.queryFlag →
  p.persistentSide<R → p.persistentFlag<R → p.querySide<R → p.queryFlag<R →
  ∃ d : NatState,BEval R program s 4 d ∧ d.mem 40=p.persistentSide ∧ d.mem 41=p.persistentFlag ∧ d.mem 42=p.querySide ∧ d.mem 43=p.queryFlag ∧
    d.input=s.input ∧ d.output=s.output ∧ ∀i,i∉changed → d.mem i=s.mem i) ∧ program.room
end DynApproxIdx.Main.NativeFringeCacheArguments


