-- Prove2me | Definitions.hex_ae.hex_1f.Def_DynApproxIdx_Main_NativeAdvanceQueryLevel
-- name    : DynApproxIdx_Main_NativeAdvanceQueryLevel
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-11T00:28:54.006647+00:00
-- url     : https://prove2.me/theorems/ae1fa523-86fc-5c3b-ab0d-7761254cd73d
-- title:
--   Advance the stored query parse level
-- statement:
--   One native source command increments the physical level counter.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_1f.hex_7a.Def_DynApproxIdx_Main_NativeQueryLevelRoute

namespace DynApproxIdx.Main.NativeAdvanceQueryLevel
open RangeTree.RAM
open RangeTree.RAM.Expr (reg)

def counter := reg 63+24
def program := Cmd.store counter (Expr.load counter+1)
def Spec : Prop :=
  (∀ (R f j : ℕ) (s : NatState),128 ≤ f → f+25 < R → j+1 < R → s.mem 63=f → s.mem (f+24)=j →
    BEval R program s 1 (s.put (f+24) (j+1))) ∧ program.room
end DynApproxIdx.Main.NativeAdvanceQueryLevel


