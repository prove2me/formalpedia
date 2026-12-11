-- Prove2me | Definitions.hex_8a.hex_21.Def_DynApproxIdx_Main_NativeDeterministicExecution
-- name    : DynApproxIdx_Main_NativeDeterministicExecution
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T20:32:45.030431+00:00
-- url     : https://prove2.me/theorems/8a21b5da-e9b4-505a-a3c6-cfbff8755eef
-- title:
--   Prove uniqueness of bounded native command evaluations
-- statement:
--   Any two bounded evaluations of the same command from the same natural state have equal duration and final state.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_8a.hex_77.Def_DynApproxIdx_Main_RangeTreeProgram

namespace DynApproxIdx.Main.NativeDeterministicExecution
open RangeTree.RAM

def Spec : Prop :=
  ∀ (R : ℕ) (cmd : Cmd) (s u v : NatState) (a b : ℕ),
    BEval R cmd s a u → BEval R cmd s b v → a=b ∧ u=v
end DynApproxIdx.Main.NativeDeterministicExecution


