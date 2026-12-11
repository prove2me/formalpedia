-- Prove2me | Definitions.hex_88.hex_b5.Def_DynApproxIdx_Main_NativeWordBlockExecution
-- name    : DynApproxIdx_Main_NativeWordBlockExecution
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T23:48:34.027841+00:00
-- url     : https://prove2.me/theorems/88b5a26d-102e-5f26-a2c6-7c054a830e6e
-- title:
--   Link word-level block execution to the physical program
-- statement:
--   A modular block derivation fixes the actual endpoint, observations and coin cursor at its installed instruction offsets.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_00.hex_89.Def_DynApproxIdx_Main_CommandLink

namespace DynApproxIdx.Main.NativeWordBlockExecution
open DynBrooks RangeTree.RAM

def Spec : Prop :=
  ∀ (w : ℕ) (b : Block) (n : ℕ) (s d : State w),Exec b s n d →
    ∀ (P : Program) (η : ℕ → BitVec w) (pc : ℕ) (c : Config w),
      At P pc (b.code pc) → c.pc=pc → view c=s →
      (run P η c n).pc=pc+b.size ∧ view (run P η c n)=d ∧
      (∀j < n,pc ≤ (run P η c j).pc ∧ (run P η c j).pc < pc+b.size ∧ ¬IsCompleted P (run P η c j)) ∧
      ∀j ≤ n,(run P η c j).coinPos=c.coinPos
end DynApproxIdx.Main.NativeWordBlockExecution


