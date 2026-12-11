-- Prove2me | Definitions.hex_31.hex_cb.Def_DynApproxIdx_Main_NativeOverhangWindowCost
-- name    : DynApproxIdx_Main_NativeOverhangWindowCost
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T22:56:06.029264+00:00
-- url     : https://prove2.me/theorems/31cb1acd-9202-5543-91d1-03d432f7ffbc
-- title:
--   Bound the work of the native long-pattern window
-- statement:
--   The full-text window costs a quadratic factor in the edit budget, times the script count and a product of the directory depth, tree depth, and logarithmic comparison bound.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_54.hex_24.Def_DynApproxIdx_Main_NativeRunOverhangWindow

namespace DynApproxIdx.Main.NativeOverhangWindowCost
open NativeLiteralSliceEqual (Round)
open NativeFragmentEndpoint (depth)

def scale (D m n : ℕ) := 600*(D+1)*(n+1)*(Nat.clog 2 (m+1)+1)
def Spec : Prop :=
  ∀ (D m k : ℕ) (rows : List Round) (κ : QKind),
    (∀r∈rows,depth r.a.tree ≤ D ∧ depth r.b.tree ≤ D) →
    NativeRunOverhangWindow.work m k rows κ ≤ 16*scale D m rows.length*(k+1)^2*3^k
end DynApproxIdx.Main.NativeOverhangWindowCost


