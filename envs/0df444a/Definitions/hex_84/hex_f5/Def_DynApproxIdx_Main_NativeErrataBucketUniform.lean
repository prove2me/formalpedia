-- Prove2me | Definitions.hex_84.hex_f5.Def_DynApproxIdx_Main_NativeErrataBucketUniform
-- name    : DynApproxIdx_Main_NativeErrataBucketUniform
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T20:32:42.376919+00:00
-- url     : https://prove2.me/theorems/84f57762-508a-5c0a-8bff-56ec7ea3e810
-- title:
--   Prove every row of a grouped errata bucket has its stored tag
-- statement:
--   Each abstract depth or symbol bucket has one common key. This licenses the physical one-depth payload calls.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_12.hex_2e.Def_DynApproxIdx_Main_StaticErrataBuckets

namespace DynApproxIdx.Main.NativeErrataBucketUniform
open ErrataBuckets (Entry bins)

def Spec : Prop :=
  ∀ (tag : Entry→ℕ) (rows : List Entry),∀ b∈bins tag rows,∀ x∈b.2,tag x=b.1
end DynApproxIdx.Main.NativeErrataBucketUniform


