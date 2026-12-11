-- Prove2me | Definitions.hex_ca.hex_cb.Def_DynApproxIdx_Main_NativeLookupReadyFrame
-- name    : DynApproxIdx_Main_NativeLookupReadyFrame
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-11T11:02:38.069987+00:00
-- url     : https://prove2.me/theorems/cacb4ee4-e09e-50c3-bd80-5e74473b80c0
-- title:
--   Lookup readiness depends only on the root pointer and the companion records
-- statement:
--   In a healthy measured arena, the lookup readiness of a level's dictionary root reads only the root pointer and the 32-word companion records of placed records; any memory that agrees with these keeps the root ready for lookup.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM; local parse maintenance under edits.

import Definitions.hex_ab.hex_d6.Def_DynApproxIdx_Main_DualPatchFringes

namespace DynApproxIdx.Main.NativeLookupReadyFrame
open NativeNumericFormation (Pass)
open NativeMeasuredSplice (Arena Healthy rootReady lookupReady)
open MeasuredSpliceCompanion (base)

/-- Lookup readiness of a level's root only reads the root pointer and the companion records of
placed records: it survives any change that keeps both. -/
def Spec : Prop :=
  ∀ (mode : Pass) (a : Arena) (top : ℕ) (m n : ℕ → ℕ) (done : Finset ℕ) (r : ℕ) (x : OrderedNameTable.Table),
    Healthy mode a top m done → rootReady m done r x → lookupReady mode a m r x → n r=m r →
    (∀ q∈done,∀ k<32,n (base a.C q+k)=m (base a.C q+k)) →
    lookupReady mode a n r x
end DynApproxIdx.Main.NativeLookupReadyFrame


