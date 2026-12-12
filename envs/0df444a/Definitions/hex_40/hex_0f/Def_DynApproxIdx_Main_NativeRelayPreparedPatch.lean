-- Prove2me | Definitions.hex_40.hex_0f.Def_DynApproxIdx_Main_NativeRelayPreparedPatch
-- name    : DynApproxIdx_Main_NativeRelayPreparedPatch
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-12T05:23:39.228822+00:00
-- url     : https://prove2.me/theorems/400f0970-e8cb-5ff8-a370-d5c9d0930333
-- title:
--   Relocate the prepared insertion or deletion buffers into edit windows
-- statement:
--   From the exact output of measured text-edit preparation, the two saved source arrays can be copied into selected disjoint edit windows. The operation retains both original buffers and preserves the machine input and output streams, assuming the destination windows fit the RAM and avoid the source and each other.
-- source:
--   Helper for constructing the physical edit-window input to the parse-level repair schedule.

import Definitions.hex_d5.hex_1e.Def_DynApproxIdx_Main_NativeStartEditDirectory
import Theorems.hex_93.hex_8e.Thm_DynApproxIdx_Main_native_relay_prepared_windows

namespace DynApproxIdx.Main.NativeRelayPreparedPatch
open NativeStartEditDirectory NativeLetterIngress NativeNumericFormation
open NativePatchRelay
open NumericParsePass
open RangeTree.RAM

/-- Relocate the two prepared text-patch arrays into disjoint windows above their shared
middle-buffer region. The caller supplies the arena inequalities for the selected windows. -/
def Spec : Prop :=
  ∀ (R B top wb bo bn row rb i : ℕ) (t : OrderedNameTable.Table)
    (L : List ParseSymbol) (e : Edit) (T : List ℕ) (s u d : NatState)
    (words : ℕ) (L' : List ParseSymbol) (dst₁ dst₂ : ℕ),
    Prepared R B top wb bo bn row rb i t L e T s u d words L' →
    let xs := source (spelling L') (fun _ => false) (before e (u.mem 56))
    let ys := source (spelling L') (fun _ => false) (after e (u.mem 56))
    128 ≤ bo → 128 ≤ bn → 128 ≤ dst₁ → 128 ≤ dst₂ →
    bo + xs.length < R → dst₁ + xs.length < R →
    bn + ys.length < R → dst₂ + ys.length < R →
    (bo + xs.length ≤ dst₁ ∨ dst₁ + xs.length ≤ bo) →
    (bn + ys.length ≤ dst₂ ∨ dst₂ + ys.length ≤ bn) →
    (dst₁ + xs.length ≤ dst₂ ∨ dst₂ + ys.length ≤ dst₁) →
    (dst₁ + xs.length ≤ bn ∨ bn + ys.length ≤ dst₁) →
    (dst₂ + ys.length ≤ bo ∨ bo + xs.length ≤ dst₂) →
    (∀p∈xs,p < R) → (∀p∈ys,p < R) →
    ∃ out, BEval R (NativeRelayPreparedWindows.program bo dst₁ xs bn dst₂ ys) d
      (3*(xs.length+ys.length)+10) out ∧
      wordsAt out.mem dst₁ xs ∧ wordsAt out.mem dst₂ ys ∧
      out.input=d.input ∧ out.output=d.output
end DynApproxIdx.Main.NativeRelayPreparedPatch


