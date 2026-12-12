-- Prove2me | Definitions.hex_96.hex_d0.Def_DynApproxIdx_Main_NativeParsePatchLift
-- name    : DynApproxIdx_Main_NativeParsePatchLift
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-12T08:38:14.966114+00:00
-- url     : https://prove2.me/theorems/96d05d29-c6e3-5589-900e-ada3b27f74d9
-- title:
--   Propagate a local edit patch through one parse pass
-- statement:
--   For a sound measured parse tree that represents a token sequence, a localized edit patch induces a localized patch in the compressed sequence. The updated measured tree represents the edited sequence, and each side of the propagated patch grows by at most two tokens. This gives the semantic recurrence for constructing a multi-level edit schedule.
-- source:
--   Dynamic Approximate Text Indexing, measured parse recompression and edit propagation.

import Definitions.hex_63.hex_e2.Def_DynApproxIdx_Main_NativeEditLayerMeaning

namespace DynApproxIdx.Main.NativeParsePatchLift
open LocalParseSplice MeasuredSequence MeasuredParseEndpoints
open NativeEditLayerMeaning

/-- One measured pass turns a valid local token patch into a valid patch on the
compressed token sequence, while increasing each boundary by at most two. -/
def Spec : Prop :=
  ∀ (f : FragmentPass) (t : Seq ParseSymbol Info) (p : Patch)
    (x y : Tokens),
    Sound (ops f) t → flatten t = x → applies p x y →
    let step := levelStep f t p
    flatten step.1 = y ∧
    step.2.old.length ≤ p.old.length + 2 ∧
    step.2.new.length ≤ p.new.length + 2 ∧
    applies step.2 (f.apply x) (f.apply y)

end DynApproxIdx.Main.NativeParsePatchLift


