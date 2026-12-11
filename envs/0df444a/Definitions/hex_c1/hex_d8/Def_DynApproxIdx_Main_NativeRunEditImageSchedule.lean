-- Prove2me | Definitions.hex_c1.hex_d8.Def_DynApproxIdx_Main_NativeRunEditImageSchedule
-- name    : DynApproxIdx_Main_NativeRunEditImageSchedule
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-11T13:14:52.973314+00:00
-- url     : https://prove2.me/theorems/c1d87ca2-d1c1-504c-ae6f-c8e9b776b497
-- title:
--   Persistent invariant through an edit schedule
-- statement:
--   Let an invariant describe the state before each remaining edit layer. If stable framing preserves it, and every ready layer effect advances it to the next patch and text, then the complete provenance-carrying edit schedule reaches the same acceptance condition together with the invariant at the top level.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing; induction over the measured edit-directory schedule.

import Definitions.hex_5d.hex_17.Def_DynApproxIdx_Main_NativeRunEditDirectoryOrigin
import Definitions.hex_e1.hex_e4.Def_DynApproxIdx_Main_NativeEditDirectoryStepOrigin

namespace DynApproxIdx.Main.NativeRunEditImageSchedule
open DynBrooks RangeTree.RAM TemporarySideJournal NativeLazyParseSide NativePermanentSideArguments
open NativeRunEditDirectory NativeRunEditDirectoryOrigin NativeEditDirectoryStepOrigin NativeExecuteEditLayer MeasuredParseEndpoints

/-- A stable framing property and a one-layer preservation property let the edit
schedule retain an indexed state invariant through all of its remaining plans. -/
def Spec : Prop :=
  ∀ (w : ℕ) (K : Context w) (finish : Acceptance w)
    (I : LocalParseSplice.Patch → ℕ → Tokens → Tokens → Config w → Prop),
    (∀ edit j x y s, I edit j x y s → ∀d, Stable s d → I edit j x y d) →
    (∀ (N base : ℕ) (p : Plan) (W : Workspace) (cache : Cache)
      (edit : LocalParseSplice.Patch) (j : ℕ) (x y : Tokens) (s : Config w),
      p.current.pass=j → p.current.layers=K.H → p.current.table=K.D →
      NativeEditLayerMeaning.Aligned p edit → NativeEditDirectoryStepOrigin.Ready K.σ N base p W cache K.ω s → I edit j x y s →
      ∀d, NativeRunEditDirectoryOrigin.Effect K N p W cache s d → I p.patch (j+1) (p.op.apply x) (p.op.apply y) d) →
    ∀ (layers : List LocalParseSplice.Layer) (edit : LocalParseSplice.Patch)
      (j : ℕ) (x y : Tokens) (s : Config w) (time slack : ℕ),
      I edit j x y s → NativeRunEditDirectoryOrigin.Schedule K finish layers edit j x y s time slack →
      NativeRunEditDirectoryOrigin.Schedule K (fun e d => finish e d ∧ ∃ x y, I e K.H x y d)
        layers edit j x y s time slack
end DynApproxIdx.Main.NativeRunEditImageSchedule


