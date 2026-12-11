-- Prove2me | Definitions.hex_0f.hex_7a.Def_DynApproxIdx_Main_NativeEditOriginImageScheduleOfPlans
-- name    : DynApproxIdx_Main_NativeEditOriginImageScheduleOfPlans
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-11T20:07:51.149286+00:00
-- url     : https://prove2.me/theorems/0f7a4271-aff6-5643-8468-3a0be386206f
-- title:
--   Plan induction preserves a parse image through the origin-carrying edit runner
-- statement:
--   Suppose a pending-plan invariant gives each head plan alignment and origin-aware readiness, and every provenance-carrying layer effect re-establishes the invariant for the remaining plans. If a separate state image is preserved by stable frames and by each ready layer effect, then the origin-carrying schedule is obtained with the same plan-derived charge and allowance, and its terminal acceptance also carries the image invariant.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM; local parse maintenance under edits.

import Definitions.hex_c1.hex_d8.Def_DynApproxIdx_Main_NativeRunEditImageSchedule
import Definitions.hex_1f.hex_5d.Def_DynApproxIdx_Main_NativeEditOriginScheduleOfPlans

namespace DynApproxIdx.Main.NativeEditOriginImageScheduleOfPlans
open DynBrooks RangeTree.RAM TemporarySideJournal NativeLazyParseSide NativePermanentSideArguments
open MeasuredParseEndpoints
open NativeRunEditDirectory NativeRunEditDirectoryOrigin NativeEditDirectoryStepOrigin
open NativeExecuteEditLayer NativeRunEditImageSchedule NativeEditOriginScheduleOfPlans
open NativeEditScheduleOfPlans

/-- A remaining-plan invariant can be lifted through the provenance-carrying runner while a
separate image invariant is preserved by stable frames and every ready layer effect. -/
def Spec : Prop :=
  ∀ (w : ℕ) (K : Context w) (finish : Acceptance w)
    (I : LocalParseSplice.Patch → ℕ → Tokens → Tokens → Config w → Prop),
    (∀ edit j x y s, I edit j x y s → ∀d, Stable s d → I edit j x y d) →
    (∀ (N base : ℕ) (p : Plan) (W : Workspace) (cache : Cache)
      (edit : LocalParseSplice.Patch) (j : ℕ) (x y : Tokens) (s : Config w),
      p.current.pass=j → p.current.layers=K.H → p.current.table=K.D →
      NativeEditLayerMeaning.Aligned p edit →
      NativeEditDirectoryStepOrigin.Ready K.σ N base p W cache K.ω s → I edit j x y s →
      ∀d, NativeRunEditDirectoryOrigin.Effect K N p W cache s d →
        I p.patch (j+1) (p.op.apply x) (p.op.apply y) d) →
    ∀ (Pending : List Plan → LocalParseSplice.Patch → ℕ → Tokens → Tokens → Config w → Prop),
      NativeEditOriginScheduleOfPlans.Steps K finish Pending →
      ∀ ps edit j x y s, Pending ps edit j x y s → I edit j x y s →
        NativeRunEditDirectoryOrigin.Schedule K
          (fun e d => finish e d ∧ ∃ x y, I e K.H x y d)
          (NativeEditScheduleOfPlans.layersOf ps) edit j x y s
          (NativeEditScheduleOfPlans.timeOf ps) (NativeEditScheduleOfPlans.slackOf ps)

end DynApproxIdx.Main.NativeEditOriginImageScheduleOfPlans


