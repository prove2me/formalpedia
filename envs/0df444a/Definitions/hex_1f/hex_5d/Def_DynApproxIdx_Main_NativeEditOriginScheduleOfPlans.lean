-- Prove2me | Definitions.hex_1f.hex_5d.Def_DynApproxIdx_Main_NativeEditOriginScheduleOfPlans
-- name    : DynApproxIdx_Main_NativeEditOriginScheduleOfPlans
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-11T20:00:27.798437+00:00
-- url     : https://prove2.me/theorems/1f5d6bd1-a716-5427-8d4e-7d54bcf57564
-- title:
--   Origin-carrying edit schedule from an invariant over remaining plans
-- statement:
--   If an invariant indexed by the remaining edit plans gives the guard and final acceptance at the top, and a ready, aligned head plan whose every provenance-carrying layer effect re-establishes the invariant below it, then the origin-carrying edit schedule holds over the corresponding layers with the same summed charges and allowances.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM; local parse maintenance under edits.

import Definitions.hex_5d.hex_17.Def_DynApproxIdx_Main_NativeRunEditDirectoryOrigin
import Definitions.hex_9a.hex_b8.Def_DynApproxIdx_Main_NativeEditScheduleOfPlans

namespace DynApproxIdx.Main.NativeEditOriginScheduleOfPlans
open DynBrooks NativeRunEditDirectory NativeRunEditDirectoryOrigin NativeExecuteEditLayer
open NativeEditDirectoryStepOrigin NativeEditDirectoryStep MeasuredParseEndpoints

/-- The origin-carrying runner's plan induction has the same plan list and cost accounting as
the ordinary runner, but its head readiness and effect retain dictionary provenance. -/
def Steps {w : ℕ} (K : Context w) (finish : Acceptance w)
    (Pending : List Plan → LocalParseSplice.Patch → ℕ → Tokens → Tokens → Config w → Prop) : Prop :=
  (∀ edit j x y s,Pending [] edit j x y s →
    j=K.H ∧ ∃ r,Guard K.σ K.D K.H K.H r s ∧ ∀d,Stable s d → finish edit d) ∧
  ∀ p ps edit j x y s,Pending (p::ps) edit j x y s →
    p.current.pass=j ∧ p.current.layers=K.H ∧ p.current.table=K.D ∧
    NativeEditLayerMeaning.Aligned p edit ∧
    x=MeasuredSequence.flatten (NativeEditLayerMeaning.asMeasured p p.current.original) ∧
    ∃ N base W cache,NativeEditDirectoryStepOrigin.Ready K.σ N base p W cache K.ω s ∧
      ∀d,NativeRunEditDirectoryOrigin.Effect K N p W cache s d →
        Pending ps p.patch (j+1) (p.op.apply x) (p.op.apply y) d

/-- An invariant naming the remaining plans yields the origin-carrying edit schedule, with the
same layer list, total charge, and memory allowance as in the unframed plan induction. -/
def Spec : Prop :=
  ∀ (w : ℕ) (K : Context w) (finish : Acceptance w)
    (Pending : List Plan → LocalParseSplice.Patch → ℕ → Tokens → Tokens → Config w → Prop),
  Steps K finish Pending →
  ∀ ps edit j x y s,Pending ps edit j x y s →
    NativeRunEditDirectoryOrigin.Schedule K finish
      (NativeEditScheduleOfPlans.layersOf ps) edit j x y s
      (NativeEditScheduleOfPlans.timeOf ps) (NativeEditScheduleOfPlans.slackOf ps)

end DynApproxIdx.Main.NativeEditOriginScheduleOfPlans


