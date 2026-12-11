-- Prove2me | Definitions.hex_9a.hex_b8.Def_DynApproxIdx_Main_NativeEditScheduleOfPlans
-- name    : DynApproxIdx_Main_NativeEditScheduleOfPlans
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-11T11:34:00.796548+00:00
-- url     : https://prove2.me/theorems/9ab858f1-923c-5b95-92f2-178f57ec8257
-- title:
--   Edit schedule from an invariant over the remaining plans
-- statement:
--   If an invariant indexed by the plans of the remaining edit layers gives, at the top, the guard and the accepted finish, and below it a ready, aligned head plan whose every layer effect re-establishes the invariant for the remaining plans, then the edit directory schedule holds over their layers with their summed charges and allowances.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM; local parse maintenance under edits.

import Definitions.hex_f7.hex_a1.Def_DynApproxIdx_Main_NativeRunEditDirectory

namespace DynApproxIdx.Main.NativeEditScheduleOfPlans
open DynBrooks NativeRunEditDirectory NativeExecuteEditLayer NativeEditDirectoryStep MeasuredParseEndpoints

/-- The layers a list of remaining plans repairs. -/
def layersOf (ps : List Plan) : List LocalParseSplice.Layer :=
  ps.map (fun p=>(p.op,NativeEditLayerMeaning.asMeasured p p.current.original))

/-- Total charge and allowance of a list of plans. -/
def timeOf (ps : List Plan) : ℕ := (ps.map charge).sum
def slackOf (ps : List Plan) : ℕ := (ps.map allowance).sum

/-- One layer of the edit schedule, phrased with an invariant `Pending ps edit j x y s` that
names the plans of the remaining layers: at the top level it gives the guard and the accepted
finish; below it the head plan is ready and aligned, and every effect of the layer re-establishes
the invariant for the rest. -/
def Steps {w : ℕ} (K : Context w) (finish : Acceptance w)
    (Pending : List Plan → LocalParseSplice.Patch → ℕ → Tokens → Tokens → Config w → Prop) : Prop :=
  (∀ edit j x y s,Pending [] edit j x y s → j=K.H ∧ ∃ r,Guard K.σ K.D K.H K.H r s ∧ ∀d,Stable s d → finish edit d) ∧
  ∀ p ps edit j x y s,Pending (p::ps) edit j x y s →
    p.current.pass=j ∧ p.current.layers=K.H ∧ p.current.table=K.D ∧
    NativeEditLayerMeaning.Aligned p edit ∧ x=MeasuredSequence.flatten (NativeEditLayerMeaning.asMeasured p p.current.original) ∧
    ∃ N base W cache,Ready K.σ N base p W cache K.ω s ∧
      ∀d,Effect K N p W cache s d → Pending ps p.patch (j+1) (p.op.apply x) (p.op.apply y) d

/-- An invariant naming the remaining plans yields the edit schedule over their layers, with
their summed charges and allowances. -/
def Spec : Prop :=
  ∀ (w : ℕ) (K : Context w) (finish : Acceptance w)
    (Pending : List Plan → LocalParseSplice.Patch → ℕ → Tokens → Tokens → Config w → Prop),
  Steps K finish Pending →
  ∀ ps edit j x y s,Pending ps edit j x y s → Schedule K finish (layersOf ps) edit j x y s (timeOf ps) (slackOf ps)
end DynApproxIdx.Main.NativeEditScheduleOfPlans


