-- Prove2me | Definitions.hex_73.hex_ac.Def_DynApproxIdx_Main_NativeBridgedPublishPlan
-- name    : DynApproxIdx_Main_NativeBridgedPublishPlan
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-11T01:16:30.284687+00:00
-- url     : https://prove2.me/theorems/73ac7f94-966d-532d-9604-fb65dd4b925f
-- title:
--   Realize the publication plan in the fixed-scale bands
-- statement:
--   The actual fixed-scale addresses satisfy the side, descriptor, width, directory, and successor write bounds.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_b5.hex_1a.Def_DynApproxIdx_Main_NativeBindBridgedQueryLayout
import Definitions.hex_72.hex_2f.Def_DynApproxIdx_Main_NativePublishBridgedQueryLayer

namespace DynApproxIdx.Main.NativeBridgedPublishPlan
open RangeTree.RAM
open OrderedNameTable (Table count)
open NumericParsePass (pack)
open NativeNumericFormation (Pass items wordsAt)
open NativeNumericBatch (wordCharge)
open NativeReplacementTree (namedRows)
open NativeCompiledParseEdit (allocated)
open NativePatchRelay (widthPlane)
open FixedScaleQueryArena
open NativeRunAndPublishQueryLayer (Plan Successor turn)
open NativeBindBridgedQueryLayout (high buffers rawEnd)

def successor (U H j : ℕ) (mode : Pass) : Successor :=
  ⟨directory U H,j+1,FixedScaleQueryArena.widthPlane U H,buffers U H (turn mode),rawEnd U H (turn mode)⟩

def Spec : Prop :=
  ∀ (σ B U H N j depth lo journalAt : ℕ) (mode : Pass) (width : ℕ→ℕ) (side : ℕ→Bool)
    (xs : List ℕ) (t : Table) (L : List ParseSymbol) (s : NatState),
    256 ≤ U → 16*(H+1)*N ≤ U → j < H → frame U H+32 < cap σ → B < cap σ → depth+1 < cap σ →
    L.length+xs.length ≤ N → 9*xs.length ≤ U →
    let rs:=items mode side xs
    let ids:=(pack t rs).1
    let a:=arena (cap σ) B U H depth (turn mode)
    let p:=planes U H N j (j/2)
    let b:=successor U H j mode
    rs.length≤xs.length → ids.length≤rs.length → (∀id∈ids,id<N) → FixedScaleQueryArena.top U H ≤ lo →
    journal U H ≤ journalAt → journalAt+2*ids.length ≤ FixedScaleQueryArena.top U H →
    (∀nextSide : ℕ→Bool,lo+wordCharge (count t+xs.length)*xs.length+
      allocated none 0 0 width nextSide (namedRows t rs) ≤ a.limit) →
    s.mem (frame U H)=high U H N j → s.mem (frame U H+1)=a.C →
    wordsAt s.mem (frame U H+17) [FixedScaleController.rowAddress b.D b.row,rawEnd U H mode,b.widthBase,b.nextSource,b.nextLimit] →
    NativePatchRelay.widthPlane b.widthBase s.mem L →
    NativeRetainBridgedQueryLayer.Layout lo (rawEnd U H mode) (frame U H) N (packets U N H) (work U N j)
      (high U H N j) journalAt a p rs.length ids.length ∧
    Plan σ lo (frame U H) (rawEnd U H mode) N (packets U N H) (high U H N j) journalAt
      a p b mode width side xs t L s ∧ a.jobs ≤ b.widthBase ∧
    ∀ (trace : NativeAllQuerySides.Final), (∀i∈trace.log,∃id<N,i=p.querySide+id ∨ i=p.queryFlag+id) →
      trace.log.length ≤ 2*ids.length →
      ∀i<L.length,∀names ≤ wordCharge (count t+xs.length)*xs.length,∀nodes,
        lo+names+nodes ≤ a.limit →
        NativeRetainBridgedQueryLayer.Protected lo names nodes (rawEnd U H mode) (frame U H) (packets U N H) (work U N j)
          (high U H N j) journalAt a ids rs.length trace (b.widthBase+i)
end DynApproxIdx.Main.NativeBridgedPublishPlan


