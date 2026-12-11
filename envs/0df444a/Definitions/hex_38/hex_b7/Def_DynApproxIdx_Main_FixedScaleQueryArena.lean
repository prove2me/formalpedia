-- Prove2me | Definitions.hex_38.hex_b7.Def_DynApproxIdx_Main_FixedScaleQueryArena
-- name    : DynApproxIdx_Main_FixedScaleQueryArena
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-11T00:12:04.811432+00:00
-- url     : https://prove2.me/theorems/38b7cc97-6aea-5b97-bcc7-9f4788968c85
-- title:
--   Lay out the transient query arenas around the permanent index
-- statement:
--   The transient query has disjoint sampler, journal, source, companion and relay ranges, with physical addressing derived from the permanent scale.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_48.hex_84.Def_DynApproxIdx_Main_NativePermanentEditLayout
import Definitions.hex_dc.hex_8c.Def_DynApproxIdx_Main_NativeRetainSeparatedQueryLayer

namespace DynApproxIdx.Main.FixedScaleQueryArena
open RangeTree.RAM
open TemporarySideJournal (Planes Layout)
open NativePermanentEditLayout (inverse)
open FixedScaleController (sidePlane)
open NativeMeasuredSplice (Arena Enough)
open MeasuredSpliceCompanion (base)
open NativeNumericFormation (Pass)

def work (U N level : ℕ) := 69*U+level*N
def packets (U N H : ℕ) := work U N (H+1)
def tempSide (U H N level : ℕ) := inverse U H+5*U+2*level*N
def planes (U H N level round : ℕ) : Planes :=
  ⟨sidePlane U round,sidePlane U round+U,tempSide U H N level,tempSide U H N level+N⟩
def journal (U H : ℕ) := inverse U H+6*U
def top (U H : ℕ) := inverse U H+8*U
def limit (U H : ℕ) := inverse U H+9*U
def companion (U H : ℕ) : Pass → ℕ
  | .runs => 2*limit U H
  | .pairs => 36*limit U H
def jobs (U H : ℕ) := 70*limit U H
def directory (U H : ℕ) := 72*limit U H
def widthPlane (U H : ℕ) := 74*limit U H
def sourceA (U H : ℕ) := 76*limit U H
def sourceB (U H : ℕ) := 78*limit U H
def frame (U H : ℕ) := 80*limit U H
def arena (R B U H depth : ℕ) (next : Pass) : Arena :=
  ⟨R,B,limit U H,companion U H next,jobs U H,depth⟩

def Spec : Prop :=
  ∀ (R B U H N depth level round : ℕ),256 ≤ U → 16*(H+1)*N ≤ U → level ≤ H → round ≤ H →
    frame U H+32 < R → B < R → depth+1 < R →
    let p:=planes U H N level round
    Layout R N (journal U H) p ∧
    128 ≤ work U N level ∧ work U N level+N ≤ packets U N H ∧
    packets U N H+3*N ≤ p.persistentSide ∧
    journal U H+2*(H+1)*N ≤ top U H ∧
    (p.persistentSide+N ≤ top U H ∧ p.persistentFlag+N ≤ top U H ∧
      p.querySide+N ≤ top U H ∧ p.queryFlag+N ≤ top U H) ∧
    (∀next,Enough (arena R B U H depth next)) ∧
    jobs U H+limit U H ≤ directory U H ∧ directory U H+5*(H+1) ≤ widthPlane U H ∧
    widthPlane U H+N ≤ sourceA U H ∧ sourceA U H+U ≤ sourceB U H ∧ sourceB U H+U ≤ frame U H
end DynApproxIdx.Main.FixedScaleQueryArena


