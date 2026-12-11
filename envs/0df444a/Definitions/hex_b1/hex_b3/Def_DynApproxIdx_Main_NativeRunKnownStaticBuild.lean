-- Prove2me | Definitions.hex_b1.hex_b3.Def_DynApproxIdx_Main_NativeRunKnownStaticBuild
-- name    : DynApproxIdx_Main_NativeRunKnownStaticBuild
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T23:53:17.041302+00:00
-- url     : https://prove2.me/theorems/b1b38a9d-903b-51c1-ad20-6fc8b7e73201
-- title:
--   Resume a verified static build for exactly its remaining credit
-- statement:
--   A physically paused static build runs the smaller of the available credit and the remaining verified source instructions. The returned state resumes the same ordinary word-RAM trace.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_48.hex_73.Def_DynApproxIdx_Main_NativeBuildSourceTrace

namespace DynApproxIdx.Main.NativeRunKnownStaticBuild
open DynBrooks RangeTree.RAM
open NativeBuildSourceTrace (Encodes Represents)
open NativeSharedBuildStep (accessible)
open NativeRunBuildQuantum (block ticks)

structure Source {w : ℕ} (f steps : ℕ) (Q : Program) (ops : List NativeSharedBuildStep.Op)
    (η : ℕ → BitVec w) (s : Config w) : Prop where
  frame : 128 ≤ f ∧ f+129 < 2^w
  ceiling : 2*(ops.length+1) < 2^w
  codes : Encodes Q ops
  final : (run Q η s steps).pc=ops.length
  earlier : ∀j<steps,(run Q η s j).pc<ops.length
  ready : ∀j<steps,∀o : NativeSharedBuildStep.Op,ops[(run Q η s j).pc]?=some o →
    (∀i∈o.regs,i < 128) ∧ (∀p∈o.jumps,p < 2^w) ∧
    ∀r,o.indirect=some r → accessible f ((run Q η s j).mem r).toNat

def Spec : Prop :=
  ∀ (w f steps progress credit pc : ℕ) (Q P : Program) (ops : List NativeSharedBuildStep.Op)
    (η ω : ℕ → BitVec w) (s c : Config w),Source f steps Q ops η s →
    progress ≤ steps → Represents f (view c) (run Q η s progress) → (c.mem 63).toNat=f →
    2*credit < 2^w → (c.mem 11).toNat=credit → c.pc=pc → At P pc ((block ops).code pc) →
    ∃ (cost : ℕ),cost ≤ ticks ops credit ∧ let d:=run P ω c cost
      let used:=min credit (steps-progress)
      d.pc=pc+(block ops).size ∧ (d.mem 11).toNat=credit-used ∧
      Represents f (view d) (run Q η s (progress+used)) ∧ (d.mem 63).toNat=f ∧
      (∀i<cost,¬IsCompleted P (run P ω c i)) ∧ ∀i≤cost,(run P ω c i).coinPos=c.coinPos
end DynApproxIdx.Main.NativeRunKnownStaticBuild


