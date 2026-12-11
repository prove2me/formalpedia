-- Prove2me | Definitions.hex_3a.hex_05.Def_DynApproxIdx_Main_NativeRunIsolatedBuildQuantum
-- name    : DynApproxIdx_Main_NativeRunIsolatedBuildQuantum
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-11T00:52:27.872567+00:00
-- url     : https://prove2.me/theorems/3a05e049-4829-5001-8a2a-34993cf90c76
-- title:
--   Resume a paused build without changing other job regions
-- statement:
--   A true word-RAM build quantum consumes its exact source credit and preserves every other job’s disjoint heap region.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_ea.hex_ed.Def_DynApproxIdx_Main_NativeIsolatedStaticSource

namespace DynApproxIdx.Main.NativeRunIsolatedBuildQuantum
open DynBrooks RangeTree.RAM
open NativeIsolatedStaticSource (Reads live resident)
open NativeSharedBuildStep (Op accessible)
open NativeRunBuildQuantum (block ticks)

def Spec : Prop :=
  ∀ (w f steps progress credit pc : ℕ) (A : Set ℕ) (Q P : Program) (ops : List NativeSharedBuildStep.Op)
    (η ω : ℕ → BitVec w) (s c : Config w),Reads f steps A Q ops η s →
    progress ≤ steps → resident f A (view c) (run Q η s progress) → (c.mem 63).toNat=f →
    2*credit < 2^w → (c.mem 11).toNat=credit → c.pc=pc → At P pc ((block ops).code pc) →
    ∃ (cost : ℕ),cost ≤ ticks ops credit ∧ let d:=run P ω c cost
      let used:=min credit (steps-progress)
      d.pc=pc+(block ops).size ∧ (d.mem 11).toNat=credit-used ∧
      resident f A (view d) (run Q η s (progress+used)) ∧ (d.mem 63).toNat=f ∧
      (∀i,accessible f i → i∉A → d.mem i=c.mem i) ∧
      (∀i<cost,¬IsCompleted P (run P ω c i)) ∧ ∀i≤cost,(run P ω c i).coinPos=c.coinPos
end DynApproxIdx.Main.NativeRunIsolatedBuildQuantum


