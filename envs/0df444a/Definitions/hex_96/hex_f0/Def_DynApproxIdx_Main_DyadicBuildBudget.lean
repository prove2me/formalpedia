-- Prove2me | Definitions.hex_96.hex_f0.Def_DynApproxIdx_Main_DyadicBuildBudget
-- name    : DynApproxIdx_Main_DyadicBuildBudget
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T22:55:12.714453+00:00
-- url     : https://prove2.me/theorems/96f0f56e-50c8-5a52-9eda-e0c9d5c482a2
-- title:
--   Bound all dyadic block allocations and one build interval
-- statement:
--   Per-level storage for all blocks constructed over the workload is bounded by the birth count times the per-birth allocation charge. A block with a linear build budget finishes within one complete successor block at the uniform scheduler quota.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_8b.hex_57.Def_DynApproxIdx_Main_DyadicCatchup

namespace DynApproxIdx.Main.DyadicBuildBudget

def created (n level : ℕ) := n/2^level
def total (n levels : ℕ) (charge : ℕ → ℕ → ℕ) :=
  ∑ level∈Finset.range levels,∑ block∈Finset.range (created n level),charge level block

def remaining (work quantum ticks : ℕ) := work-quantum*ticks

def Spec : Prop :=
  (∀ (n levels per : ℕ) (charge : ℕ → ℕ → ℕ),
    (∀ level<levels,∀ block<created n level,charge level block≤per*2^level) →
    total n levels charge≤per*n*levels) ∧
  (∀ (n level block : ℕ),block<created n level ↔ (block+1)*2^level≤n) ∧
  (∀ (work quantum level block n : ℕ),work≤quantum*2^level →
    (block+2)*2^level≤n →
    remaining work quantum (n-(block+1)*2^level)=0) ∧
  ∀ (work quantum ticks : ℕ),remaining (remaining work quantum ticks) quantum 1=remaining work quantum (ticks+1)
end DynApproxIdx.Main.DyadicBuildBudget


