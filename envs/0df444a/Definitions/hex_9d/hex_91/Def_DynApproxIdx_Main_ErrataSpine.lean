-- Prove2me | Definitions.hex_9d.hex_91.Def_DynApproxIdx_Main_ErrataSpine
-- name    : DynApproxIdx_Main_ErrataSpine
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T16:42:20.142659+00:00
-- url     : https://prove2.me/theorems/9d91bbe0-5883-50cb-bcee-ac425837b80c
-- title:
--   Charged and continuing jobs in the two weighted errata search programs
-- statement:
--   Each batched edit or Hamming search emits at most one unchanged-budget child. For every monotone per-rank work function the sum charged to all other actual calls is at most twelve copies of the rank interval from the child to the original dictionary, allowing a two-rank shift. The unchanged-budget children are identical for the two searches.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 8, Fact 8.2, weighted edit and substitution search.

import Definitions.hex_7a.hex_0d.Def_DynApproxIdx_Main_ErrataRankCharge
import Definitions.hex_71.hex_89.Def_DynApproxIdx_Main_SubstitutionErrata
namespace DynApproxIdx.Main.ErrataSpine
open ErrataDivergence BatchedErrata ErrataBuckets ErrataRankCharge

/-- Cost of jobs which return or recurse at decreased budget. An unchanged-budget
job is accounted for by the next step on the same search path. -/
def score (F : ℕ → ℕ) : Call → ℕ
  | .less _ xs | .all xs => F (rank xs.length)
  | .same _ _ => 0

def continuing : Call → Option (Word × List Entry)
  | .same p xs => some (p,xs)
  | _ => none

def work (F : ℕ → ℕ) (cs : List Call) := (cs.map (score F)).sum
def childSize (cs : List Call) := ((cs.filterMap continuing).map fun z => z.2.length).sum
def allowance (F : ℕ → ℕ) (W D : ℕ) :=
  reserve (fun j => F (j+2)) (rank W+1) - reserve (fun j => F (j+2)) (rank D)
def requestsFor (substitutions : Bool) :=
  if substitutions then SubstitutionErrata.requests else batch
end DynApproxIdx.Main.ErrataSpine


