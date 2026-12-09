-- Prove2me | Definitions.hex_6e.hex_89.Def_DynApproxIdx_Main_ErrataQueryWork
-- name    : DynApproxIdx_Main_ErrataQueryWork
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T16:44:57.461137+00:00
-- url     : https://prove2.me/theorems/6e89515e-e10c-5f71-bc58-778ed29909f2
-- title:
--   Search-tree job count of the batched edit and substitution index
-- statement:
--   Every Hamming and edit prefix search returns at most as many terminal intervals as the number of its actual search and reporting jobs. For every dictionary and query, if both the error budget and the binary dictionary rank are at most L, the job count times k! is at most 108^k L^k. This count includes continuation nodes and whole-group reports, including on empty dictionaries.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 8, Fact 8.2 and Corollary 6.10, query complexity.

import Definitions.hex_9d.hex_91.Def_DynApproxIdx_Main_ErrataSpine
import Definitions.hex_f2.hex_2d.Def_DynApproxIdx_Main_ErrataRankBudget
namespace DynApproxIdx.Main.ErrataQueryWork
open ErrataDivergence BatchedErrata ErrataBuckets ErrataSpine

/-- Count the actual search nodes and reporting or terminal jobs, treating the
static dictionary associated with a handle as already prepared. -/
def jobsLayer (substitutions : Bool) (lower : Word → List Entry → ℕ) :
    ℕ → Word → List Entry → ℕ
  | 0,_,_ => 1
  | f+1,p,xs =>
    1+((requestsFor substitutions (MajorityReference.heavy (xs.map Prod.snd)) p xs).map
      (fun c => match c with
        | .all _ => 1
        | .less q ys => lower q ys
        | .same q ys => jobsLayer substitutions lower f q ys)).sum

def jobs (substitutions : Bool) : ℕ → Word → List Entry → ℕ
  | 0,_,_ => 1
  | k+1,p,xs => jobsLayer substitutions (jobs substitutions k) p.length p xs

/-- An upper bound uniform over query strings, indexed by error budget and dictionary rank. -/
def bound : ℕ → ℕ → ℕ
  | 0,_ => 1
  | k+1,j => 1+26*ErrataRankCharge.reserve (bound k) (j+3)
end DynApproxIdx.Main.ErrataQueryWork


