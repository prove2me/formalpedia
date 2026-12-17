-- Prove2me | Definitions.hex_71.hex_dd.Def_P10MinimumSupport
-- name    : P10MinimumSupport
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-16T23:24:29.633208+00:00
-- url     : https://prove2.me/theorems/71dd2354-e5a7-5b78-988c-02905f7573af
-- title:
--   Counted minimum-degree support search
-- statement:
--   Let $\mathcal A$ be a finite family of subsets of $[n]$. The degree scan queries, for each $d=0,\ldots,n$, whether $\mathcal A$ contains a set of size $d$. If at least one query succeeds, a zero-restriction self-reduction extracts a set at the least successful degree. The stored counter charges one oracle query for each existence test. The model does not count the time required to answer an individual oracle query.
-- source:
--   P10 low-degree FBDD research: synthesis using the previously verified exact-size support extraction https://prove2.me/theorems/88f574f3-76c7-5e41-b67c-09c52c6a92a6 and minimum-weight ANF witness https://prove2.me/theorems/1fba2205-96f5-5f9b-a9d9-5cb1f5ad6f99 .

import Definitions.hex_63.hex_85.Def_P10ZeroGreedy
import Definitions.hex_25.hex_54.Def_P10AnfMinWeight

@[expose] public section

namespace P10MinimumSupport

/-- Scan supplied degrees, counting one exact-degree existence query per entry. -/
def scanDegrees {n : ℕ} (A : SparseBDD.Support n) : List ℕ → Finset ℕ × ℕ
  | [] => (∅, 0)
  | d :: ds =>
      let r := scanDegrees A ds
      (if (P10ZeroGreedy.degreeCandidates A d Finset.univ).Nonempty then
        insert d r.1 else r.1, r.2 + 1)

/-- Enumerate degrees and then extract a term of minimum degree.
The second component counts oracle calls, not ordinary bit operations. -/
def minimumSupport {n : ℕ} (A : SparseBDD.Support n) : Option (Finset (Fin n)) × ℕ :=
  let hits := scanDegrees A (List.range (n + 1))
  if h : hits.1.Nonempty then
    let degree := hits.1.min' h
    let r := P10ZeroGreedy.zeroRunCount A degree (List.finRange n) (Finset.univ, ∅)
    (some r.1.1, hits.2 + r.2)
  else (none, hits.2)

end P10MinimumSupport


