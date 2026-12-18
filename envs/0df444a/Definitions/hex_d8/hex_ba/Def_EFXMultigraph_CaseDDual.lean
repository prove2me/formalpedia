-- Prove2me | Definitions.hex_d8.hex_ba.Def_EFXMultigraph_CaseDDual
-- name    : EFXMultigraph_CaseDDual
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-18T06:49:14.470564+00:00
-- url     : https://prove2.me/theorems/d8bae480-7f78-5b8a-90e4-9a63c095fd2e
-- title:
--   Main case D: the dual condition (Corollary E.6, items 3–4)
-- statement:
--   The *dual condition* of main case D: the third and fourth items of Corollary E.6, with the sets $A_{r_j}(\hat X)$ and $A_p(\hat X)$ written out explicitly as in the corollary.
--
--   Let $X$ be an allocation in main case D with the notation of Appendix E: the root $p$ resents $q_1,\dots,q_k$ ($q = q_k$, $d = k-1$), and the remaining agents are $r_1,\dots,r_\ell$. For unit bundles $a_{i,j}$, $b_{j,i}$ the condition states:
--
--   1. for every $1 < j \le \ell$,
--   $$a_{r_j,q} \succeq_{r_j} b_{q,r_j} \cup \bigcup_{u \ne r_j, q} a_{r_j,u};$$
--   2. for the root $p$,
--   $$a_{p,q} \succeq_p b_{q,p} \cup \bigcup_{j\in[\ell]} a_{p,r_j} \cup \bigcup_{i \in [d]} b_{q_i,p}.$$
--
--   In the paper these inequalities are obtained by applying Lemma E.1 to the allocation $\hat X$ produced by Update D (the duality between $X$ and $\hat X$), where the right-hand sides equal $b_{q,r_j} \cup A_{r_j}(\hat X)$ and $b_{q,p} \cup A_p(\hat X)$. They are used in Lemmas E.8, E.10 and E.13.
--
--   **Formalization Note** Indices are 0-based (`r j` is $r_{j+1}$, `q (Fin.last d)` is $q$). Writing the sets explicitly makes the condition independent of how ties are broken by Choose in Update D.
-- source:
--   Afshinmehr, Ashuri, Mahmoudkhan, Mehlhorn, Shahrezaei, EFX Allocations Exist on Multi-Graphs, arXiv:2606.18665v1, https://arxiv.org/abs/2606.18665, Appendix E, Corollary E.6 (p. 49), third and fourth items

import Mathlib
import Definitions.hex_0a.hex_83.Def_EFXMultigraph_Model
import Definitions.hex_01.hex_93.Def_EFXMultigraph_UnitBundles
import Definitions.hex_1f.hex_23.Def_EFXMultigraph_ResentGraph
import Definitions.hex_3c.hex_47.Def_EFXMultigraph_MainCases

set_option autoImplicit false

open Classical

namespace EFXMultigraph

variable {n m : ℕ} {I : MultigraphInstance n m}

section
variable (U : UnitBundles I)

/-- The third and fourth items of Corollary E.6 (arXiv:2606.18665v1, p. 49), with `A_{r_j}(X̂)` and
`A_p(X̂)` written out explicitly as in the corollary (so the condition does not depend on the
tie-breaking of `Choose` in Update D): for all `1 < j ≤ ℓ`,
`a_{r_j,q} ⪰_{r_j} b_{q,r_j} ∪ ⋃_{u ≠ r_j,q} a_{r_j,u}`, and
`a_{p,q} ⪰_p b_{q,p} ∪ ⋃_{j∈[ℓ]} a_{p,r_j} ∪ ⋃_{i∈[d]} b_{q_i,p}`.
Indices are 0-based: `r j` is the paper's `r_{j+1}`, `q (Fin.last d)` is `q = q_k`. -/
def CaseDDualExplicit (p : Fin n) (d : ℕ) (q : Fin (d + 1) → Fin n) (l : ℕ)
    (r : Fin l → Fin n) : Prop :=
  (∀ j : Fin l, 1 ≤ j.val →
    I.v (r j) (U.b (q (Fin.last d)) (r j) ∪
        (Finset.univ.filter fun u => u ≠ r j ∧ u ≠ q (Fin.last d)).biUnion (U.a (r j))) ≤
      I.v (r j) (U.a (r j) (q (Fin.last d)))) ∧
  I.v p (U.b (q (Fin.last d)) p ∪ (Finset.univ : Finset (Fin l)).biUnion (fun j => U.a p (r j)) ∪
      (Finset.univ : Finset (Fin d)).biUnion (fun i => U.b (q i.castSucc) p)) ≤
    I.v p (U.a p (q (Fin.last d)))

end

end EFXMultigraph


