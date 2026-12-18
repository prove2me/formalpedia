-- Prove2me | Definitions.hex_32.hex_4f.Def_EFXMultigraph_CaseDProps
-- name    : EFXMultigraph_CaseDProps
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-18T06:45:41.93149+00:00
-- url     : https://prove2.me/theorems/324ff4b2-a544-544c-93d1-db2ec52802b0
-- title:
--   Main case D: the conditions of Lemmas E.1, E.5, E.8, E.9 and Corollary E.6
-- statement:
--   Named conditions of the case analysis of main case D (Appendix E of the paper). Throughout, $X$ is an allocation in main case D with the notation of Appendix E: the root $p$ resents $q_1,\dots,q_k$ (sorted increasingly by $v_p(a_{p,q_i})$, $q = q_k$, $d = k-1$), and the remaining agents are $r_1,\dots,r_\ell$; $\hat X$ denotes an allocation obtained from $X$ by Update D (Definition E.2), i.e. $\hat X_p = a_{p,q}$ and $\hat X_q = \mathrm{Choose}(q)$.
--
--   1. **E.1 condition** (conclusion of Lemma E.1): for all $1 < i \le k$,
--   $$a_{q_i,p} \succeq_{q_i} b_{p,q_i} \cup A_{q_i}(X).$$
--   2. **E.5 condition** (conclusion of Lemma E.5): every non-resented agent $x \ne p$ holds $X_x = a_{x,q}$, and after every execution of Update D, agent $q$ resents all of $r_1,\dots,r_\ell$ and $p$.
--   3. **Dual condition** (third and fourth items of Corollary E.6): after every execution of Update D,
--   $$a_{r_j,q} \succeq_{r_j} b_{q,r_j} \cup A_{r_j}(\hat X) \quad (1 < j \le \ell), \qquad a_{p,q} \succeq_p b_{q,p} \cup A_p(\hat X).$$
--   4. **E.8 inequality** (conclusion of Lemma E.8), for $r_1$:
--   $$a_{r_1,q} \cup b_{p,r_1} \cup \bigcup_{i \in [d]} b_{q_i,r_1} \succ_{r_1} b_{q,r_1} \cup a_{r_1,p} \cup \bigcup_{i \in [d]} a_{r_1,q_i}.$$
--   5. **E.9 inequality** (conclusion of Lemma E.9), for $q_1$ and $q_d$:
--   $$b_{p,q_1} \cup a_{q_1,q_d} \cup a_{q_1,q} \preceq_{q_1} a_{q_1,p} \cup b_{q_d,q_1} \cup b_{q,q_1}.$$
--
--   These conditions name the successive reductions of Appendix E: each lemma of the appendix either constructs a complete EFX allocation or establishes the next condition, and Lemmas E.10 and E.13 conclude under all of them.
--
--   **Formalization Note** Indices are 0-based: the paper's $q_i$ is `q (i-1)`, $q = q_k$ is `q (Fin.last d)`, $r_j$ is `r (j-1)`. The E.8 and E.9 inequalities are stated as vacuous when $\ell = 0$, respectively $d = 0$; conditions about $\hat X$ quantify over all tie-breakings of Choose.
-- source:
--   Afshinmehr, Ashuri, Mahmoudkhan, Mehlhorn, Shahrezaei, EFX Allocations Exist on Multi-Graphs, arXiv:2606.18665v1, https://arxiv.org/abs/2606.18665, Appendix E: Lemma E.1 (p. 46), Lemma E.5 (p. 48), Corollary E.6 (p. 49), Lemma E.8 (p. 51), Lemma E.9 (p. 51)

import Mathlib
import Definitions.hex_0a.hex_83.Def_EFXMultigraph_Model
import Definitions.hex_01.hex_93.Def_EFXMultigraph_UnitBundles
import Definitions.hex_1f.hex_23.Def_EFXMultigraph_ResentGraph
import Definitions.hex_bb.hex_43.Def_EFXMultigraph_Dumping
import Definitions.hex_3c.hex_47.Def_EFXMultigraph_MainCases

set_option autoImplicit false

open Classical

namespace EFXMultigraph

/-! # The conditions of the case analysis of main case D (Appendix E, pp. 46–56)

Notation of Appendix E (`CaseDSetup`): root `p` resenting `q 0, …, q d` (sorted increasingly by
`v_p(a_{p,·})`, `q (Fin.last d)` is the paper's `q = q_k`), the other agents `r 0, …, r (l-1)`. -/

variable {n m : ℕ} {I : MultigraphInstance n m}

section

variable (U : UnitBundles I)

/-- The conclusion of **Lemma E.1** (p. 46): for all `1 < i ≤ k`,
`a_{q_i,p} ⪰_{q_i} b_{p,q_i} ∪ A_{q_i}(X)` (the paper's `q_i` is `q (i-1)`). -/
def CaseDE1Prop (X : Alloc n m) (p : Fin n) (d : ℕ) (q : Fin (d + 1) → Fin n) : Prop :=
  ∀ i : Fin (d + 1), 1 ≤ i.val →
    I.v (q i) (U.b p (q i) ∪ Aset U X (q i)) ≤ I.v (q i) (U.a (q i) p)

/-- The conclusion of **Lemma E.5** (p. 48): every non-resented agent `x ≠ p` holds
`a_{x,q_k}`, and after Update D (any tie-breaking), `q = q_k` resents all of `r_1, …, r_ℓ, p`. -/
def CaseDE5Prop (X : Alloc n m) (p : Fin n) (d : ℕ) (q : Fin (d + 1) → Fin n) (l : ℕ)
    (r : Fin l → Fin n) : Prop :=
  (∀ x, ¬ IsResented U X x → x ≠ p → X x = U.a x (q (Fin.last d))) ∧
  ∀ Xhat, UpdateDResult U X p (q (Fin.last d)) Xhat →
    (∀ j, Resents U Xhat (q (Fin.last d)) (r j)) ∧ Resents U Xhat (q (Fin.last d)) p

/-- The dual conditions of **Corollary E.6** (third and fourth items, p. 49): after Update D
(any tie-breaking), `a_{r_j,q} ⪰_{r_j} b_{q,r_j} ∪ A_{r_j}(X̂)` for `1 < j ≤ ℓ`, and
`a_{p,q} ⪰_p b_{q,p} ∪ A_p(X̂)` (the paper's `r_j` is `r (j-1)`). -/
def CaseDDualProp (X : Alloc n m) (p : Fin n) (d : ℕ) (q : Fin (d + 1) → Fin n) (l : ℕ)
    (r : Fin l → Fin n) : Prop :=
  ∀ Xhat, UpdateDResult U X p (q (Fin.last d)) Xhat →
    (∀ j : Fin l, 1 ≤ j.val →
      I.v (r j) (U.b (q (Fin.last d)) (r j) ∪ Aset U Xhat (r j)) ≤
        I.v (r j) (U.a (r j) (q (Fin.last d)))) ∧
    I.v p (U.b (q (Fin.last d)) p ∪ Aset U Xhat p) ≤ I.v p (U.a p (q (Fin.last d)))

/-- The strict inequality of **Lemma E.8** (p. 51) for `r_1` (`r 0`):
`a_{r_1,q} ∪ b_{p,r_1} ∪ ⋃_{i ∈ [d]} b_{q_i,r_1} ≻_{r_1} b_{q,r_1} ∪ a_{r_1,p} ∪ ⋃_{i ∈ [d]} a_{r_1,q_i}`
(vacuous when `ℓ = 0`). -/
def CaseDE8Ineq (X : Alloc n m) (p : Fin n) (d : ℕ) (q : Fin (d + 1) → Fin n) (l : ℕ)
    (r : Fin l → Fin n) : Prop :=
  ∀ j : Fin l, j.val = 0 →
    I.v (r j) (U.b (q (Fin.last d)) (r j) ∪ U.a (r j) p ∪
        (Finset.univ : Finset (Fin d)).biUnion (fun i => U.a (r j) (q i.castSucc))) <
      I.v (r j) (U.a (r j) (q (Fin.last d)) ∪ U.b p (r j) ∪
        (Finset.univ : Finset (Fin d)).biUnion (fun i => U.b (q i.castSucc) (r j)))

/-- The inequality of **Lemma E.9** (p. 51) for `q_1` (`q 0`) and `q_d` (`q (d-1)`):
`b_{p,q_1} ∪ a_{q_1,q_d} ∪ a_{q_1,q} ⪯_{q_1} a_{q_1,p} ∪ b_{q_d,q_1} ∪ b_{q,q_1}`
(vacuous when `d = 0`). -/
def CaseDE9Ineq (X : Alloc n m) (p : Fin n) (d : ℕ) (q : Fin (d + 1) → Fin n) : Prop :=
  ∀ i : Fin (d + 1), i.val + 1 = d →
    I.v (q 0) (U.b p (q 0) ∪ U.a (q 0) (q i) ∪ U.a (q 0) (q (Fin.last d))) ≤
      I.v (q 0) (U.a (q 0) p ∪ U.b (q i) (q 0) ∪ U.b (q (Fin.last d)) (q 0))

end

end EFXMultigraph


