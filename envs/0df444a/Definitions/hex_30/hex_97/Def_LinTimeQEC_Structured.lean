-- Prove2me | Definitions.hex_30.hex_97.Def_LinTimeQEC_Structured
-- name    : LinTimeQEC_Structured
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T07:23:59.972703+00:00
-- url     : https://prove2.me/theorems/30972865-3abb-5b7e-852f-08e3b159a1ae
-- title:
--   Structured bipartite graphs (Definition 6.2) and β-duplication
-- statement:
--   **Definition 6.2.** A $(k,D)$-biregular bipartite graph $G$ between $V$ and $M$ ($V$-degree $k$, $M$-degree $D$) is a **structured bipartite graph** if
--   (1) $M=\bigsqcup_{a\in[k]}M_a$ with each $v\in V$ having exactly one neighbour in each $M_a$;
--   (2) each $u\in M$ has an injective $\mathrm{Nbr}_u:[D]\to V$ onto its neighbourhood;
--   (3) there is $s\in\mathbb N$, $s\ge1$, such that for all distinct $a,b\in[k]$ there are $r=r(a,b)$ special sets $Q_1,\dots,Q_r$ partitioning $[D]$, each of size in $[D/(2s),2D/s]$, such that every $u\in M_a$ has distinct $v_1,\dots,v_r\in M_b$ with $N(u)\cap N(v_i)=\mathrm{Nbr}_u(Q_i)$ and $N(u)\cap N(v')=\emptyset$ for every other $v'\in M_b$.
--
--   **β-duplication** (p. 35): the graph on $V'=V_1\cup\dots\cup V_\beta$ (copies of $V$) and $M'=M$ with each $G'[V_i,M]$ a copy of $G$.
--
--   **Formalization Note** "for all other $v'\in M$" is read as $v'\in M_b$: for $v'=u$ or $v'\in M_c$, $c\ne a,b$, the intersection is generally nonempty (each $v$ has a neighbour in every $M_c$), so the printed "M" cannot be meant literally. $s\ge1$ because the part sizes divide by $s$.
-- source:
--   arXiv:2603.04543v2, Definition 6.2 and Section 6.2.1, p. 35

import Mathlib

set_option autoImplicit false

/-!
Structured bipartite graphs and β-duplication (Wills, Lin, Zhang, Hsieh,
arXiv:2603.04543v2, Definition 6.2 and the paragraph before Proposition 6.1, p. 35).
-/

namespace LinTimeQEC

/-- **Definition 6.2 (Structured bipartite graph).** The bipartite graph `adj` between `V`
and `M` (`adj v u`: an edge `v — u`) is a `(k, D)`-biregular structured bipartite graph:

* it is `(k, D)`-biregular: every `v ∈ V` has `k` neighbours, every `u ∈ M` has `D`;
* (1) `M = ⊔_{a ∈ [k]} M_a` (given by `part`) with every `v ∈ V` having exactly one neighbour
  in each `M_a`;
* (2) every `u ∈ M` has an injective ordering `Nbr_u : [D] → V` of its neighbours;
* (3) there is `s ≥ 1` such that for all distinct `a, b ∈ [k]` there are `r = r(a,b)` special
  sets partitioning `[D]` (given by `Qp : [D] → [r]`), each of size in `[D/(2s), 2D/s]`, such
  that every `u ∈ M_a` has distinct `v_1, …, v_r ∈ M_b` with `N(u) ∩ N(v_i) = Nbr_u(Q_i)` and
  `N(u) ∩ N(v′) = ∅` for every other `v′ ∈ M_b`. -/
def IsStructured {V M : Type} [Fintype V] [Fintype M] [DecidableEq V] [DecidableEq M]
    (adj : V → M → Bool) (k D : ℕ) : Prop :=
  (∀ v, (Finset.univ.filter fun u => adj v u = true).card = k) ∧
  (∀ u, (Finset.univ.filter fun v => adj v u = true).card = D) ∧
  ∃ part : M → Fin k,
    (∀ v (a : Fin k), (Finset.univ.filter fun u => adj v u = true ∧ part u = a).card = 1) ∧
    ∃ nbr : M → Fin D → V,
      (∀ u, Function.Injective (nbr u)) ∧ (∀ u v, adj v u = true ↔ ∃ i, nbr u i = v) ∧
      ∃ s : ℕ, 0 < s ∧ ∀ a b : Fin k, a ≠ b →
        ∃ (r : ℕ) (Qp : Fin D → Fin r),
          (∀ i : Fin r, (D : ℝ) / (2 * s) ≤ ((Finset.univ.filter fun x => Qp x = i).card : ℝ) ∧
            ((Finset.univ.filter fun x => Qp x = i).card : ℝ) ≤ 2 * D / s) ∧
          ∀ u, part u = a →
            ∃ w : Fin r → M, Function.Injective w ∧ (∀ i, part (w i) = b) ∧
              (∀ i v, (adj v u = true ∧ adj v (w i) = true) ↔ ∃ x, Qp x = i ∧ nbr u x = v) ∧
              ∀ u', part u' = b → u' ∉ Set.range w → ∀ v, ¬ (adj v u = true ∧ adj v u' = true)

/-- The β-duplication of a bipartite graph `G = (V, M)` (p. 35): vertex sets
`V′ = V_1 ∪ ⋯ ∪ V_β` (here `Fin β × V`) and `M`, each `G′[V_i, M]` a copy of `G`. -/
def duplicate {V M : Type} (β : ℕ) (adj : V → M → Bool) : Fin β × V → M → Bool :=
  fun v u => adj v.2 u

end LinTimeQEC


