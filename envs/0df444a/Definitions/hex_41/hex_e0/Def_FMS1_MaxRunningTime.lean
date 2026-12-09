-- Prove2me | Definitions.hex_41.hex_e0.Def_FMS1_MaxRunningTime
-- name    : FMS1_MaxRunningTime
-- status  : Definition
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T00:49:36.424116+00:00
-- url     : https://prove2.me/theorems/41e0f488-64bc-5b73-8c51-93f04c6002ab
-- title:
--   Maximum running time $M_H(n)$ of the $H$-bootstrap process
-- statement:
--   Let $H$ be a fixed graph and $n \in \mathbb N$. For a starting graph $G$, let $\tau_H(G)$ be the running time of the $H$-bootstrap percolation process on $G$, i.e. the least $t \ge 0$ with $G_t = G_{t+1}$. Then $M_H(n)$ is the maximum running time of the $H$-bootstrap process over all choices of starting graph $G$ with $n$ vertices:
--
--   $$
--   M_H(n) := \max_{|V(G)| = n} \tau_H(G).
--   $$
--
--   This is the extremal function studied in the paper (posed by Bollobás); for example $M_{K_3}(n) = \lceil \log_2(n-1) \rceil$ and $M_{K_4}(n) = n - 3$ for $n \ge 3$.
--
--   **Formalization Note** "All graphs with $n$ vertices" is represented by all simple graphs on the fixed vertex set $\mathrm{Fin}\,n = \{0, 1, \dots, n-1\}$ (the paper itself regards all graphs of the process as subgraphs of $K_n$); that this gives the same number as ranging over $n$-vertex graphs on arbitrary vertex sets rests on the invariance of $\tau_H$ under relabelling, which is not part of this definition. `FMS1.maxRunningTime H n` is the maximum (`Finset.sup'`) of `FMS1.runningTime H G` over the finite, nonempty set of simple graphs $G$ on `Fin n`, so it is attained. It is defined for every $n \in \mathbb N$ including $n = 0$, where the only graph is the empty graph and $M_H(0) = 0$.
-- source:
--   D. Fabian, P. Morris, T. Szabó, "Slow graph bootstrap percolation I: Cycles", arXiv:2308.00498v3, https://arxiv.org/abs/2308.00498v3, Definition 1.1 (def:maxruntime), main.tex l.143–146.

import Definitions.hex_69.hex_08.Def_FMS1_RunningTime

/-!
# The maximum running time `M_H(n)`

Source: Definition 1.1, main.tex l.143–146 (def:maxruntime):
"For `n ∈ ℕ`, we define `M_H(n)` to be the maximum running time of the `H`-bootstrap process over
all choices of starting graph `G` with `n` vertices, that is, `M_H(n) := max_{|V(G)| = n} τ_H(G)`."

The family of "all graphs with `n` vertices" is represented by all simple graphs on the fixed
`n`-element vertex type `Fin n` (the paper itself regards such graphs as subgraphs of `K_n`,
l.238). That this gives the same number as ranging over all `n`-vertex graphs on any vertex type
rests on the invariance of `τ_H` under relabelling of vertices, which is a separate lemma.
-/

namespace FMS1

open SimpleGraph

variable {W : Type*}

/-- `M_H(n)`, the maximum running time of the `H`-bootstrap process over all starting graphs with
`n` vertices (Definition 1.1, main.tex l.143–146): the largest value of `τ_H(G)`
(`FMS1.runningTime H G`) as `G` ranges over all simple graphs on the vertex set `Fin n`.
This is a genuine maximum: there are finitely many such graphs and at least one (the empty graph),
so the maximum `Finset.sup'` is taken over a finite nonempty set and is attained.
For `n = 0` the only graph is the empty graph on no vertices, whose process never changes, so
`M_H(0) = 0`. -/
noncomputable def maxRunningTime (H : SimpleGraph W) (n : ℕ) : ℕ :=
  (Finset.univ : Finset (SimpleGraph (Fin n))).sup' Finset.univ_nonempty
    (fun G => runningTime H G)

end FMS1


