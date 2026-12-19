-- Prove2me | Definitions.hex_2d.hex_47.Def_AutobidInapprox_WelfareCspInstance
-- name    : AutobidInapprox_WelfareCspInstance
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-19T03:00:35.404135+00:00
-- url     : https://prove2.me/theorems/2d47e4b3-faab-5a8b-8e56-763a6f787316
-- title:
--   Theorem 4.9 reduction instance: label gadgets plus clause/incumbent gadgets
-- statement:
--   The reduction instance behind Theorem 4.9, the welfare version of the Section 4 reduction.
--
--   A label CSP has variables $z_1,\dots,z_d$ with labels from a finite set $\Sigma$ and a finite clause set $\mathcal C$. Each clause $C$ is a set of literals $(i,\sigma)$ and is satisfied when one of them holds. Given $\eta,K,\epsilon\ge0$ and a multiplier bound $M\ge1$, the instance has the following parts.
--
--   1. **Label assignment gadgets.** For each variable $i\in[d]$, a copy of the label assignment gadget (5) scaled by $\eta$. The label autobidders $(i,\sigma)$ value the shared item $(i,\star)$ at $\eta K$, their own item at $\eta M$, the other label items of the same variable at $\eta$, and all items of other gadgets at $0$.
--   2. **Clause gadgets (Table 5).** For each clause $C$, there is a clause autobidder $C$, an incumbent clause autobidder $J_C$, a clause item and an incumbent clause item, with values
--   $$
--   \begin{array}{c|cc}
--    & \text{clause item} & \text{incumbent clause item}\\\hline
--   C & 1+\epsilon & (1+\epsilon)/M\\
--   J_C & 0 & 1\\
--   (i,\sigma)\in C & 1/M & 0
--   \end{array}
--   $$
--   Every other autobidder values these two items at $0$, and $C$ and $J_C$ value all other items at $0$.
--
--   There are no reserve prices and no signals.
--
--   Compared with the revenue reduction of Theorem 4.5, the incumbent clause item converts the clause autobidder's surplus into welfare loss. An unsatisfied clause autobidder pays little for its clause item, so under the RoS constraint it can outbid the incumbent and capture the incumbent clause item, which it values only at $(1+\epsilon)/M$. A satisfied clause autobidder pays about $1$ and must leave that item to the incumbent, who values it at $1$.
--
--   **Formalization Note.** Autobidders are `(Fin d × L) ⊕ (ι × Fin 2)` and items are `(Fin d × Option L) ⊕ (ι × Fin 2)`: `(c, 0)` is the clause autobidder (resp. clause item) of clause `c`, `(c, 1)` the incumbent (resp. incumbent clause item). The values of each clause block coincide with `clauseGadget`.
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, Section 4.2 (p. 22, before Theorem 4.9: incumbent clause autobidder per clause as in Table 5), Section 4.1 (pp. 19-20), Table 5 (p. 16); proof of Theorem 4.9 (pp. 34-36)

import Mathlib
import Definitions.hex_36.hex_58.Def_AutobidInapprox_Gadgets

noncomputable section
open Classical

namespace AutobidInapprox

/-- **The reduction instance of Theorem 4.9** (arXiv:2602.09110v1, Section 4.2, p. 22, with the
clause interaction of Table 5). A label CSP has variables `i ∈ [d]` with labels in `L` and clauses
`c ∈ ι`, clause `c` given by its set of literals `cl c`. The instance consists of
* the `d` label assignment gadgets side by side, scaled by `η` (`labelGadgets d L η M K`): label
  autobidders `(i, σ)` and gadget items `(i, j)`;
* for every clause `c`, the clause autobidder `(c, 0)`, the incumbent clause autobidder `(c, 1)`, the
  clause item `(c, 0)` and the incumbent clause item `(c, 1)`, valued as in `clauseGadget`: the
  clause autobidder values its clause item `1 + ε` and its incumbent clause item `(1 + ε)/M`; the
  incumbent values the incumbent clause item `1`; every label active in `c` (`(i, σ) ∈ cl c`) values
  the clause item `1/M`; all other values are `0`.
Multiplier bound `M`, no reserve prices, no signals. -/
def wcspInstance (d : ℕ) (L ι : Type) (cl : ι → Finset (Fin d × L)) (η M K ε : ℝ) :
    Instance ((Fin d × L) ⊕ (ι × Fin 2)) ((Fin d × Option L) ⊕ (ι × Fin 2)) :=
  { val := fun i j =>
      match i, j with
      | Sum.inl p, Sum.inl q => (labelGadgets d L η M K).val p q
      | Sum.inl p, Sum.inr (c, k) => if k = 0 ∧ p ∈ cl c then 1 / M else 0
      | Sum.inr _, Sum.inl _ => 0
      | Sum.inr (c, a), Sum.inr (c', k) =>
          if c = c' then
            (if a = 0 then (if k = 0 then 1 + ε else (1 + ε) / M) else (if k = 0 then 0 else 1))
          else 0
    M := M
    reserve := fun _ => 0
    signal := fun _ _ => 0 }

end AutobidInapprox


