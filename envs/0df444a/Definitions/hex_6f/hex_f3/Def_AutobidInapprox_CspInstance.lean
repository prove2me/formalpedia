-- Prove2me | Definitions.hex_6f.hex_f3.Def_AutobidInapprox_CspInstance
-- name    : AutobidInapprox_CspInstance
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-19T02:33:02.007775+00:00
-- url     : https://prove2.me/theorems/6ff31c38-d06a-5a6e-a9d3-d41f7d7c1f7d
-- title:
--   Section 4.1 reduction instance: label gadgets plus clause items
-- statement:
--   The reduction instance of Section 4.1, used in the proofs of Theorems 4.5 and 4.9.
--
--   A label CSP has variables $z_1,\dots,z_d$, each taking a label from a finite set $\Sigma$, and a finite set $\mathcal C$ of clauses. A clause $C\in\mathcal C$ is a set of literals $(i,\sigma)$, read as "$z_i$ has label $\sigma$", and it is satisfied by an assignment when at least one of its literals holds:
--
--   $$
--   C \;=\; \bigvee_{(i,\sigma)\in C} z_{i,\sigma}.
--   $$
--
--   Given parameters $\eta, K, \epsilon \ge 0$ and a multiplier bound $M \ge 1$, the instance has the following autobidders and items.
--
--   1. **Label assignment gadgets.** For every variable $i\in[d]$ there is a copy of the label assignment gadget (5), scaled by $\eta$. The label autobidders $(i,\sigma)$, $\sigma\in\Sigma$, value the shared item $(i,\star)$ at $\eta K$, their own item $(i,\sigma)$ at $\eta M$, the other label items $(i,\sigma')$ at $\eta$, and all items of the other gadgets at $0$.
--   2. **Clause gadgets.** For every clause $C\in\mathcal C$ there is a clause autobidder $C$ and a clause item $C$. The clause autobidder values its own clause item at $1+\epsilon$ and every other item at $0$. A label autobidder $(i,\sigma)$ values the clause item $C$ at $1/M$ if $(i,\sigma)\in C$ (it is active in the clause), and at $0$ otherwise.
--
--   There are no reserve prices and no signals.
--
--   The label gadgets let at most one label per variable be "set" (multiplier near $M$), and a clause item collects revenue close to $1$ exactly when some active label is set. Revenue and welfare of the instance therefore track the number of clauses satisfied by a labeling.
--
--   **Formalization Note.** Autobidders are `(Fin d × L) ⊕ ι` and items are `(Fin d × Option L) ⊕ ι`, where `ι` indexes the clauses, `cl c` is the set of literals of clause `c`, and `none` is the shared item $(i,\star)$. The gadget block is `labelGadgets d L η M K`.
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, Section 4.1 (pp. 19-20: the label CSP, the label assignment gadget (5) of Section 3.1, and the clause autobidder interaction before Theorem 4.5); proof of Theorem 4.5 (pp. 32-33)

import Mathlib
import Definitions.hex_36.hex_58.Def_AutobidInapprox_Gadgets

noncomputable section
open Classical

namespace AutobidInapprox

/-- **The Section 4.1 reduction instance** (arXiv:2602.09110v1, p. 20, before Theorem 4.5). A label
CSP has variables `i ∈ [d]` with labels in `L` and clauses `c ∈ ι`, each clause given by the set
`cl c` of its literals `(i, σ)` ("`z_i` has label `σ`"). The instance consists of
* the `d` label assignment gadgets side by side, scaled by `η` (`labelGadgets d L η M K`):
  label autobidders `(i, σ)` and gadget items `(i, j)`;
* one clause autobidder and one clause item per clause `c`: the clause autobidder values its own
  clause item `1 + ε`, every label autobidder active in the clause (`(i, σ) ∈ cl c`) values that
  item `1/M`, and everybody else values it `0`; clause autobidders value no other item.
Multiplier bound `M`, no reserve prices, no signals. -/
def cspInstance (d : ℕ) (L ι : Type) (cl : ι → Finset (Fin d × L)) (η M K ε : ℝ) :
    Instance ((Fin d × L) ⊕ ι) ((Fin d × Option L) ⊕ ι) :=
  { val := fun i j =>
      match i, j with
      | Sum.inl p, Sum.inl q => (labelGadgets d L η M K).val p q
      | Sum.inl p, Sum.inr c => if p ∈ cl c then 1 / M else 0
      | Sum.inr _, Sum.inl _ => 0
      | Sum.inr c, Sum.inr c' => if c = c' then 1 + ε else 0
    M := M
    reserve := fun _ => 0
    signal := fun _ _ => 0 }

end AutobidInapprox


