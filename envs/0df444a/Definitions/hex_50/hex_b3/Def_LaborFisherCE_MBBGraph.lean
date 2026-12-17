-- Prove2me | Definitions.hex_50.hex_b3.Def_LaborFisherCE_MBBGraph
-- name    : LaborFisherCE_MBBGraph
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T19:38:27.63007+00:00
-- url     : https://prove2.me/theorems/50b32360-895c-559d-8a08-0254f93f0c44
-- title:
--   Maximum bang per buck and minimum pain per buck tasks; the MBB/MPB graph G(p)
-- statement:
--   For unit utilities $v$, unit disutilities $c$ and prices $p$: task $\ell$ is a **maximum bang per buck (MBB)** task of user $i$ if $v_{i\ell'}/p_{\ell'}\le v_{i\ell}/p_\ell$ for every task $\ell'$ (edge $i\to\ell$), and a **minimum pain per buck (MPB)** task of worker $j$ if $c_{j\ell}/p_\ell\le c_{j\ell'}/p_{\ell'}$ for every $\ell'$ (edge $\ell\to j$). The **MBB/MPB graph** $G(p)$ has the users, tasks and workers as vertices and these edges; `mbbGraph` is its undirected version (used for connectivity in Section 5.2).
--
--   **Formalization Note** The ratios are as printed; the paper uses them at positive prices (all algorithm prices and, under Assumption 1, all equilibrium prices are positive). The data are plain matrices so that the same notion applies to the rounded instance of Section 5.2.
-- source:
--   Chaudhury, Kroer, Mehta, Nan and Yang, Competitive Equilibrium in Labor Economies through the Lens of Goods and Chores Fisher Markets, arXiv:2606.15060v1, p. 9 (after Definition 2), p. 11 (The MBB/MPB Graph)

import Mathlib

/-!
# Maximum bang per buck and minimum pain per buck tasks; the MBB/MPB graph

Chaudhury, Kroer, Mehta, Nan and Yang, arXiv:2606.15060v1, Section 2 (p. 9, after
Definition 2) and Section 4, "The MBB/MPB Graph for Spending and Earning" (p. 11).

For unit utilities `v`, unit disutilities `c` and prices `p`:
* task `ℓ` is an MBB task of user `i` when `ℓ ∈ argmax_{ℓ'} v_iℓ'/p_ℓ'` (edge `i → ℓ` of `G(p)`);
* task `ℓ` is an MPB task of worker `j` when `ℓ ∈ argmin_{ℓ'} c_jℓ'/p_ℓ'` (edge `ℓ → j`).

The ratios are those printed. The paper uses them at positive prices (`G(p)` is built for the
algorithm's prices `p > 0`, and every competitive-equilibrium price is positive under
Assumption 1, Proposition 2); at a zero price Lean's `x / 0 = 0` would apply.
The data are plain matrices so the same notion serves the original and the rounded instance
of Section 5.2.
-/

namespace LaborFisherCE

/-- Task `ℓ` is a maximum-bang-per-buck task of user `i` at prices `p`:
`v_iℓ'/p_ℓ' ≤ v_iℓ/p_ℓ` for every task `ℓ'` (edge `i → ℓ` of the MBB/MPB graph). -/
def IsMBB {n k : ℕ} (v : Fin n → Fin k → ℝ) (p : Fin k → ℝ) (i : Fin n) (ℓ : Fin k) : Prop :=
  ∀ ℓ', v i ℓ' / p ℓ' ≤ v i ℓ / p ℓ

/-- Task `ℓ` is a minimum-pain-per-buck task of worker `j` at prices `p`:
`c_jℓ/p_ℓ ≤ c_jℓ'/p_ℓ'` for every task `ℓ'` (edge `ℓ → j` of the MBB/MPB graph). -/
def IsMPB {m k : ℕ} (c : Fin m → Fin k → ℝ) (p : Fin k → ℝ) (ℓ : Fin k) (j : Fin m) : Prop :=
  ∀ ℓ', c j ℓ / p ℓ ≤ c j ℓ' / p ℓ'

/-- The MBB/MPB graph `G(p)` as an undirected graph on users `⊕` tasks `⊕` workers: user `i`
is joined to task `ℓ` iff `ℓ` is an MBB task of `i`, task `ℓ` to worker `j` iff `ℓ` is an MPB
task of `j` (p. 11; orientation is dropped, as connectivity in Lemma 7 is undirected). -/
def mbbGraph {n m k : ℕ} (v : Fin n → Fin k → ℝ) (c : Fin m → Fin k → ℝ) (p : Fin k → ℝ) :
    SimpleGraph (Fin n ⊕ Fin k ⊕ Fin m) :=
  SimpleGraph.fromRel fun a b =>
    match a, b with
    | Sum.inl i, Sum.inr (Sum.inl ℓ) => IsMBB v p i ℓ
    | Sum.inr (Sum.inl ℓ), Sum.inr (Sum.inr j) => IsMPB c p ℓ j
    | _, _ => False

end LaborFisherCE


