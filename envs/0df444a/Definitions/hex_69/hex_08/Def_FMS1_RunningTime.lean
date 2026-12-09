-- Prove2me | Definitions.hex_69.hex_08.Def_FMS1_RunningTime
-- name    : FMS1_RunningTime
-- status  : Definition
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T00:48:56.282872+00:00
-- url     : https://prove2.me/theorems/6908303c-411d-5544-ab50-acdf18806c99
-- title:
--   Running time $\tau_H(G)$ of the $H$-bootstrap process
-- statement:
--   Let $H$ be a fixed graph, let $G$ be a graph on a finite vertex set $V$, and let $(G_i)_{i \ge 0}$ be the $H$-bootstrap percolation process with starting graph $G$ (so $G_0 = G$ and $G_i$ arises from $G_{i-1}$ by adding every edge that creates a new copy of $H$). The **running time** of the process is
--
--   $$
--   \tau_H(G) := \min\,\{\, t \in \mathbb N : G_t = G_{t+1} \,\},
--   $$
--
--   the time at which the process stabilises. Here $\mathbb N = \{0, 1, 2, \dots\}$, so $\tau_H(G) = 0$ exactly when no edge is added in the first step. The set over which the minimum is taken is nonempty, because the process only adds edges and $V$ is finite.
--
--   The running time is the quantity whose extremal behaviour the paper studies; its maximum over all $n$-vertex starting graphs is $M_H(n)$.
--
--   **Formalization Note** The paper does not fix whether $0 \in \mathbb N$ at this point (it writes $\mathbb N_0$ for the non-negative integers elsewhere); the minimum is taken over $t \ge 0$, the reading forced by the paper's later use of $\tau$ (a lemma assumes $\tau_{C_k}(G) \ge 1$ as a hypothesis, and the text writes $\tau_{C_k}(G) \ne 0$). In Lean, `FMS1.runningTime H G` is `sInf {t : ℕ | hProcess H G t = hProcess H G (t + 1)}`; the module also proves `FMS1.runningTime_set_nonempty`, that this set is nonempty, so the infimum is a genuine minimum and the junk value of `sInf ∅` never occurs.
-- source:
--   D. Fabian, P. Morris, T. Szabó, "Slow graph bootstrap percolation I: Cycles", arXiv:2308.00498v3, https://arxiv.org/abs/2308.00498v3, Section 1.1 (The running time of bootstrap processes), running text defining $\tau_H(G) := \min\{t \in \mathbb N : G_t = G_{t+1}\}$ (main.tex l.141).

import Definitions.hex_b3.hex_b2.Def_FMS1_HProcess
import Mathlib.Order.Lattice.Nat

/-!
# The running time `τ_H(G)` of the `H`-bootstrap process

Source: main.tex l.141 (Section 1.1, running text):
`τ_H(G) := min {t ∈ ℕ : G_t = G_{t+1}}`, the time at which the process stabilises.

The minimum is taken over `t ≥ 0` (Lean's `ℕ` contains `0`); the paper's later use forces this
reading (Lemma 3.3, l.301, assumes `τ_{C_k}(G) ≥ 1` as a hypothesis, and l.306 writes
`τ_{C_k}(G) ≠ 0`).
-/

namespace FMS1

open SimpleGraph

variable {V W : Type*} [Fintype V]

/-- The set of times `t ≥ 0` at which the `H`-process on `G` does not change in the next step,
`{t ∈ ℕ : G_t = G_{t+1}}` (main.tex l.141), is nonempty: the process only adds edges, so if it
never stopped it would be a strictly increasing sequence of graphs on the finite vertex type `V`,
which is impossible. -/
theorem runningTime_set_nonempty (H : SimpleGraph W) (G : SimpleGraph V) :
    {t : ℕ | hProcess H G t = hProcess H G (t + 1)}.Nonempty := by
  by_contra hne
  have hlt : ∀ t, hProcess H G t < hProcess H G (t + 1) := by
    intro t
    refine lt_of_le_of_ne ?_ (fun h => hne ⟨t, h⟩)
    rw [hProcess, hProcess, Function.iterate_succ_apply']
    exact le_sup_left
  have hsm : StrictMono (hProcess H G) := strictMono_nat_of_lt_succ hlt
  exact not_injective_infinite_finite _ hsm.injective

/-- The running time `τ_H(G)` of the `H`-bootstrap process `(G_i)_{i ≥ 0}` with initial graph `G`
(main.tex l.141): the least time `t ≥ 0` with `G_t = G_{t+1}`, i.e. the time at which the process
stabilises. Written as `sInf` of that set of times; the set is never empty
(`runningTime_set_nonempty`, since `V` is finite), so the junk value `sInf ∅ = 0` never occurs. -/
noncomputable def runningTime (H : SimpleGraph W) (G : SimpleGraph V) : ℕ :=
  sInf {t : ℕ | hProcess H G t = hProcess H G (t + 1)}

end FMS1


