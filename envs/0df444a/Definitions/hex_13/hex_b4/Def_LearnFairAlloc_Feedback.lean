-- Prove2me | Definitions.hex_13.hex_b4.Def_LearnFairAlloc_Feedback
-- name    : LearnFairAlloc_Feedback
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:53:38.788238+00:00
-- url     : https://prove2.me/theorems/13b4f535-4540-50db-86d1-b73859c8788f
-- title:
--   Blacklists and partial runs of Algorithm 6 (EliminationSearchAlmostContiguous) under single-witness EF1 feedback
-- statement:
--   A blacklist is a set of tuples $(i,B,B')$ made of an agent and two bundles. An allocation $A$ is *consistent* with it if for each $(i,B,B')$, $A_i\neq B$ or $A_j\neq B'$ for every $j\neq i$. A proposal is *admissible* for a blacklist if it is an allocation of all items, every bundle is almost-contiguous, and it is consistent with the blacklist.
--
--   A run of Algorithm 6 is recorded by its proposals $A^0,A^1,\dots$ and the witnesses $w_t=(i_t,j_t)$ returned to them. The blacklist before round $t$ is $\{(i_s,A^s_{i_s},A^s_{j_s}) : s<t\}$. A *partial run of length $L$* under valuations $v$ satisfies two conditions. Each $A^t$ with $t<L$ is admissible for the blacklist before round $t$. Every proposal except the last received a witness of EF1 violation (Definition 3), namely $A^t_{i_t}\prec^{EF1}_{i_t}A^t_{j_t}$. The algorithm's choice among the admissible allocations and the adversary's choice of witness are otherwise arbitrary. A nonempty partial run is *terminal* when its last proposal has no truthful witness that can be followed by another admissible proposal. Terminality does not assume that the last proposal is EF1.
-- source:
--   Liu, Kempe and Micha, arXiv:2606.31457v3, Definition 3, p. 7 (PDF 8); Algorithm 6, p. 39 (PDF 40)

import Mathlib
import Definitions.hex_67.hex_53.Def_LearnFairAlloc_Model

/-!
# Blacklists and runs of Algorithm 6 (EliminationSearchAlmostContiguous)

Liu, Kempe and Micha, arXiv:2606.31457v3: Definition 3 (Single-Witness EF1 Model), p. 7 (PDF 8);
Algorithm 6, p. 39 (PDF 40), described on p. 38 (PDF 39).

Algorithm 6 starts with an empty blacklist and repeats: choose *any* allocation of the items
`1, …, m` to the `n` agents whose bundles are almost-contiguous and which is consistent with the
blacklist (for each blacklisted `(i, B, B′)`, `A_i ≠ B` or `A_j ≠ B′` for all `j ≠ i`); propose
it; if the feedback returns a violating pair `(i, j)` (chosen by an adversary among the pairs with
`A_i ≺^EF1_i A_j`, Definition 3), add `(i, A_i, A_j)` to the blacklist; stop when the proposal is
EF1 (certified by the feedback).

A run is recorded by the proposals `A 0, A 1, …` and the witnesses `w 0, w 1, …`; the blacklist
before round `t` consists of the tuples `(i_s, A^s_{i_s}, A^s_{j_s})` for `s < t`. A *partial run
of length `L`* is a sequence of `L` proposals, each admissible for the blacklist built from the
earlier ones, in which every proposal except the last received a witness of EF1 violation. The
definition encodes neither termination nor EF1 of any proposal. A terminal run is then defined by
the absence of a truthful witness followed by an admissible next proposal; it does not assume EF1.
-/

namespace LearnFairAlloc

/-- A blacklist tuple `(i, B, B′)`: an agent and two bundles. -/
abbrev BlTuple (n m : ℕ) : Type := Fin n × Finset (Fin m) × Finset (Fin m)

/-- `A` is consistent with the blacklist `Bl` (Algorithm 6, p. 39, PDF 40): for each
`(i, B, B′) ∈ Bl`, either `A_i ≠ B`, or `A_j ≠ B′` for all `j ≠ i`. -/
def ConsistentWith {n m : ℕ} (A : Fin n → Finset (Fin m)) (Bl : Set (BlTuple n m)) : Prop :=
  ∀ τ ∈ Bl, A τ.1 ≠ τ.2.1 ∨ ∀ j : Fin n, j ≠ τ.1 → A j ≠ τ.2.2

/-- A proposal Algorithm 6 may make against the blacklist `Bl`: an allocation of all items whose
bundles are almost-contiguous and which is consistent with `Bl`. -/
def IsAdmissible {n m : ℕ} (A : Fin n → Finset (Fin m)) (Bl : Set (BlTuple n m)) : Prop :=
  IsAllocation A ∧ IsAlmostContiguous A ∧ ConsistentWith A Bl

/-- The blacklist before round `t`: the tuples `(i_s, A^s_{i_s}, A^s_{j_s})`, `s < t`, where
`w s = (i_s, j_s)` is the witness returned for the proposal `A s`. -/
def blacklistBefore {n m : ℕ} (A : ℕ → Fin n → Finset (Fin m)) (w : ℕ → Fin n × Fin n)
    (t : ℕ) : Set (BlTuple n m) :=
  {τ | ∃ s < t, τ = ((w s).1, A s (w s).1, A s (w s).2)}

/-- A partial run of Algorithm 6 of length `L` under the true valuations `v`: every proposal
`A t` (`t < L`) is admissible for the blacklist built from the earlier rounds, and every
proposal except the last received an adversarial witness `w t = (i, j)` of EF1 violation,
`A^t_i ≺^EF1_i A^t_j` (Definition 3). The algorithm's choices and the adversary's choices are
arbitrary subject to these rules. -/
def IsAlg6PartialRun {n m : ℕ} (v : Fin n → Finset (Fin m) → ℝ) (L : ℕ)
    (A : ℕ → Fin n → Finset (Fin m)) (w : ℕ → Fin n × Fin n) : Prop :=
  ∀ t < L, IsAdmissible (A t) (blacklistBefore A w t) ∧
    (t + 1 < L → EF1Envies v (A t) (w t).1 (w t).2)

/-- The blacklist obtained after a witness `(i,j)` is returned for the last proposal of a
nonempty partial run. -/
def blacklistAfterLast {n m : ℕ} (A : ℕ → Fin n → Finset (Fin m))
    (w : ℕ → Fin n × Fin n) (L : ℕ) (i j : Fin n) : Set (BlTuple n m) :=
  insert (i, A (L - 1) i, A (L - 1) j) (blacklistBefore A w (L - 1))

/-- A nonempty partial run is terminal when its last proposal cannot receive a truthful witness
and then be followed by another admissible proposal.  This does not build EF1 into terminality. -/
def IsAlg6TerminalRun {n m : ℕ} (v : Fin n → Finset (Fin m) → ℝ) (L : ℕ)
    (A : ℕ → Fin n → Finset (Fin m)) (w : ℕ → Fin n × Fin n) : Prop :=
  0 < L ∧ IsAlg6PartialRun v L A w ∧
    ¬ ∃ i j : Fin n, EF1Envies v (A (L - 1)) i j ∧
      ∃ A' : Fin n → Finset (Fin m), IsAdmissible A' (blacklistAfterLast A w L i j)

end LearnFairAlloc


