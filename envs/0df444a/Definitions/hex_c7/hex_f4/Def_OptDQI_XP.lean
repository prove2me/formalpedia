-- Prove2me | Definitions.hex_c7.hex_f4.Def_OptDQI_XP
-- name    : OptDQI_XP
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:27:36.937288+00:00
-- url     : https://prove2.me/theorems/c7f4b0b8-0f70-51ec-b6c2-73b571b28396
-- title:
--   Extended Prange overlaps, the (A9) table and the TBT-OPI success probability
-- statement:
--   **Extended Prange's algorithm (XP).** For a target set $T\subseteq\mathbb F_2^{2k}$, XP pays $s$ affine $\mathbb F_2$-constraints on a coordinate, restricting it to an affine subspace $C\subseteq\mathbb F_2^{2k}$ of codimension $s$, chosen to maximise the overlap. Its success probability on that coordinate is
--
--   $$
--   P[s]=\max_{\substack{C\subseteq\mathbb F_2^{2k}\ \text{affine, nonempty}\\ \operatorname{codim}C=s}}\frac{|C\cap T|}{|C|}\qquad(0\le s\le 2k).
--   $$
--
--   **The table (A9).** $P_{A9}[s]=\tfrac12-\tfrac1{2^{k+1}}$ for $s=0$, $\tfrac12$ for $s=1$, $\tfrac12+\tfrac1{2^{k-s+2}}$ for $1<s\le k$, and $1$ for $s>k$.
--
--   **Success of an allocation.** For success probabilities $p_1,\dots,p_m$, $\mathbb P(\sum_iX_i\ge t)$ for independent $X_i\sim\mathrm{Ber}(p_i)$ is $\sum_{A\subseteq[m],\,|A|\ge t}\prod_{i\in A}p_i\prod_{i\notin A}(1-p_i)$.
--
--   **Twisted Bent Target OPI.** For $k\ge1$ there are $m=2^{2k}-1$ evaluation points; point $\alpha$ carries an invertible $A_\alpha\in GL_{2k}(\mathbb F_2)$ and the target $F_\alpha=\phi^{-1}(A_\alpha S_k)$, whose image under the bijection $\phi:\mathbb F_{2^{2k}}\to\mathbb F_2^{2k}$ is $A_\alpha S_k$. With $b=2k$ and a rate $R$, an **XP allocation** is $(s_\alpha)$ with $s_\alpha\in\{0,\dots,b\}$ and $\sum_\alpha s_\alpha\le nb$, where $n=\lceil Rm\rceil+1$ is the number of coefficients of a polynomial of degree at most $\lceil Rm\rceil$ (Definition IV.5) and $nb$ is XP's global budget of $\mathbb F_2$-linear equations (Definition II.5), and $\mu_{DQI}(R)=\tfrac12+\sqrt{\tfrac R2(1-\tfrac R2)}$.
--
--   These objects state the overlap table (A9), the expectation bound (A11) and the goal, Theorem IV.7.
--
--   **Formalization Note** `xpOverlap k T s` is the real `sSup` of the finite set of overlaps $|C\cap T|/|C|$ over nonempty affine $C$ with `finrank C.direction + s = 2k`; the set is nonempty exactly when $s\le 2k$, and every statement using it assumes $s\le 2k$. Evaluation points are indexed by `Fin m` and the target is stored as its image $A_\alpha S_k$ under $\phi$. `atLeastProb` reuses the published Poisson-binomial weight `CommitteeVoting.SingleVoter.pbWeight`.
-- source:
--   Khattar, Shutty, Gidney, Zalcman, Yosri, Maslov, Babbush, Jordan, Verifiable Quantum Advantage via Optimized DQI Circuits, arXiv:2510.10967v2, p. 5, Definition II.5; p. 20, Section IV B; p. 28, Definition IV.5 and Theorem IV.7; pp. 42-43, (A1), (A9), (A10)

import Mathlib
import Definitions.hex_7a.hex_64.Def_OptDQI_Bent
import Definitions.hex_88.hex_24.Def_CommitteeVoting_SingleVoter_PoissonBinomial

namespace OptDQI

/-- Fractional overlap $|C \cap T| / |C|$ of an affine subspace $C$ of $\mathbb F_2^{2k}$ with a target set $T$. -/
noncomputable def overlapFrac {k : ℕ} (C : AffineSubspace (ZMod 2) (V k)) (T : Set (V k)) : ℝ :=
  (((C : Set (V k)) ∩ T).ncard : ℝ) / ((C : Set (V k)).ncard : ℝ)

/-- Extended Prange's best overlap at codimension $s$ (Definition II.5, p. 5; Section IV B, p. 20):
$P[s] = \max \{ |C \cap T| / |C| : C \subseteq \mathbb F_2^{2k}$ a nonempty affine subspace of
$\mathbb F_2$-codimension $s\}$. The set of values is finite and lies in $[0,1]$; it is nonempty exactly when
$s \le 2k$ (for $s > 2k$ there is no such subspace and the value is the junk $0$). -/
noncomputable def xpOverlap (k : ℕ) (T : Set (V k)) (s : ℕ) : ℝ :=
  sSup {r : ℝ | ∃ C : AffineSubspace (ZMod 2) (V k), (C : Set (V k)).Nonempty ∧
    Module.finrank (ZMod 2) C.direction + s = 2 * k ∧ r = overlapFrac C T}

/-- The overlap table (A9) of Appendix A 1 (p. 43):
$P[s] = \tfrac12 - \tfrac1{2^{k+1}}$ for $s = 0$, $\tfrac12$ for $s = 1$, $\tfrac12 + \tfrac1{2^{k-s+2}}$ for
$1 < s \le k$, and $1$ for $s > k$. (In the third branch $s \le k$, so `k - s` is exact.) -/
noncomputable def overlapTableA9 (k s : ℕ) : ℝ :=
  if s = 0 then 1 / 2 - 1 / 2 ^ (k + 1)
  else if s = 1 then 1 / 2
  else if s ≤ k then 1 / 2 + 1 / 2 ^ (k - s + 2)
  else 1

/-- Probability that at least $t$ of $m$ independent coins succeed, coin $i$ succeeding with probability
$p_i$: $\mathbb P(\sum_{i=1}^m X_i \ge t)$ for independent $X_i \sim \mathrm{Ber}(p_i)$, written as the total
Poisson-binomial weight $\sum_{A \subseteq [m],\,|A| \ge t} \prod_{i\in A} p_i \prod_{i \notin A}(1-p_i)$. -/
noncomputable def atLeastProb {m : ℕ} (p : Fin m → ℝ) (t : ℕ) : ℝ :=
  ∑ A ∈ (Finset.univ : Finset (Fin m)).powerset.filter (fun A => t ≤ A.card),
    CommitteeVoting.SingleVoter.pbWeight p Finset.univ A

/-- $\mu_{DQI}(R) = \tfrac12 + \sqrt{\tfrac R2\left(1 - \tfrac R2\right)}$ (Theorem IV.7, p. 28). -/
noncomputable def muDQI (R : ℝ) : ℝ := 1 / 2 + Real.sqrt (R / 2 * (1 - R / 2))

/-- Number of evaluation points of TBT-OPI: $m = 2^{2k} - 1 = |\mathbb F_{2^{2k}}^*|$ (Definition IV.5). -/
def tbtM (k : ℕ) : ℕ := 2 ^ (2 * k) - 1

/-- The image $\phi(F_\alpha) = A_\alpha S_k \subseteq \mathbb F_2^{2k}$ of a Twisted Bent Target set, for an
invertible $\mathbb F_2$-linear map $A_\alpha \in GL_{2k}(\mathbb F_2)$ (Definition IV.5, eq. (99)). -/
def twistedTarget (k : ℕ) (L : V k ≃ₗ[ZMod 2] V k) : Set (V k) := L '' Sset k

/-- An XP allocation for $(R,\mu)$-TBT-OPI with $b = 2k$: $s_\alpha \in \{0,\dots,b\}$ for each of the
$m = 2^{2k}-1$ coordinates and $\sum_\alpha s_\alpha \le nb$, where $n = \lceil R m\rceil + 1$ is the number of
unknown coefficients of a polynomial of degree at most $\lceil R m \rceil$ (Definition IV.5) and $nb$ is XP's
global budget of $\mathbb F_2$-linear equations (Definition II.5). -/
def IsXPAllocation (k : ℕ) (R : ℝ) (s : Fin (tbtM k) → ℕ) : Prop :=
  (∀ i, s i ≤ 2 * k) ∧ ∑ i, s i ≤ (⌈R * (tbtM k : ℝ)⌉₊ + 1) * (2 * k)

end OptDQI


