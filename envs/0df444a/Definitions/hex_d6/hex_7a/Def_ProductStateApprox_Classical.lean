-- Prove2me | Definitions.hex_d6.hex_7a.Def_ProductStateApprox_Classical
-- name    : ProductStateApprox_Classical
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T08:49:35.270247+00:00
-- url     : https://prove2.me/theorems/d67a3c90-e74e-5d85-a92e-f1e342c411f5
-- title:
--   Finite random variables: Shannon entropy, classical (conditional) mutual information, sampling without replacement (Eq. (32))
-- statement:
--   Objects of Section 4.
--
--   * Jointly distributed finite-valued random variables $(X_v)_{v\in V}$ are a probability mass function $p$ on the configurations, $X_v$ taking values in a finite set $\alpha_v$.
--   * $H(X_S)$ is the Shannon entropy in nats of the joint law of $(X_v)_{v\in S}$, $H(q)=-\sum_bq(b)\ln q(b)$.
--   * The classical **conditional mutual information** is $I(X_A:X_B|X_C)=H(X_AX_C)+H(X_BX_C)-H(X_AX_BX_C)-H(X_C)$ (the Section 1.2 formula for classical variables; it equals the average over the values of $X_C$ of the mutual informations of the conditional laws), and $I(X_A:X_B)=I(X_A:X_B|X_\emptyset)$.
--   * $|\operatorname{supp}\mu|$ is the number of points of positive (nonzero) mass.
--   * **Sampling without replacement** (32): $\mu^{\wedge m}(t)=\mu(t_1)\cdots\mu(t_m)/\sum_{s}\mu(s_1)\cdots\mu(s_m)$ for tuples $t$ of $m$ distinct indices, the sum over all such tuples $s$; tuples with a repeated index have probability $0$ and are not listed. It is a probability distribution when $m\le|\operatorname{supp}\mu|$.
--   * Index sets of Lemma 21 ($X_1,\dots,X_m,Y_1,\dots,Y_n,Z$ as the coordinates of $[m]\sqcup[n]\sqcup\{\ast\}$) and of Corollary 22 ($Y_1,\dots,Y_n,Z$ as the coordinates of $[n]\sqcup\{\ast\}$).
--
--   **Formalization Note** The conditional mutual information is defined by the entropic formula, so it needs no division by probabilities. Tuples of distinct indices are embeddings `Fin m ↪ W`.
-- source:
--   F. G. S. L. Brandão, A. W. Harrow, Product-state Approximations to Quantum Ground States, arXiv:1310.0017v2, Section 1.2 (p. 4), Section 4, Eqs. (32), (42) (pp. 19-21)

import Mathlib

namespace ProductStateApprox

/-!
# Classical finite random variables: entropies, (conditional) mutual information, sampling
# without replacement

Brandão, Harrow, arXiv:1310.0017v2, Section 1.2 (p. 4), Section 4 (pp. 19–21), Eq. (32) (p. 19).

* Jointly distributed finite-valued random variables `(X_v)_{v ∈ V}` are a probability mass
  function `p` on the configurations `∀ v, α v` (`X_v` takes values in the finite set `α v`).
* `jointH p S` is the Shannon entropy in **nats** of the joint law of `(X_v)_{v∈S}`; the
  conditional mutual information of the variables in `A` and `B` given those in `C` is
  `I(X_A : X_B | X_C) = H(AC) + H(BC) − H(ABC) − H(C)` (Section 1.2, for classical variables,
  i.e. diagonal states; it is the average over the values of `X_C` of the mutual informations
  of the conditional laws), and `I(X_A : X_B) = I(X_A : X_B | X_∅)`.
* Eq. (32): `µ^{∧m}(i_1,…,i_m) = µ(i_1)⋯µ(i_m) / Σ_{j_1,…,j_m distinct} µ(j_1)⋯µ(j_m)` on tuples
  of distinct indices (and `0` on the others), the law of `m` samples without replacement; it is a
  probability distribution when `m ≤ |supp µ|`. Tuples of distinct indices are embeddings
  `Fin m ↪ V`.
-/

/-- Shannon entropy in nats `H(q) = −Σ_b q(b) ln q(b)` of a function on a finite set (with
`0 ln 0 = 0`). -/
noncomputable def shannon {β : Type} [Fintype β] (q : β → ℝ) : ℝ :=
  ∑ b, Real.negMulLog (q b)

variable {V : Type} [Fintype V] [DecidableEq V] {α : V → Type} [∀ v, Fintype (α v)]
  [∀ v, DecidableEq (α v)]

/-- The joint law of `(X_v)_{v ∈ S}`: the marginal of `p` on the coordinates in `S`. -/
def cmargS (p : (∀ v, α v) → ℝ) (S : Finset V) : (∀ v : {v // v ∈ S}, α v) → ℝ :=
  fun y => ∑ x, if ∀ v : {v // v ∈ S}, x v = y v then p x else 0

/-- The joint entropy `H(X_S)` (nats) of the variables in `S`. -/
noncomputable def jointH (p : (∀ v, α v) → ℝ) (S : Finset V) : ℝ :=
  shannon (cmargS p S)

/-- Classical **conditional mutual information** (Section 1.2) in nats,
`I(X_A : X_B | X_C) = H(X_A X_C) + H(X_B X_C) − H(X_A X_B X_C) − H(X_C)`. -/
noncomputable def cCMI (p : (∀ v, α v) → ℝ) (A B C : Finset V) : ℝ :=
  jointH p (A ∪ C) + jointH p (B ∪ C) - jointH p (A ∪ B ∪ C) - jointH p C

/-- Classical **mutual information** `I(X_A : X_B) = H(X_A) + H(X_B) − H(X_A X_B)` in nats. -/
noncomputable def cMI (p : (∀ v, α v) → ℝ) (A B : Finset V) : ℝ :=
  cCMI p A B ∅

/-- A probability mass function on a finite set. -/
def IsPMF {β : Type} [Fintype β] (p : β → ℝ) : Prop :=
  (∀ b, 0 ≤ p b) ∧ ∑ b, p b = 1

/-- The support size `|supp µ|` of a distribution on a finite set. -/
noncomputable def suppCard {β : Type} [Fintype β] (μ : β → ℝ) : ℕ :=
  (Finset.univ.filter fun b => μ b ≠ 0).card

/-- **Sampling without replacement** (32): `µ^{∧m}(t) = µ(t_1)⋯µ(t_m) / Σ_s µ(s_1)⋯µ(s_m)` for a
tuple `t` of distinct indices, the sum running over all tuples `s` of `m` distinct indices. -/
noncomputable def wedge {W : Type} [Fintype W] [DecidableEq W] (μ : W → ℝ) (m : ℕ)
    (t : Fin m ↪ W) : ℝ :=
  (∏ l, μ (t l)) / ∑ s : Fin m ↪ W, ∏ l, μ (s l)

/-- The coordinates `X_a` (`a : Fin m`) of the index set `Fin m ⊕ Fin n ⊕ Unit` of Lemma 21. -/
def xSite {m n : ℕ} (a : Fin m) : Fin m ⊕ Fin n ⊕ Unit := Sum.inl a

/-- The coordinates `Y_b` (`b ∈ T`) of the index set `Fin m ⊕ Fin n ⊕ Unit` of Lemma 21. -/
def ySet {m n : ℕ} (T : Finset (Fin n)) : Finset (Fin m ⊕ Fin n ⊕ Unit) :=
  T.image fun b => Sum.inr (Sum.inl b)

/-- The coordinate `Z` of the index set `Fin m ⊕ Fin n ⊕ Unit` of Lemma 21. -/
def zSet {m n : ℕ} : Finset (Fin m ⊕ Fin n ⊕ Unit) := {Sum.inr (Sum.inr ())}

/-- The coordinates `Y_a` (`a ∈ T`) of the index set `Fin n ⊕ Unit` of Corollary 22. -/
def ySet' {n : ℕ} (T : Finset (Fin n)) : Finset (Fin n ⊕ Unit) :=
  T.image Sum.inl

/-- The coordinate `Z` of the index set `Fin n ⊕ Unit` of Corollary 22. -/
def zSet' {n : ℕ} : Finset (Fin n ⊕ Unit) := {Sum.inr ()}

end ProductStateApprox


