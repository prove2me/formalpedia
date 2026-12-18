-- Prove2me | Definitions.hex_d9.hex_b6.Def_EqualPay_HardXOS
-- name    : EqualPay_HardXOS
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:41:31.077897+00:00
-- url     : https://prove2.me/theorems/d9b6d7be-d9ba-5108-a9c0-968bb8b7544f
-- title:
--   The hard XOS family of Section 4.1: I^(G), I', L(p), informative price vectors, aligned contracts
-- statement:
--   For an integer $\ell$: $n=\ell^7$ agents, each owning $\ell^3$ consecutive actions ($m=\ell^{10}$), every action costing $1/(2\ell^3)$; $f^{(G)}(S)=\max\{|A(S)|,\,|S|_G|/\ell,\,\ell^3\}$ and $f'(S)=\max\{|A(S)|,\ell^3\}$ for $S\ne\emptyset$, both $0$ at $\emptyset$ (unscaled). $L(p)=\{i:\ p_j\le1/\ell\text{ for some }j\in T_i\}$; $p$ is **informative** w.r.t. $G$ (Definition 4.3) iff $|L(p)|<2\ell^4$ and $|L(p)\cap G|>\ell$; $\alpha$ is **aligned** w.r.t. $G$ (Definition 4.7) iff $|\{i\in G:\alpha_i\ge1/(2\ell^2)\}|>\ell$ and $\sum_i\alpha_i\le1$. $G$ ranges over the $\ell^2$-subsets of $A$.
--
--   **Formalization Note** Indices are 0-based (action $j$ belongs to agent $\lfloor j/\ell^3\rfloor$). The paper scales $f$ and $c$ by $1/\ell^7$ to put $f$ in $[0,1]$ (p. 17); Lemmas 4.4–4.10 are stated on the unscaled instances, Theorem 4.2 on an existentially chosen valid instance.
-- source:
--   Michal Feldman, Yoav Gal-Tzur, Tomasz Ponitka, Maya Schlesinger, Equal-Pay Contracts, arXiv:2601.15478v2, §4.1, pp. 16–17, Definitions 4.3 (p. 17) and 4.7 (p. 19)

import Mathlib
import Definitions.hex_e7.hex_c4.Def_EqualPay_Model

set_option autoImplicit false

namespace EqualPay

namespace HardXOS

/-- The owner of action `j` in the Section 4.1 family (arXiv:2601.15478v2, p. 16): `n = ℓ^7` agents with
`m' = ℓ^3` consecutive actions each, `T_i = {(i−1)m'+1, …, (i−1)m'+m'}` (0-based here: action `j` belongs to agent
`⌊j/ℓ^3⌋`), `m = ℓ^10` actions in total. -/
def owner (ℓ : ℕ) (j : Fin (ℓ ^ 10)) : Fin (ℓ ^ 7) :=
  ⟨j.val / ℓ ^ 3, Nat.div_lt_of_lt_mul (by rw [← pow_add]; exact j.isLt)⟩

/-- The agents of `A(S)` for the family's owner map. -/
def agentsOf (ℓ : ℕ) (S : Finset (Fin (ℓ ^ 10))) : Finset (Fin (ℓ ^ 7)) := S.image (owner ℓ)

/-- `f^(G)(S) = max{|A(S)|, (1/ℓ)·|S|_G|, ℓ^3}` for `S ≠ ∅` and `f^(G)(∅) = 0` (p. 16), unscaled
(values up to `ℓ^7`). -/
noncomputable def fG (ℓ : ℕ) (G : Finset (Fin (ℓ ^ 7))) (S : Finset (Fin (ℓ ^ 10))) : ℝ :=
  if S = ∅ then 0 else
    max (max ((agentsOf ℓ S).card : ℝ) (((S.filter fun j => owner ℓ j ∈ G).card : ℝ) / ℓ)) ((ℓ : ℝ) ^ 3)

/-- `f'(S) = max{|A(S)|, ℓ^3}` for `S ≠ ∅` and `f'(∅) = 0` (p. 17), unscaled. -/
noncomputable def fPrime (ℓ : ℕ) (S : Finset (Fin (ℓ ^ 10))) : ℝ :=
  if S = ∅ then 0 else max ((agentsOf ℓ S).card : ℝ) ((ℓ : ℝ) ^ 3)

/-- The instance `I^(G) = ⟨A, {T_i}, f^(G), c⟩` with every action costing `1/(2ℓ^3)` (p. 16), unscaled.

**Formalization Note** The paper scales `f` and `c` by `1/ℓ^7` to put `f` in `[0,1]` (p. 17); Lemmas 4.4–4.10 are
stated on the unscaled instance (the statements are about demand sets of unscaled prices, equilibria and ratios,
all of which the paper computes unscaled). -/
noncomputable def inst (ℓ : ℕ) (G : Finset (Fin (ℓ ^ 7))) : Instance (ℓ ^ 7) (ℓ ^ 10) where
  owner := owner ℓ
  f := fG ℓ G
  c _ := 1 / (2 * (ℓ : ℝ) ^ 3)

/-- The instance `I' = ⟨A, {T_i}, f', c⟩` (p. 17), unscaled. -/
noncomputable def instPrime (ℓ : ℕ) : Instance (ℓ ^ 7) (ℓ ^ 10) where
  owner := owner ℓ
  f := fPrime ℓ
  c _ := 1 / (2 * (ℓ : ℝ) ^ 3)

/-- `L(p) = {i ∈ A | p_j ≤ 1/ℓ for some j ∈ T_i}` (Definition 4.3, p. 17). -/
noncomputable def L (ℓ : ℕ) (p : Fin (ℓ ^ 10) → ℝ) : Finset (Fin (ℓ ^ 7)) := by
  classical exact Finset.univ.filter fun i => ∃ j, owner ℓ j = i ∧ p j ≤ 1 / (ℓ : ℝ)

/-- `p` is **informative** w.r.t. `G` (Definition 4.3, p. 17): `|L(p)| < 2ℓ^4` and `|L(p) ∩ G| > ℓ`. -/
def IsInformative (ℓ : ℕ) (p : Fin (ℓ ^ 10) → ℝ) (G : Finset (Fin (ℓ ^ 7))) : Prop :=
  (L ℓ p).card < 2 * ℓ ^ 4 ∧ ℓ < (L ℓ p ∩ G).card

/-- `α` is **aligned** w.r.t. `G` (Definition 4.7, p. 19): `|{i ∈ G | α_i ≥ 1/(2ℓ^2)}| > ℓ` and `Σ_i α_i ≤ 1`. -/
noncomputable def IsAligned (ℓ : ℕ) (α : Fin (ℓ ^ 7) → ℝ) (G : Finset (Fin (ℓ ^ 7))) : Prop := by
  classical exact ℓ < (G.filter fun i => 1 / (2 * (ℓ : ℝ) ^ 2) ≤ α i).card ∧ ∑ i, α i ≤ 1

/-- The support of the distribution of `G`: all `ℓ^2`-subsets of `A` (`G` is uniform on it, p. 16). -/
def subsets (ℓ : ℕ) : Finset (Finset (Fin (ℓ ^ 7))) := Finset.univ.powersetCard (ℓ ^ 2)

end HardXOS

end EqualPay


