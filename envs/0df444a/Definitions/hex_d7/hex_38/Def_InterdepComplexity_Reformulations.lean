-- Prove2me | Definitions.hex_d7.hex_38.Def_InterdepComplexity_Reformulations
-- name    : InterdepComplexity_Reformulations
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T21:07:59.93948+00:00
-- url     : https://prove2.me/theorems/d7388c8e-7578-5206-8825-4baa6d5a3e9c
-- title:
--   The Boolean formula of Lemma 4.3 and the hypergraph of Lemma 4.4
-- statement:
--   1. `DetSatFormula ρ σ γ a`: the truth assignment $a$ (the value of the variable $x_i(s)$ is $a_i(s)$) satisfies the four clause families of Lemma 4.3: $x_1(s)\vee\dots\vee x_n(s)$; $\neg x_i(s)\vee\neg x_j(s)$ for $i\ne j$; $\neg x_i(s_i,s_{-i})\vee x_i(s_i',s_{-i})$ for $(s_i,s_i')\in\sigma_i(s_{-i})$; $\neg x_i(s)$ when $\rho_i(s)<1/\gamma$.
--   2. $E_i$ (`hyperedgesOf σ i`): the sets $\{(s_i,s_{-i})\mid s_i\in S\}$ for $S\subseteq[k]$ closed upwards under $\sigma_i(s_{-i})$. $E=\bigcup_i\{e\in E_i\mid \rho_i(s)\ge1/\alpha\ \forall s\in e\}$ (`detHyperedges`).
--   3. A **perfect matching** of the hypergraph on all profiles: $M\subseteq E$ with every profile in exactly one hyperedge of $M$.
-- source:
--   Loiseau, Mauras and Xu, Complexity of Auctions with Interdependence, arXiv:2603.18668v1, Lemmas 4.3 and 4.4, p. 15

import Mathlib
import Definitions.hex_cf.hex_11.Def_InterdepComplexity_Model

namespace InterdepComplexity

/-!
# The Boolean formula of Lemma 4.3 and the hypergraph of Lemma 4.4

Loiseau, Mauras and Xu, *Complexity of Auctions with Interdependence*, arXiv:2603.18668v1,
Section 4.1.3 (Lemma 4.3, p. 15, PDF 16) and Section 4.1.4 (Lemma 4.4 and perfect matchings in
hypergraphs, p. 15, PDF 16).

**Formalization Note.**
* The variables of the formula of Lemma 4.3 are the Booleans `x_i(s)`; a truth assignment is
  `a : Fin n → Profile n k → Bool`. `DetSatFormula ρ σ γ a` says that `a` satisfies every clause
  of the four clause families, one conjunct per family:
  1. `x_1(s) ∨ ⋯ ∨ x_n(s)` for every `s` (the printed `x_i(s) ∨ ⋯ ∨ x_n(s)` is a typo, see the
     theorem item), written `∃ i, a i s = true`;
  2. `¬x_i(s) ∨ ¬x_j(s)` for every `s` and `i ≠ j`;
  3. `¬x_i(s_i, s_{-i}) ∨ x_i(s'_i, s_{-i})` for every `i`, `s_{-i}`, `(s_i, s'_i) ∈ σ_i(s_{-i})`;
  4. `¬x_i(s)` for every `s` and `i` with `ρ_i(s) < 1/γ`.
* Hyperedges are finite sets of profiles (`Finset (Profile n k)`); the hypergraph of Lemma 4.4
  has vertex set `[k]^n` (the whole type) and edge set `detHyperedges ρ σ α`. `E_i` is
  `hyperedgesOf σ i`: the sets `{(s_i, s_{-i}) | s_i ∈ S}` for `S ⊆ [k]` and `s_{-i}` such that
  `S` is closed upwards under `σ_i(s_{-i})`.
* A matching (p. 15) is a set `M ⊆ E` of hyperedges with every vertex in at most one edge of `M`;
  it is perfect when every vertex is in exactly one edge of `M` (`IsPerfectMatching`).
-/

/-- The formula of Lemma 4.3 (with the first clause family read as `x_1(s) ∨ ⋯ ∨ x_n(s)`) is
satisfied by the truth assignment `a` (`a i s` is the value of the variable `x_i(s)`). -/
def DetSatFormula {n k : ℕ} (ρ : Fin n → Profile n k → ℝ) (σ : SignalOrders n k) (γ : ℝ)
    (a : Fin n → Profile n k → Bool) : Prop :=
  (∀ s : Profile n k, ∃ i, a i s = true) ∧
  (∀ (s : Profile n k) (i j : Fin n), i ≠ j → (!(a i s) || !(a j s)) = true) ∧
  (∀ (i : Fin n) (r : Others n k i) (t t' : Fin k), σ i r t t' →
      (!(a i (join i t r)) || a i (join i t' r)) = true) ∧
  (∀ (s : Profile n k) (i : Fin n), ρ i s < 1 / γ → a i s = false)

/-- `E_i` of Lemma 4.4: the sets `{(s_i, s_{-i}) | s_i ∈ S}` over `S ⊆ [k]` and `s_{-i}` with
`s_i ∈ S ⇒ s'_i ∈ S` for every `(s_i, s'_i) ∈ σ_i(s_{-i})`. -/
def hyperedgesOf {n k : ℕ} (σ : SignalOrders n k) (i : Fin n) : Set (Finset (Profile n k)) :=
  {e | ∃ (S : Finset (Fin k)) (r : Others n k i),
      (∀ t t' : Fin k, σ i r t t' → t ∈ S → t' ∈ S) ∧ e = S.image (fun t => join i t r)}

/-- The hyperedges `E = ⋃_i {e ∈ E_i | ∀ s ∈ e, ρ_i(s) ≥ 1/α}` of Lemma 4.4. -/
def detHyperedges {n k : ℕ} (ρ : Fin n → Profile n k → ℝ) (σ : SignalOrders n k) (α : ℝ) :
    Set (Finset (Profile n k)) :=
  {e | ∃ i : Fin n, e ∈ hyperedgesOf σ i ∧ ∀ s ∈ e, 1 / α ≤ ρ i s}

/-- A perfect matching of the hypergraph with vertex set `V` (the whole type) and hyperedges `E`:
a set `M ⊆ E` of hyperedges such that every vertex lies in exactly one hyperedge of `M`. -/
def IsPerfectMatching {V : Type*} (E M : Set (Finset V)) : Prop :=
  M ⊆ E ∧ ∀ v : V, ∃! e : Finset V, e ∈ M ∧ v ∈ e

end InterdepComplexity


