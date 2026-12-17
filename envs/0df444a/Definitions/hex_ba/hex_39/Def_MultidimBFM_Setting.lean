-- Prove2me | Definitions.hex_ba.hex_39.Def_MultidimBFM_Setting
-- name    : MultidimBFM_Setting
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T21:04:55.406936+00:00
-- url     : https://prove2.me/theorems/ba39db68-ac2a-5e59-a77e-766e80d9350e
-- title:
--   Instances, cost functions, valuation classes, OPT_Alg and OPT_Bench
-- statement:
--   Items are $U=\mathrm{Fin}\,n$, players $N=[k]$ are $\mathrm{Fin}\,k$; player $i$ owns $G_i=\{e:\mathrm{owner}(e)=i\}$ (the $G_i$ partition $U$).
--
--   1. **Cost functions** (p. 1, PDF 2): a player-$i$ cost function is stored as a function on all of $2^U$ with $c_i(S)=c_i(S\cap G_i)$, $c_i(\emptyset)=0$, monotone. A cost class assigns to each player a set $C_i$ of such functions; a profile $c$ is in $C=\prod_i C_i$ when $c_i\in C_i$ for all $i$. $c(S):=\sum_i c_i(S\cap G_i)$.
--   2. **Classes**: superadditive ($c(S\cup T)\ge c(S)+c(T)$ for disjoint $S,T$), additive cost functions ($c_i(S)=\sum_{e\in S\cap G_i}a_e$, $a\ge0$), no-overbidding ($c_i(\{e\})\le B$ for all $i$, $c_i\in C_i$, $e\in G_i$).
--   3. **Valuations** (p. 10): $v(\emptyset)=0$, $v\ge0$; monotone, subadditive ($v(S\cup T)\le v(S)+v(T)$), submodular, additive ($v(S)=a(S)$, $a\in\mathbb R^U$).
--   4. **Benchmarks** (p. 10, p. 20): $\mathrm{OPT}_{Alg}=\max\{v(S):c(S)\le B\}$; $v_{-1}(S)=\min_{i\in[k]}v(S-G_i)$; $\mathrm{OPT}_{Bench}=\max\{v_{-1}(S):c(S)\le B\}$; $v_{-\ell}(S)=\min_{|I|\le\ell}v(S-\bigcup_{i\in I}G_i)$; $\mathrm{OPT}_{Bench}(\ell)=\max\{v_{-\ell}(S):c(S)\le B\}$.
--
--   **Formalization Note** `fmax`/`fmin` are the maximum/minimum over a finite family and $0$ on an empty family; every use ranges over a nonempty family ($\emptyset$ is affordable for $B\ge0$; $k\ge1$ for $v_{-1}$; $I=\emptyset$ for $v_{-\ell}$). XOS is the published `CompDesignBFM.IsXOS`.
-- source:
--   Neogi, Pashkovich and Swamy, Multidimensional Budget-Feasible Mechanism Design, arXiv:2508.09367v3, §1 model, p. 1, PDF 2; §2, pp. 10–11, PDF 11–12; §4.3, pp. 19–20, PDF 20–21

import Mathlib

namespace MultidimBFM

/-!
# The multidimensional budget-feasible mechanism-design setting

Neogi, Pashkovich and Swamy, *Multidimensional Budget-Feasible Mechanism Design*,
arXiv:2508.09367v3: the model (§1, p. 1, PDF 2) and the preliminaries (§2, pp. 10–11, PDF 11–12;
§4.3, p. 20, PDF 21).

**Formalization Note.**
* Items are `Fin n` (`U`, `n = |U|`), players are `Fin k` (`N = [k]`). The publicly known
  partition `{G_i}` of `U` is given by an owner map `owner : Fin n → Fin k`, and
  `G owner i = {e | owner e = i}`. An owner map allows a player with `G_i = ∅`; such a player
  owns nothing and is inert, so every partition of the paper is covered.
* A player-`i` cost function `c_i : 2^{G_i} → ℝ₊` is represented by its extension
  `S ↦ c_i(S ∩ G_i)` to all of `2^U` (`IsCostFn`): it is determined by its values on subsets of
  `G_i`, is normalized and monotone (hence nonnegative). This is a bijection with the paper's
  monotone normalized cost functions on `2^{G_i}`.
* `fmax F f` / `fmin F f` are the maximum / minimum of `f` over a finite family `F`, and `0` when
  `F` is empty. Every use below is over a nonempty family (it contains `∅`, or `k ≥ 1`), which is
  recorded at each use.
-/

open Finset

/-- Maximum of `f` over the finite family `F` (`0` if `F = ∅`). -/
noncomputable def fmax {α : Type*} (F : Finset α) (f : α → ℝ) : ℝ :=
  if h : F.Nonempty then F.sup' h f else 0

/-- Minimum of `f` over the finite family `F` (`0` if `F = ∅`). -/
noncomputable def fmin {α : Type*} (F : Finset α) (f : α → ℝ) : ℝ :=
  if h : F.Nonempty then F.inf' h f else 0

/-- The item set `G_i` owned by player `i` (p. 10, PDF 11). -/
def G {n k : ℕ} (owner : Fin n → Fin k) (i : Fin k) : Finset (Fin n) :=
  univ.filter (fun e => owner e = i)

/-- A cost function, extended to all subsets of `U`. -/
abbrev CostFn (n : ℕ) := Finset (Fin n) → ℝ

/-- A reported (or true) cost profile `c = (c_1, …, c_k)`. -/
abbrev Profile (n k : ℕ) := Fin k → CostFn n

/-- A player-`i` cost function (p. 1, PDF 2): it depends only on `S ∩ G_i`, is normalized
(`c_i(∅) = 0`) and monotone. -/
def IsCostFn {n k : ℕ} (owner : Fin n → Fin k) (i : Fin k) (c : CostFn n) : Prop :=
  (∀ S, c S = c (S ∩ G owner i)) ∧ c ∅ = 0 ∧ ∀ S T, S ⊆ T → c S ≤ c T

/-- The public classes `C_i` of allowed player-`i` cost functions (p. 10, PDF 11): every member
is a monotone normalized cost function of player `i`. -/
def IsCostClass {n k : ℕ} (owner : Fin n → Fin k) (C : Fin k → Set (CostFn n)) : Prop :=
  ∀ i, ∀ c ∈ C i, IsCostFn owner i c

/-- A profile lies in `C = Π_i C_i`. -/
def InClass {n k : ℕ} (C : Fin k → Set (CostFn n)) (c : Profile n k) : Prop :=
  ∀ i, c i ∈ C i

/-- `c(S) := Σ_i c_i(S ∩ G_i)` (p. 10, PDF 11). -/
noncomputable def totalCost {n k : ℕ} (owner : Fin n → Fin k) (c : Profile n k)
    (S : Finset (Fin n)) : ℝ :=
  ∑ i, c i (S ∩ G owner i)

/-- Superadditive cost function: `c(S ∪ T) ≥ c(S) + c(T)` for disjoint `S, T`
(§4.3.1, §8.1). -/
def IsSuperadditive {n : ℕ} (c : CostFn n) : Prop :=
  ∀ S T : Finset (Fin n), Disjoint S T → c S + c T ≤ c (S ∪ T)

/-- The class of all additive player-`i` cost functions: `c_i(S) = Σ_{e ∈ S ∩ G_i} a_e` with
`a ≥ 0` (cost functions are `ℝ₊`-valued). -/
def additiveCostClass {n k : ℕ} (owner : Fin n → Fin k) (i : Fin k) : Set (CostFn n) :=
  {c | ∃ a : Fin n → ℝ, (∀ e, 0 ≤ a e) ∧ ∀ S, c S = ∑ e ∈ S ∩ G owner i, a e}

/-- No-overbidding (p. 2, PDF 3; p. 19, PDF 20): `c_i({e}) ≤ B` for every player `i`, every
`c_i ∈ C_i` and every `e ∈ G_i`. -/
def NoOverbidding {n k : ℕ} (owner : Fin n → Fin k) (C : Fin k → Set (CostFn n)) (B : ℝ) :
    Prop :=
  ∀ i, ∀ c ∈ C i, ∀ e ∈ G owner i, c {e} ≤ B

/-- A valuation `v : 2^U → ℝ₊`, normalized (p. 10, PDF 11). -/
def IsValuation {n : ℕ} (v : Finset (Fin n) → ℝ) : Prop :=
  v ∅ = 0 ∧ ∀ S, 0 ≤ v S

/-- Monotone set function. -/
def IsMonotone {n : ℕ} (v : Finset (Fin n) → ℝ) : Prop :=
  ∀ S T : Finset (Fin n), S ⊆ T → v S ≤ v T

/-- Subadditive set function: `v(S ∪ T) ≤ v(S) + v(T)` for all `S, T` (p. 11, PDF 12). -/
def IsSubadditive {n : ℕ} (v : Finset (Fin n) → ℝ) : Prop :=
  ∀ S T : Finset (Fin n), v (S ∪ T) ≤ v S + v T

/-- Submodular set function: `v(S) + v(T) ≥ v(S ∩ T) + v(S ∪ T)` (p. 10, PDF 11). -/
def IsSubmodular {n : ℕ} (v : Finset (Fin n) → ℝ) : Prop :=
  ∀ S T : Finset (Fin n), v (S ∩ T) + v (S ∪ T) ≤ v S + v T

/-- Additive set function: `v(S) = a(S)` for some `a ∈ ℝ^U` (p. 10, PDF 11). -/
def IsAdditive {n : ℕ} (v : Finset (Fin n) → ℝ) : Prop :=
  ∃ a : Fin n → ℝ, ∀ S, v S = ∑ e ∈ S, a e

/-- The algorithmic optimum `OPT_Alg(v, B, c) = max {v(S) : S ⊆ U, c(S) ≤ B}` (p. 10, PDF 11).
For `B ≥ 0` the family contains `∅`. -/
noncomputable def optAlg {n k : ℕ} (owner : Fin n → Fin k) (v : Finset (Fin n) → ℝ) (B : ℝ)
    (c : Profile n k) : ℝ :=
  fmax (univ.filter (fun S => totalCost owner c S ≤ B)) v

/-- `v_{-1}(S) := min_{i ∈ [k]} v(S − G_i)` (p. 10, PDF 11); used with `k ≥ 1`. -/
noncomputable def vMinusOne {n k : ℕ} (owner : Fin n → Fin k) (v : Finset (Fin n) → ℝ)
    (S : Finset (Fin n)) : ℝ :=
  fmin (univ : Finset (Fin k)) (fun i => v (S \ G owner i))

/-- `g_{-ℓ}(S) := min_{I ⊆ [k], |I| ≤ ℓ} g(S − ⋃_{i ∈ I} G_i)` (p. 20, PDF 21); the family
contains `I = ∅`, so `g_{-0} = g`. -/
noncomputable def vMinus {n k : ℕ} (owner : Fin n → Fin k) (v : Finset (Fin n) → ℝ) (ℓ : ℕ)
    (S : Finset (Fin n)) : ℝ :=
  fmin (univ.filter (fun I : Finset (Fin k) => I.card ≤ ℓ))
    (fun I => v (S \ I.biUnion (G owner)))

/-- The benchmark `OPT_Bench(v, B, c) = max {v_{-1}(S) : S ⊆ U, c(S) ≤ B}` (p. 10, PDF 11). -/
noncomputable def optBench {n k : ℕ} (owner : Fin n → Fin k) (v : Finset (Fin n) → ℝ) (B : ℝ)
    (c : Profile n k) : ℝ :=
  fmax (univ.filter (fun S => totalCost owner c S ≤ B)) (vMinusOne owner v)

/-- `OPT_Bench(ℓ; v, B, c) = max {v_{-ℓ}(S) : S ⊆ U, c(S) ≤ B}` (p. 20, PDF 21). -/
noncomputable def optBenchL {n k : ℕ} (owner : Fin n → Fin k) (v : Finset (Fin n) → ℝ) (ℓ : ℕ)
    (B : ℝ) (c : Profile n k) : ℝ :=
  fmax (univ.filter (fun S => totalCost owner c S ≤ B)) (vMinus owner v ℓ)

end MultidimBFM


