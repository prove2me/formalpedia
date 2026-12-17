-- Prove2me | Definitions.hex_17.hex_e4.Def_MmsApsXos_Shares
-- name    : MmsApsXos_Shares
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T20:13:46.301522+00:00
-- url     : https://prove2.me/theorems/17e477b4-baf8-50f4-b793-dee9c13d55a6
-- title:
--   Valuations, allocations, fractional partitions and the anyprice share
-- statement:
--   Items are $\mathrm{Fin}\,m$, agents $\mathrm{Fin}\,n$; an item set is a finite subset $M$ of the items and a valuation is a function $v$ on subsets.
--
--   1. **Valuation** (p. 3): $v(\emptyset)=0$ and $v$ is monotone non-decreasing.
--   2. **Allocation** of all items: a labelling $P:\mathrm{Fin}\,m\to\mathrm{Fin}\,n$; agent $i$ receives $P_i=\{e : P(e)=i\}$, the published `AnyPriceShare.Bidding.allocBundle P i`.
--   3. **Fractional $\rho$-partition** of $M$ (Definition 1.3): weights $\lambda_B\ge 0$ on subsets $B\subseteq M$ with $\sum_B\lambda_B=1$ and $\sum_{B\ni e}\lambda_B\le\rho$ for every item $e\in M$.
--   4. **Anyprice share** (Definition 1.3): $\mathrm{APS}(M,v,\rho)=\max_{\lambda}\min_{B:\lambda_B>0} v(B)$ over fractional $\rho$-partitions $\lambda$ of $M$. This is the published `AnyPriceShare.Bidding.anyPriceDual ρ v M`: the supremum of all $z$ such that some fractional $\rho$-partition has $v(B)\ge z$ on its whole support; for $\rho\ge0$ this set is nonempty (weight $1$ on $\emptyset$) and bounded by $\max_B v(B)$, and finitely many supports make the supremum a maximum.
--   5. **APS-partition**: a fractional $\rho$-partition whose support sets all have value at least $\mathrm{APS}(M,v,\rho)$.
--
--   The maximin share is the published `LittleCharity.MMS.mms`, XOS the published `DSICHardRev.IsXOS`, and the APS and the allocation bundles are the published `AnyPriceShare.Bidding.anyPriceDual` and `AnyPriceShare.Bidding.allocBundle`; this item defines valuations, fractional partitions and APS-partitions.
--
--   **Formalization Note** Weights are a function on all subsets vanishing outside the subsets of $M$; listing a zero-weight set (allowed on p. 4) only lowers the minimum, so the minimum runs over the support. The paper writes $\rho\in(0,1)$; $\rho=1$ (one agent) is allowed so that $n=1$ is covered.
-- source:
--   Feige and Grinberg, On MMS, APS and XOS, arXiv:2605.08859v1, Definitions 1.1–1.3 and the model, pp. 3–4

import Mathlib
import Definitions.hex_f2.hex_10.Def_DSICHardRev_ValuationClasses
import Definitions.hex_6f.hex_68.Def_LittleCharity_MMS_Setting
import Definitions.hex_5f.hex_5f.Def_AnyPriceShare_Bidding_Basic

namespace MmsApsXos

/-!
# Valuations, allocations, fractional partitions and the anyprice share

Feige and Grinberg, *On MMS, APS and XOS*, arXiv:2605.08859v1: the model (p. 3),
Definition 1.1 (MMS, p. 3), the α-MMS notion (p. 3) and Definition 1.3 (fractional
ρ-partition and APS, p. 4).

**Formalization Note.**
* Items are `Fin m`; an instance's item set is a `Finset (Fin m)` (`Finset.univ` for the
  whole instance), agents are `Fin n`, a valuation is a function `Finset (Fin m) → ℝ`.
* The maximin share is the published `LittleCharity.MMS.mms v n M` (labelled, possibly empty
  parts of `M`); XOS is the published `DSICHardRev.IsXOS` (a nonempty finite family of
  nonnegative additive clauses), which is Definition 1.2's XOS class.
* An allocation of all items to `n` agents is a labelling `P : Fin m → Fin n`; agent `i`
  receives the published `AnyPriceShare.Bidding.allocBundle P i` (the items labelled `i`).
* A fractional ρ-partition of `M` is a weight function `lam` on all subsets of `Fin m`,
  vanishing outside the subsets of `M`, with nonnegative weights summing to `1` and every item
  of `M` covered with weight at most `ρ`. Listing a set with weight `0` (allowed on p. 4) only
  lowers the minimum in the APS, so the APS takes the minimum over the support.
* `APS(M, v, ρ)` is the published `AnyPriceShare.Bidding.anyPriceDual ρ v M` (the packing form
  of the AnyPrice share, defined for an arbitrary set function `v`): the supremum of all `z`
  such that some weights `λ_T ≥ 0` on the subsets `T ⊆ M`, summing to `1`, with `λ_T = 0` whenever
  `v(T) < z` and every item of `M` covered with weight at most `ρ`. That is Definition 1.3's
  fractional ρ-partition with `v ≥ z` on its support. For `ρ ≥ 0` the set is nonempty (weight
  `1` on `∅` gives `v ∅`) and bounded above by `max_T v T`; only finitely many supports exist,
  so the supremum is the maximum of Definition 1.3. The paper writes `ρ ∈ (0,1)`; `ρ = 1`
  (one agent) is allowed.
-/

open Finset

/-- A valuation of the paper (p. 3): `v(∅) = 0` and `v` is monotone non-decreasing. -/
def IsValuation {m : ℕ} (v : Finset (Fin m) → ℝ) : Prop :=
  v ∅ = 0 ∧ ∀ S T : Finset (Fin m), S ⊆ T → v S ≤ v T

/-- A fractional `ρ`-partition of the item set `M` (Definition 1.3, p. 4): nonnegative weights
on subsets of `M` summing to `1`, every item of `M` covered with total weight at most `ρ`. -/
def IsFracPartition {m : ℕ} (M : Finset (Fin m)) (ρ : ℝ) (lam : Finset (Fin m) → ℝ) : Prop :=
  (∀ B, 0 ≤ lam B) ∧ (∀ B, lam B ≠ 0 → B ⊆ M) ∧ (∑ B, lam B = 1) ∧
    ∀ e ∈ M, ∑ B ∈ Finset.univ.filter (fun B : Finset (Fin m) => e ∈ B), lam B ≤ ρ

/-- An APS-partition (p. 4): a fractional `ρ`-partition of `M` whose support sets all have value
at least `APS(M, v, ρ)`. -/
def IsAPSPartition {m : ℕ} (M : Finset (Fin m)) (v : Finset (Fin m) → ℝ) (ρ : ℝ)
    (lam : Finset (Fin m) → ℝ) : Prop :=
  IsFracPartition M ρ lam ∧ ∀ B, 0 < lam B → AnyPriceShare.Bidding.anyPriceDual ρ v M ≤ v B

end MmsApsXos


