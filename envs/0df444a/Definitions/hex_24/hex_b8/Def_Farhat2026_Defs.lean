-- Prove2me | Definitions.hex_24.hex_b8.Def_Farhat2026_Defs
-- name    : Farhat2026_Defs
-- status  : Definition
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T00:52:46.814587+00:00
-- url     : https://prove2.me/theorems/24b86ce3-dfda-50e2-8c87-aec54c6caf0b
-- title:
--   Bundles, maximin shares, recipients, extra copies, and the iterated logarithm
-- statement:
--   Goods form a finite type M with additive values v : M -> Q. bundleValue v B is the value of a set B of goods; partBundle f j is the j-th bundle of the division f : M -> Fin n. IsMMS v n mu says mu is the 1-out-of-n maximin share of v: some division into n bundles gives every bundle at least mu, and every division has a bundle worth at most mu. For an allocation A giving agent a the set A a (a good may go to several agents), recipients A g counts the agents receiving g and copyCost A is the number of extra copies, the sum over goods of (recipients - 1), with goods given to nobody counting 0. IsMMSAlloc u mu A says every agent a values its bundle at least mu a. logStar n is the least k such that applying log base 2 k times to n gives at most 1.
-- source:
--   S. Farhat, Maximin shares can require arbitrarily many extra copies, arXiv:2612.21395 (2026), Section 1 (model and definitions of extra copies and log*)

import Mathlib

/-!
# Definitions for Farhat (2026), "Maximin shares can require arbitrarily many extra copies"

arXiv:2612.21395. Agents form a finite type `N`, goods a finite type `M`. A valuation is a function
`v : M → ℚ` (additive: a bundle is worth the sum of its goods).

* `bundleValue v B`: `u(B) = ∑_{g ∈ B} v g`.
* `partBundle f j`: the `j`-th bundle of a division `f : M → Fin n` of all goods into `n` labelled
  (possibly empty) bundles.
* `IsMMS v n μ`: `μ` is the maximin share of valuation `v` with `n` bundles, i.e.
  `μ = max_{f} min_j v(B_j)`; written as: some division has every bundle worth at least `μ`, and
  every division has some bundle worth at most `μ`. With `n = |N|` this is the paper's `μ_a`;
  with `n = r` bundles it is the 1-out-of-`r` share of Section 9.
* `copyCost A`: for an allocation `A : N → Finset M` (each agent receives each good at most once),
  `∑_g max(0, k_g - 1)` where `k_g` is the number of recipients of `g` (natural-number subtraction
  is the `max(0, ·)`).
* `IsMMSAlloc u μ A`: every agent `a` gets value at least `μ a` under its own valuation `u a`.
* `logStar n`: the least `k` such that applying `log₂` (real) `k` times to `n` gives at most `1`.
-/

open Finset

namespace Farhat2026

variable {M N : Type*} [Fintype M] [DecidableEq M] [Fintype N] [DecidableEq N]

/-- Additive value of a bundle. -/
def bundleValue (v : M → ℚ) (B : Finset M) : ℚ := ∑ g ∈ B, v g

/-- The `j`-th bundle of a division of all goods into `n` labelled bundles. -/
def partBundle {n : ℕ} (f : M → Fin n) (j : Fin n) : Finset M := univ.filter (fun g => f g = j)

/-- `μ` is the maximin share of `v` with `n` bundles. -/
def IsMMS (v : M → ℚ) (n : ℕ) (μ : ℚ) : Prop :=
  (∃ f : M → Fin n, ∀ j, μ ≤ bundleValue v (partBundle f j)) ∧
  (∀ f : M → Fin n, ∃ j, bundleValue v (partBundle f j) ≤ μ)

/-- Number of recipients of good `g` in allocation `A`. -/
def recipients (A : N → Finset M) (g : M) : ℕ := (univ.filter (fun a => g ∈ A a)).card

/-- Total number of extra copies used by allocation `A`. -/
def copyCost (A : N → Finset M) : ℕ := ∑ g : M, (recipients A g - 1)

/-- `A` gives every agent at least its share `μ a` under its own valuation `u a`. -/
def IsMMSAlloc (u : N → M → ℚ) (μ : N → ℚ) (A : N → Finset M) : Prop :=
  ∀ a, μ a ≤ bundleValue (u a) (A a)

/-- The iterated logarithm `log* n` (base 2, real logarithms). -/
noncomputable def logStar (n : ℕ) : ℕ :=
  sInf {k : ℕ | (Real.logb 2)^[k] (n : ℝ) ≤ 1}

end Farhat2026


