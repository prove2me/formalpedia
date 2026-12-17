-- Prove2me | Definitions.hex_fc.hex_49.Def_AnonPricingLarge_Mechanism
-- name    : AnonPricingLarge_Mechanism
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T20:31:27.911616+00:00
-- url     : https://prove2.me/theorems/fc49a96d-e74d-540f-a115-1cfae3128a3a
-- title:
--   Revelation mechanism $M=(x,p)$
-- statement:
--   A **revelation mechanism** $M=(x,p)$ (Section 2, *Mechanisms*) for $n$ agents: an allocation rule $x:\mathbb R^n\to\mathbb R^n$, $x_i(v)$ being the probability that agent $i$ wins a unit at the reported profile $v$, and a payment rule $p:\mathbb R^n\to\mathbb R^n$.
--
--   The constraints $x_i\in[0,1]$, $\sum_i x_i\le k$, measurability and IC/IR are the clauses of `IsFeasibleBIC`.
-- source:
--   Jin and Li, Anonymous Pricing in Large Markets, arXiv:2601.16488v1, Section 2 (Mechanisms), p. 4

import Mathlib

open MeasureTheory
open scoped ENNReal

namespace AnonPricingLarge

/-- **Revelation mechanism `M = (x, p)`.** Jin and Li, *Anonymous Pricing in Large Markets*,
arXiv:2601.16488v1, Section 2 (Mechanisms), p. 4: "A revelation mechanism `M = (x, p)` is determined by the
allocation rule `x : ℝ^n → [0, 1]^n` such that `Σ_i x_i(v) ≤ k`, and the payment rule `p : ℝ^n → ℝ^n`."

A mechanism for `n` agents is a pair of maps from reported profiles `v : Fin n → ℝ` to allocations
`alloc v i` (the probability that agent `i` gets a unit) and payments `pay v i`.

**Formalization Note.** The range constraint `x_i ∈ [0, 1]`, the supply constraint `Σ_i x_i ≤ k`,
measurability and IC/IR are the clauses of `IsFeasibleBIC`, not part of the structure. -/
structure Mechanism (n : ℕ) where
  /-- allocation rule `x`: `alloc v i` is the probability that agent `i` wins a unit -/
  alloc : (Fin n → ℝ) → Fin n → ℝ
  /-- payment rule `p`: `pay v i` is agent `i`'s payment -/
  pay : (Fin n → ℝ) → Fin n → ℝ

end AnonPricingLarge


