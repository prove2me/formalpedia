-- Prove2me | Definitions.hex_6b.hex_fc.Def_SourceProof_29ad23fc6f2192f506aebb6b
-- name    : SourceProof_29ad23fc6f2192f506aebb6b
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T01:59:15.023376+00:00
-- url     : https://prove2.me/theorems/6bfce8ef-2004-5b4e-bf84-10c081822155
-- title:
--   Source proof: edist chaining Seq le
-- statement:
--   This module preserves the source proof of edist chaining Seq le in the Chaining development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Continuity/Chaining.lean#L217-L233

import Definitions.hex_07.hex_b7.Def_BrownianMotion_Continuity_Chaining_F001_BM8fd8dc52
import Definitions.hex_3e.hex_f5.Def_SourceProof_29e3ad0d988e69fed49b5d5c

/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne, Markus Himmel
-/

/-!
# Chaining

Given finite sets `C n` that cover a set `A` at scales `ε n`, chaining approximates a point
`x ∈ C k` successively by points of `C (k - 1)`, `C (k - 2)`, ..., `C 0`. Bounds on the increments
of a process along these chains give bounds on its suprema over `A`.

## Main definitions

* `Finset.nearestPt s x`: a point of the finite set `s` that is closest to `x`.
* `chainingSeq C x k n`: the approximation of `x` at level `n`. It is `x` for `k ≤ n`, and the
  nearest point in `C n` of the approximation at level `n + 1` for `n < k`.

## Main statements

* `edist_chainingSeq_le_sum`: if each `C i` is an `ε i`-cover of `A` contained in `A` and
  `x ∈ C k`, the distance between `x` and its approximation at level `m ≤ k` is at most
  `∑ i ∈ Finset.range (k - m), ε (m + i)`.
* `edist_chainingSeq_pow_two_le`: for the scales `ε₀ * 2⁻¹ ^ i`, the approximations at level
  `m` of `x ∈ C k` and `y ∈ C n` are at distance at most `edist x y + ε₀ * 4 * 2⁻¹ ^ m`.
* `iSup_edist_le_iSup_edist_chainingSeq`: the supremum of `edist (X s) (X t)` over the pairs of
  points of `C k` at distance at most `δ` is bounded by the same supremum for their approximations
  at level `m`, plus twice the supremum of `edist (X s) (X (chainingSeq C s k m))`.

## References

* [R. Vershynin, *High-dimensional probability*, Chapter 8][vershynin2018high]
* [M. Talagrand, *Upper and lower bounds for stochastic processes*][talagrand2014]
-/

@[expose] public section

open Metric
open scoped ENNReal NNReal

variable {E : Type*}

namespace Finset

section EDist

variable [EDist E] {s : Finset E} {x y : E}

end EDist

end Finset

section NearestPt

variable [PseudoEMetricSpace E] {x y : E} {A : Set E} {C C₁ C₂ : Finset E} {ε ε₁ ε₂ : ℝ≥0}

end NearestPt

section Sequence

section EDist

variable [EDist E] {x : E} {C : ℕ → Finset E} {k n : ℕ}

end EDist

variable [PseudoEMetricSpace E] {x y : E} {A : Set E} {ε : ℕ → ℝ≥0} {C : ℕ → Finset E} {k n : ℕ}


theorem _root_.Prove2MeSourceProof.h_29ad23fc6f2192f506aebb6b (hC : ∀ i, IsCover (ε i) A (C i)) (hCA : ∀ i, (C i : Set E) ⊆ A)
    (hxA : x ∈ C k) (hyA : y ∈ C n) (m : ℕ) (hm : m ≤ k) (hn : m ≤ n) :
    edist (chainingSeq C x k m) (chainingSeq C y n m)
      ≤ edist x y + ∑ i ∈ Finset.range (k - m), (ε (m + i) : ℝ≥0∞)
        + ∑ j ∈ Finset.range (n - m), (ε (m + j) : ℝ≥0∞) := by
  calc
      edist (chainingSeq C x k m) (chainingSeq C y n m)
    ≤ edist (chainingSeq C x k m) x + edist x (chainingSeq C y n m) :=
        edist_triangle _ _ _
  _ ≤ edist (chainingSeq C x k m) x + (edist x y + edist y (chainingSeq C y n m)) :=
        add_le_add_right (edist_triangle _ _ _) _
  _ = edist x y + edist (chainingSeq C x k m) x + edist y (chainingSeq C y n m) := by
        abel
  _ ≤ edist x y + ∑ i ∈ Finset.range (k - m), (ε (m + i) : ℝ≥0∞)
          + ∑ j ∈ Finset.range (n - m), (ε (m + j) : ℝ≥0∞) := by
        gcongr <;> (try rw [edist_comm y]) <;> apply _root_.Prove2MeSourceProof.h_29e3ad0d988e69fed49b5d5c <;> assumption
end Sequence


