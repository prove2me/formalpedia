-- Prove2me | Definitions.hex_08.hex_e5.Def_SourceProof_8a183f5f5830b70983c5bb61
-- name    : SourceProof_8a183f5f5830b70983c5bb61
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T01:35:55.967815+00:00
-- url     : https://prove2.me/theorems/08e594ae-d5b6-57cb-be20-730d20c7a3b8
-- title:
--   Source proof: edist chaining Seq add one
-- statement:
--   This module preserves the source proof of edist chaining Seq add one in the Chaining development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Continuity/Chaining.lean#L191-L198

import Definitions.hex_9c.hex_4a.Def_SourceProof_0e025886b8b958548f7abd70
import Definitions.hex_de.hex_a7.Def_SourceProof_1311ec0419bb40a82f294e79
import Definitions.hex_b0.hex_6f.Def_SourceProof_9b165b2bc30299181093de1b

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


theorem _root_.Prove2MeSourceProof.h_8a183f5f5830b70983c5bb61 (hC : ∀ i, IsCover (ε i) A (C i))
    (hCA : ∀ i, (C i : Set E) ⊆ A) (hxA : x ∈ C k) (n : ℕ) (hn : n < k) :
    edist (chainingSeq C x k (n + 1)) (chainingSeq C x k n) ≤ ε n := by
  rw [_root_.Prove2MeSourceProof.h_9b165b2bc30299181093de1b hn]
  refine (_root_.Prove2MeSourceProof.h_0e025886b8b958548f7abd70 (hC := (hC n))) (hCA (n + 1) (_root_.Prove2MeSourceProof.h_1311ec0419bb40a82f294e79
    (fun i ↦ (hC i).nonempty ⟨x, hCA k hxA⟩) hxA (by omega)))
end Sequence


