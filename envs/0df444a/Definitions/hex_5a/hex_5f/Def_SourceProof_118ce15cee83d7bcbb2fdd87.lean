-- Prove2me | Definitions.hex_5a.hex_5f.Def_SourceProof_118ce15cee83d7bcbb2fdd87
-- name    : SourceProof_118ce15cee83d7bcbb2fdd87
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T01:20:35.02711+00:00
-- url     : https://prove2.me/theorems/5a5f3c6d-0967-4c17-ace8-93d22a48d6aa
-- title:
--   Source proof: chaining Seq chaining Seq
-- statement:
--   This module preserves the source proof of chaining Seq chaining Seq in the Chaining development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Continuity/Chaining.lean#L150-L165

import Definitions.hex_07.hex_b7.Def_BrownianMotion_Continuity_Chaining_F001_BM8fd8dc52
import Definitions.hex_b0.hex_6f.Def_SourceProof_9b165b2bc30299181093de1b
import Definitions.hex_87.hex_d1.Def_SourceProof_f874903029021e37d1e54d90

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


theorem _root_.Prove2MeSourceProof.h_118ce15cee83d7bcbb2fdd87 (n : ℕ) (hn : n ≤ k) (m : ℕ) (hm : m ≤ n) :
    chainingSeq C (chainingSeq C x k n) n m = chainingSeq C x k m := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hm
  clear hm
  induction l generalizing m with
  | zero => simp
  | succ l ih =>
    rw [_root_.Prove2MeSourceProof.h_9b165b2bc30299181093de1b (by omega), _root_.Prove2MeSourceProof.h_9b165b2bc30299181093de1b (n := m) (by omega)]
    congr 1
    simp only [← ih (m + 1) (by omega)]
    congr 1
    · congr 1
      ring
    ring
end EDist

variable [PseudoEMetricSpace E] {x y : E} {A : Set E} {ε : ℕ → ℝ≥0} {C : ℕ → Finset E} {k n : ℕ}

end Sequence


