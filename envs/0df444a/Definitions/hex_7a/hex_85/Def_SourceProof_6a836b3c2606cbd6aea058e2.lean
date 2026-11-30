-- Prove2me | Definitions.hex_7a.hex_85.Def_SourceProof_6a836b3c2606cbd6aea058e2
-- name    : SourceProof_6a836b3c2606cbd6aea058e2
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T00:46:03.249888+00:00
-- url     : https://prove2.me/theorems/7a85a0dd-40da-4194-af1a-b97261212f65
-- title:
--   Source proof: i Sup edist le i Sup edist chaining Seq
-- statement:
--   This module preserves the source proof of i Sup edist le i Sup edist chaining Seq in the Chaining development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Continuity/Chaining.lean#L252-L298

import Definitions.hex_07.hex_b7.Def_BrownianMotion_Continuity_Chaining_F001_BM8fd8dc52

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


theorem _root_.Prove2MeSourceProof.h_6a836b3c2606cbd6aea058e2 {F : Type*} [PseudoEMetricSpace F] (m : ℕ)
    (X : E → F) (δ : ℝ≥0∞) :
    ⨆ (s : C k) (t : { t : C k // edist s t ≤ δ }), edist (X s) (X t)
    ≤ (⨆ (s : C k) (t : { t : C k // edist s t ≤ δ }),
        edist (X (chainingSeq C s k m)) (X (chainingSeq C t k m)))
      + 2 * ⨆ (s : C k), edist (X s) (X (chainingSeq C s k m))
      := by
  -- Introduce some notation to make the goals easier to read
  let Ck' (s : C k) := { t : C k // edist s t ≤ δ }
  have (s : C k) : Nonempty (Ck' s) := ⟨⟨s, by simp⟩⟩
  let c (s : C k) := chainingSeq C s k m
  -- Trivial case: `C k` is empty
  refine (isEmpty_or_nonempty (C k)).elim (fun _ => by simp) (fun _ => ?_)
  calc ⨆ (s : C k) (t : Ck' s), edist (X s) (X t)
  _ ≤ ⨆ (s : C k) (t : Ck' s),
        edist (X s) (X (c s)) + edist (X (c s)) (X (c t)) + edist (X (c t)) (X t) := by
    gcongr with s t
    exact le_trans (edist_triangle _ (X (c t)) _) (by gcongr; apply edist_triangle)
  _ = ⨆ (s : C k), edist (X s) (X (c s))
        + ⨆ (t : Ck' s), edist (X (c s)) (X (c t)) + edist (X (c t)) (X t) := by
    simp only [ENNReal.add_iSup, add_assoc]
  _ ≤ (⨆ (s : C k), edist (X s) (X (c s)))
        + ⨆ (s : C k) (t : Ck' s), edist (X (c s)) (X (c t)) + edist (X (c t)) (X t) :=
    iSup_le (fun s => by gcongr <;> exact le_iSup_of_le s le_rfl)
  _ = (⨆ (s : C k), edist (X s) (X (c s)))
        + ⨆ (s : C k) (t : Ck' s), edist (X (c t)) (X (c s)) + edist (X (c s)) (X s) := by
    congr 1
    conv_lhs => congr; ext s; rw [iSup_subtype]
    rw [iSup_comm]
    conv_lhs => congr; ext s; congr; ext t; simp only [edist_comm t s]
    conv_lhs => congr; ext s; rw [iSup_subtype']
  _ = (⨆ (s : C k), edist (X s) (X (c s)))
        + ⨆ (s : C k), (⨆ (t : Ck' s), edist (X (c t)) (X (c s))) + edist (X (c s)) (X s) := by
    simp only [ENNReal.iSup_add]
  _ ≤ (⨆ (s : C k), edist (X s) (X (c s)))
        + (⨆ (s : C k) (t : Ck' s),
            edist (X (c t)) (X (c s))) + ⨆ (s : C k), edist (X (c s)) (X s) := by
    rw [add_assoc]
    exact add_le_add_right (iSup_le (fun s => by gcongr <;> exact le_iSup_of_le s le_rfl)) _
  _ = (⨆ (s : C k) (t : Ck' s), edist (X (c s)) (X (c t)))
        + 2 * (⨆ (s : C k), edist (X s) (X (c s))) := by
    conv_lhs => right; congr; ext s; rw [edist_comm]
    conv_rhs => left; congr; ext s; congr; ext t; rw [edist_comm]
    ring
end Sequence


