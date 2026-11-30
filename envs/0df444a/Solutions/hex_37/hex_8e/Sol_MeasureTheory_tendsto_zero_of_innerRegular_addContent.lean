-- Prove2me | solution 1 for MeasureTheory.tendsto_zero_of_innerRegular_addContent
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T14:15:56.143423+00:00
-- url     : https://prove2.me/submissions/537c04cd-e39f-44ec-86cc-2e6b6c0006ac

import Definitions.hex_77.hex_f0.Def_SourceProof_9c01f89f5296ffb04439f068
import Mathlib.MeasureTheory.Measure.AddContent
import Mathlib.Topology.Compactness.CompactSystem

/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne, Peter Pfaffelhuber
-/

/-!
# σ-additivity of inner regular contents

An additive content on a ring of sets which is inner regular with respect to a compact system
contained in the ring is σ-additive.

## Main statements

* `tendsto_zero_of_innerRegular_addContent`: such a content is continuous at `∅`.
* `addContent_iUnion_eq_sum_of_innerRegular`: such a content is σ-additive, if it takes finite
  values.
-/

public section

open Filter Set

open scoped ENNReal Topology

open MeasureTheory

variable {α : Type*} {C R : Set (Set α)} {s : ℕ → Set α}


theorem solution (hR : IsSetRing R) (m : AddContent ℝ≥0∞ R)
    (hs : ∀ n, s n ∈ R) (hs_anti : Antitone s) (hs_iInter : ⋂ n, s n = ∅)
    (hC : IsCompactSystem C) (hCR : C ⊆ R)
    (h_reg : ∀ A ∈ R, ∀ ε, 0 < ε → ∃ K ∈ C, K ⊆ A ∧ m (A \ K) ≤ ε) :
    Tendsto (fun n ↦ m (s n)) atTop (𝓝 0) := by
  first
  | exact Prove2MeSourceProof.h_9c01f89f5296ffb04439f068
  | apply Prove2MeSourceProof.h_9c01f89f5296ffb04439f068 <;> assumption
