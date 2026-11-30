-- Prove2me | Definitions.hex_ae.hex_2a.Def_SourceProof_6aebf038c4865bf4438737fd
-- name    : SourceProof_6aebf038c4865bf4438737fd
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T00:48:29.61579+00:00
-- url     : https://prove2.me/theorems/ae2aece6-ed8b-5b21-9daa-4f88d058f5ca
-- title:
--   Source proof: add Content i Union eq sum of inner Regular
-- statement:
--   This module preserves the source proof of add Content i Union eq sum of inner Regular in the Compact System development. The pinned source is adapted to the target Mathlib revision; the compatibility transformation is recorded separately.
-- source:
--   https://github.com/leanprover-community/mathlib4/blob/6135ffb78e8bcd3fcc8ec02f3f82ea0b0737358b/Mathlib/MeasureTheory/Measure/AddContent/CompactSystem.lean#L69-L81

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

namespace MeasureTheory

variable {α : Type*} {C R : Set (Set α)} {s : ℕ → Set α}


theorem _root_.Prove2MeSourceProof.h_6aebf038c4865bf4438737fd (hR : IsSetRing R) (m : AddContent ℝ≥0∞ R)
    (hm_ne_top : ∀ s ∈ R, m s ≠ ∞)
    (hC : IsCompactSystem C) (hCR : C ⊆ R)
    (h_reg : ∀ A ∈ R, ∀ ε, 0 < ε → ∃ K ∈ C, K ⊆ A ∧ m (A \ K) ≤ ε)
    ⦃f : ℕ → Set α⦄ (hf : ∀ i, f i ∈ R) (hUf : (⋃ i, f i) ∈ R)
    (h_disj : Pairwise (Function.onFun Disjoint f)) :
    m (⋃ i, f i) = ∑' i, m (f i) :=
  addContent_iUnion_eq_sum_of_tendsto_zero hR m hm_ne_top
    (fun _ hs hs_anti hs_iInter ↦
      _root_.Prove2MeSourceProof.h_9c01f89f5296ffb04439f068 hR m hs hs_anti hs_iInter hC hCR h_reg)
    hf hUf h_disj
end MeasureTheory


