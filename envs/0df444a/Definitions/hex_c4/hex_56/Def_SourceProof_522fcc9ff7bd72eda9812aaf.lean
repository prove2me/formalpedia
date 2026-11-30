-- Prove2me | Definitions.hex_c4.hex_56.Def_SourceProof_522fcc9ff7bd72eda9812aaf
-- name    : SourceProof_522fcc9ff7bd72eda9812aaf
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T06:37:42.530566+00:00
-- url     : https://prove2.me/theorems/c456bbc3-04f6-42b9-9104-bbdcdc3802d1
-- title:
--   Source proof: inv
-- statement:
--   This module preserves the source proof of inv in the Brownian Motion development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Gaussian/BrownianMotion.lean#L212-L248

import Definitions.hex_13.hex_83.Def_BrownianMotion_Gaussian_BrownianMotion_F000_BM8fd8dc52
import Definitions.hex_46.hex_02.Def_SourceProof_1f87fd336491d2cdcdfcc218
import Definitions.hex_25.hex_f0.Def_SourceProof_3c4eb3425f47951d2028e25e
import Definitions.hex_62.hex_54.Def_SourceProof_61f65f04a2b49a80876eeb1e
import Definitions.hex_52.hex_75.Def_SourceProof_d88be43c97cac7769a856216

/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/-!
# Brownian motion

-/

@[expose] public section

open MeasureTheory NNReal WithLp Finset MeasurableSpace Filtration Filter
open scoped ENNReal NNReal Topology BoundedContinuousFunction

variable {T Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

namespace ProbabilityTheory

section IsPreBrownianReal

variable (X : ℝ≥0 → Ω → ℝ)

variable {X} {P : Measure Ω}

end IsPreBrownianReal

section IsBrownianReal

variable (X : ℝ≥0 → Ω → ℝ)

variable {X}

namespace IsBrownianReal

theorem _root_.Prove2MeSourceProof.h_522fcc9ff7bd72eda9812aaf (h : IsBrownianReal X P) :
    IsBrownianReal (fun t ω ↦ t * (X (1 / t) ω)) P where
  toIsPreBrownianReal := h.toIsPreBrownianReal.inv
  cont := by
    obtain ⟨s, cs, ds⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
    let Y := fun t ω ↦ t * X (1 / t) ω
    have hY : IsPreBrownianReal Y P := h.toIsPreBrownianReal.inv
    have h1 : ∀ᵐ ω ∂P, ∀ q : s, Y q ω = hY.mk Y q ω :=
      haveI : Countable s := cs
      ae_all_iff.2 fun q ↦ ((_root_.Prove2MeSourceProof.h_3c4eb3425f47951d2028e25e (h := hY)) q).symm
    have h2 : ∀ᵐ ω ∂P, Set.EqOn (Y · ω) (hY.mk Y · ω) (s \ {0}) := by
      filter_upwards [h1] with ω hω
      rintro t ⟨ht, -⟩
      exact hω ⟨t, ht⟩
    have h3 : ∀ᵐ ω ∂P, ContinuousOn (Y · ω) {t | t ≠ 0} := by
      filter_upwards [h.cont] with ω hω
      intro t (ht : t ≠ 0)
      simp_rw [Y]
      apply ContinuousAt.continuousWithinAt
      fun_prop (disch := positivity)
    have : ∀ᵐ ω ∂P, ∀ t ≠ 0, Y t ω = hY.mk Y t ω := by
      filter_upwards [h2, h3] with ω h1 h2
      convert h1.of_subset_closure h2 ((_root_.Prove2MeSourceProof.h_1f87fd336491d2cdcdfcc218 (h := hY)) ω |>.continuousOn) (by grind) _
      · rfl
      convert Set.subset_univ _
      exact (ds.sdiff_singleton 0).closure_eq
    have h4 : ∀ᵐ ω ∂P, ∀ t, Y t ω = hY.mk Y t ω := by
      filter_upwards [this, (_root_.Prove2MeSourceProof.h_d88be43c97cac7769a856216 (hX := ((_root_.Prove2MeSourceProof.h_61f65f04a2b49a80876eeb1e (h := hY)).hasLaw_eval 0)))]
        with ω h1 h2 t
      obtain rfl | ht := eq_or_ne t 0
      · simp_all [Y]
      exact h1 t ht
    filter_upwards [h4] with ω h
    simp_rw [Y] at h
    simp_rw [h]
    exact (_root_.Prove2MeSourceProof.h_1f87fd336491d2cdcdfcc218 (h := hY)) ω
end IsBrownianReal

end IsBrownianReal

-- for blueprint

-- for blueprint

section Measure

end Measure

end ProbabilityTheory


