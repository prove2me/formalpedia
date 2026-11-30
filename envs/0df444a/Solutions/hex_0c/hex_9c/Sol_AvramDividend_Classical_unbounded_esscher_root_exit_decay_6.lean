-- Prove2me | solution 6 for AvramDividend.Classical.unbounded_esscher_root_exit_decay
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-10-24T15:15:15.161814+00:00
-- url     : https://prove2.me/submissions/2fb47935-e93c-41f0-b85e-e9371df37570

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_e6.hex_61.Def_AvramDividend_Classical_ScaleFunction
import Theorems.hex_f0.hex_96.Thm_AvramDividend_Classical_unbounded_fixedroot_decay_of_corrected_exit_identity
import Theorems.hex_6d.hex_39.Thm_AvramDividend_Classical_unbounded_corrected_exit_scale_identity
set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open AvramDividend.Classical MeasureTheory Set
open scoped NNReal ENNReal

theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    (q : ℝ) (hq : 0 < q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hnbv : ¬ X.BoundedVariation)
    (φ : ℝ) (hφ : 0 < φ) (hroot : X.ψ φ = q) :
    ∀ x y : ℝ, 0 < x → x ≤ y →
      W x ≤ Real.exp (-φ * (y - x)) * W y := by
  -- Reduction via the Proved fixed-root converter: the Esscher-root decay is the
  -- analytic consequence of the unbounded corrected exit identity, which is
  -- banked as sketch 14539 (SKETCH_ACCEPTED) on 6d3911f8. Principal lemma:
  -- unbounded_fixedroot_decay_of_corrected_exit_identity (Proved).
  -- Exact unresolved identity at this level: none (frontier: aed50a34 Open leaf
  -- behind the 6d3911f8 sketch).
  -- CE repair (parent 14541, E01 TYPE_MISMATCH): the converter concludes with
  -- `Real.exp (-φ * (y - x))` while the target states `Real.exp (-(φ * (y - x)))`.
  -- `neg_mul` (pinned: `-a * b = -(a * b)`) bridges the negation placement.
  have h := AvramDividend.Classical.unbounded_fixedroot_decay_of_corrected_exit_identity
    X q hq W hW hnbv φ hφ hroot
    (fun a x ha hx0 hxa =>
      AvramDividend.Classical.unbounded_corrected_exit_scale_identity
        X q hq W hW hnbv a x ha hx0 hxa)
  simpa only [neg_mul] using h
