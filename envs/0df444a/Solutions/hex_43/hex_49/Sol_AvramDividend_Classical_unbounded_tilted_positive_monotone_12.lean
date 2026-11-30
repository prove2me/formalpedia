-- Prove2me | solution 12 for AvramDividend.Classical.unbounded_tilted_positive_monotone
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-10-28T12:31:23.487097+00:00
-- url     : https://prove2.me/submissions/be417837-582b-499e-9f1d-c4ed55c8f105

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_e6.hex_61.Def_AvramDividend_Classical_ScaleFunction
import Theorems.hex_cf.hex_e6.Thm_AvramDividend_Classical_positive_esscher_root_of_unbounded_variation
import Theorems.hex_e5.hex_05.Thm_AvramDividend_Classical_scaleFunction_strict_pos_of_unbounded_variation
import Theorems.hex_68.hex_03.Thm_AvramDividend_Classical_unbounded_esscher_root_first_passage_scale_decay
import Theorems.hex_d9.hex_75.Thm_AvramDividend_Classical_exit_decay_implies_tilted_monotone

set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open AvramDividend.Classical MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    (q : ℝ) (hq : 0 < q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hnbv : ¬ X.BoundedVariation) :
    (∀ x : ℝ, 0 < x → 0 < W x) ∧
      ∃ φ : ℝ, 0 < φ ∧
        MonotoneOn (fun x : ℝ => Real.exp (-φ * x) * W x) (Ioi 0) := by
  have hpos : ∀ x : ℝ, 0 < x → 0 < W x :=
    AvramDividend.Classical.scaleFunction_strict_pos_of_unbounded_variation
      X q W hW hnbv
  obtain ⟨φ, hφ, hroot⟩ :=
    AvramDividend.Classical.positive_esscher_root_of_unbounded_variation
      X hnbv q hq
  have hdecay : ∀ x y : ℝ, 0 < x → x ≤ y →
      W x ≤ Real.exp (-(φ * (y - x))) * W y :=
    AvramDividend.Classical.unbounded_esscher_root_first_passage_scale_decay
      X q hq W hW hnbv φ hφ hroot
  have hbound : ∀ x y : ℝ, 0 < x → x ≤ y →
      W x ≤ Real.exp (-φ * (y - x)) * W y := by
    simpa [neg_mul] using hdecay
  have hmono : MonotoneOn (fun x : ℝ => Real.exp (-φ * x) * W x) (Ioi 0) :=
    AvramDividend.Classical.exit_decay_implies_tilted_monotone W φ hbound
  exact ⟨hpos, φ, hφ, hmono⟩
