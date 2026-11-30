-- Prove2me | solution 1 for GrothendieckBessel.main_proof
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T11:57:40.654356+00:00
-- url     : https://prove2.me/submissions/f81f1cdb-653d-4143-830a-54597028a08e

import Definitions.hex_a5.hex_a7.Def_Lean_Code_AbstractBessel
import Definitions.hex_d1.hex_b7.Def_Lean_Code_MainTheorem
import Theorems.hex_ac.hex_36.Thm_GrothendieckBessel_besselGram_finite_positive_contraction
import Theorems.hex_93.hex_33.Thm_GrothendieckBessel_countable_unit_interval_realization
import Theorems.hex_72.hex_be.Thm_OlevskiiGram_extendByZero_castSucc
import Theorems.hex_1a.hex_86.Thm_OlevskiiGram_extendByZero_last
attribute [local simp] OlevskiiGram.extendByZero_castSucc
attribute [local simp] OlevskiiGram.extendByZero_last



set_option autoImplicit true
noncomputable section
open MeasureTheory
open scoped BigOperators ComplexConjugate InnerProductSpace
open GrothendieckBessel
namespace GrothendieckBessel
theorem _root_.solution
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (x : ℕ → H) (hx : BesselSequenceBoundOne x) :
    ∃ f : ℕ → ℝ → ℂ,
      (∀ j, AEStronglyMeasurable (f j) μ) ∧
      (∀ j t, t ∈ unitInterval → ‖f j t‖ ≤ 1) ∧
      ∀ j k,
        ⟪x k, x j⟫_ℂ =
          ∫ t in unitInterval, f j t * star (f k t) := by
  have hgram : FiniteHermitianPositiveContraction (besselGram x) :=
    besselGram_finite_positive_contraction x hx
  rcases countable_unit_interval_realization (besselGram x) hgram with
    ⟨f, hfMeas, hfBound, hfMoment⟩
  refine ⟨f, hfMeas, hfBound, ?_⟩
  intro j k
  have h := hfMoment j k
  simpa [besselGram, l2InnerOn, μOn] using h.symm
end GrothendieckBessel
