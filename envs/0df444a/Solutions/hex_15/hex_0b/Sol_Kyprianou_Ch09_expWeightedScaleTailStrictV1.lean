-- Prove2me | solution 1 for Kyprianou.Ch09.expWeightedScaleTailStrictV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T18:42:20.488885+00:00
-- url     : https://prove2.me/submissions/fd7d6fee-f609-4161-a401-3e483539ceb0

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.Set

set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal

/-- A nondecreasing scale function which rises again beyond a point has a
strictly larger exponentially weighted tail than the constant at that point. -/
theorem solution (W : ℝ → ℝ) (t : ℝ)
    (hW : MonotoneOn W (Ici t))
    (hi : IntegrableOn (fun y : ℝ => Real.exp (-y) * W y) (Ioi t))
    (hRise : ∃ s : ℝ, t < s ∧ W t < W s) :
    Real.exp (-t) * W t <
      ∫ y in Ioi t, Real.exp (-y) * W y := by
  let f := fun y : ℝ => Real.exp (-y) * W y
  let g := fun y : ℝ => Real.exp (-y) * W t
  let ν := volume.restrict (Ioi t)
  have hg : Integrable g ν := (integrableOn_exp_neg_Ioi t).mul_const _
  have hp : 0 ≤ᵐ[ν] f - g := by
    apply (ae_restrict_iff' measurableSet_Ioi).2
    exact ae_of_all _ fun y hy => by
      have hty : t < y := hy
      exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left
        (hW (show t ∈ Ici t from mem_Ici.mpr le_rfl) (show y ∈ Ici t from hty.le) hty.le)
        (Real.exp_nonneg _))
  obtain ⟨s, hts, hs⟩ := hRise
  have hV : ν (Function.support (f - g)) ≠ 0 := by
    have hsub : Ioo s (s + 1) ⊆ Function.support (f - g) := by
      intro y hy
      have hty : t < y := hts.trans hy.1
      exact (sub_pos.mpr (mul_lt_mul_of_pos_left
        (hs.trans_le (hW (show s ∈ Ici t from hts.le) hty.le hy.1.le))
        (Real.exp_pos _))).ne'
    have hsmall : ν (Ioo s (s + 1)) = 1 := by
      have hS : Ioo s (s + 1) ⊆ Ioi t := fun _ hy => hts.trans hy.1
      rw [Measure.restrict_apply measurableSet_Ioo, inter_eq_left.mpr hS, Real.volume_Ioo,
        add_sub_cancel_left, ENNReal.ofReal_one]
    exact ne_of_gt (zero_lt_one.trans_le (hsmall ▸ measure_mono hsub))
  have hI := (integral_pos_iff_support_of_nonneg_ae hp (hi.sub hg)).2 (pos_iff_ne_zero.mpr hV)
  change 0 < ∫ y, f y - g y ∂ν at hI
  have hf : Integrable f ν := hi
  rw [integral_sub hf hg, sub_pos] at hI
  have hgI : ∫ y, g y ∂ν = Real.exp (-t) * W t := by
    change (∫ y in Ioi t, Real.exp (-y) * W t) = _
    rw [integral_mul_const, integral_exp_neg_Ioi]
  rw [hgI] at hI
  exact hI
