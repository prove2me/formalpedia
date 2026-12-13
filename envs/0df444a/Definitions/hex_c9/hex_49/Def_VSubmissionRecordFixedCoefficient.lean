-- Prove2me | Definitions.hex_c9.hex_49.Def_VSubmissionRecordFixedCoefficient
-- name    : VSubmissionRecordFixedCoefficient
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T09:20:49.234061+00:00
-- url     : https://prove2.me/theorems/c949486a-6231-5da5-82f0-e365deb3de19
-- title:
--   Van der Waerden module Submission.Record.FixedCoefficient
-- statement:
--   Module `Submission.Record.FixedCoefficient` of the uniform van der Waerden lower-bound construction (anchored repeats; every real coefficient c<1/8 works with a threshold uniform in the number of colors). Definitions and proved lemmas from mvp593/math van-der-waerden, retargeted to Lean v4.33.1.
-- source:
--   mvp593/math van-der-waerden/publish (Apache-2.0). Retargeted v4.34.1->v4.33.1 (Basic imports, ite/dite/prod renames incl. GroupWithZero import, convert and gcongr fixes).

import Definitions.hex_ce.hex_fe.Def_VSubmissionRecordFixedOuter
import Definitions.hex_b8.hex_68.Def_VSubmissionRecordOneNinthSharedDescriptors
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

namespace OAI.QuantitativeVanDerWaerden

open Filter

section
variable [cfg : FixedCoeff]

/-- On the realized family, the new test implies the fixed, weaker light
threshold needed by the affine high-light union bound. -/
theorem fixed_short_avoids {k : ℕ} (s : OneNinthPrimeScale k) (o : OneNinthOuterChoice s) :
    OneNinthShortAvoids s o := by
  intro w hw hshort hbad
  apply o.balanced w hw (by linarith only [hshort.2])
  unfold shortBad at *
  obtain ⟨b,hb⟩ := (mem_weightedBad _ _ _ _).mp hbad
  apply (mem_weightedBad _ _ _ _).mpr
  refine ⟨b, le_trans ?_ hb⟩
  exact mul_le_mul_of_nonneg_right (by linarith only [fcEsmall])
    (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)

/-- Any heavy label forces a return at the dilation cutoff. Thus outside
the affine case all positions are light, so the sharp density applies. -/
theorem fixed_nonaffine_rich {k : ℕ} (s : OneNinthPrimeScale k) (o : OneNinthOuterChoice s)
    (hk : 5 ≤ k) (hM : 0 < fixedScale k) (hM2 : fixedScale k ^ 2 ≤ k)
    (a d : CyclicGroup s.q s.D) (hd : d ≠ 0)
    (ha : (a, d) ∉ CyclicColoring.affineProgressions s.q s.D (oneNinthSourceDilation k) k)
    (b : Bool) : OneNinthTargetRich s o a d b := by
  let w := oneNinthFullLabelWord s s.mesh (oneNinthSourceDilation k)
    (oneNinthSourceUniformCount s) (oneNinthSourceUniformCount_pos s) a d
  have hl (β) : fixedScale k * wordMultiplicity w β ≤ k := by
    by_contra! h
    have hh : k < fixedScale k * (oneNinthLabelFiber s a d β).card := by
      rw [card_oneNinthLabelFiber]
      exact h
    obtain ⟨j,u,R⟩ := oneNinth_heavy_label_has_return_at_scale s a d β (fixedScale k) hM o.small hh
    have hu := R.gap_le_of_density hM hM2 hh
    have hdiv : u ∣ oneNinthSourceDilation k :=
      short_period_dvd_dilation R.gap_pos hu (by have := o.small; omega)
    exact ha ((CyclicColoring.mem_affineProgressions (a,d)).mpr
      ⟨hd, OneNinthOuterChoice.heavyReturn_affine s R o.small hk hdiv⟩)
  have h := fixed_all_light w o.color (o.balanced w (o.word_mem a d)) hl (!b)
  change fcG * (k:ℝ) ≤ (Finset.univ.filter fun i => o.color (w i) ≠ b).card
  have heq : (Finset.univ.filter fun i => o.color (w i) ≠ b) =
      (Finset.univ.filter fun i => o.color (w i) = !b) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    cases b <;> cases o.color (w i) <;> decide
  rw [heq]
  exact h

theorem uniformTarget_cofinal : UniformTarget fcC := by
  apply uniformTarget_fortySevenOverFourHundred_of_sharp_outer
  filter_upwards [fixed_outer_choice, eventually_fixedScale_return_bounds,
    eventually_ge_atTop (5 : ℕ)] with k hc hs hk s
  obtain ⟨o⟩ := hc s
  exact ⟨o, fixed_short_avoids s o, fixed_nonaffine_rich s o hk hs.1 hs.2.2⟩

end

/-- Every fixed real coefficient below one eighth works, with one threshold
for all numbers of colors. No uniformity in the coefficient is asserted. -/
theorem uniformTarget_lt_one_eighth {c : ℝ} (hc : c < 1/8) : UniformTarget c := by
  obtain ⟨e, he, hu⟩ := exists_rat_btwn
    (show (0:ℝ) < min (1/1000000000000) ((1/8 - c)/2) from
      lt_min (by norm_num) (by linarith))
  obtain ⟨hs, hd⟩ := lt_min_iff.mp hu
  let cfg : FixedCoeff := ⟨e, Rat.cast_pos.mp he, by
    apply (Rat.cast_lt (K := ℝ)).mp
    simpa using hs⟩
  apply uniformTarget_mono _ uniformTarget_cofinal
  rw [fcCe]
  change c ≤ 1/8 - 2 * (e:ℝ)
  linarith


