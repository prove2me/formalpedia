-- Prove2me | Definitions.hex_ab.hex_2b.Def_VSubmissionRecordFixedCoefficient2
-- name    : VSubmissionRecordFixedCoefficient2
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T09:23:32.388113+00:00
-- url     : https://prove2.me/theorems/ab2b747f-da23-50b1-ab8d-5e1a644089f2
-- title:
--   Van der Waerden FixedCoefficient corrected (targets removed)
-- statement:
--   FixedCoefficient module of the uniform van der Waerden construction with the two target theorems removed for separate stub upload (corrected re-upload; the first version accidentally retained the targets). mvp593/math van-der-waerden, retargeted v4.33.1.
-- source:
--   mvp593/math van-der-waerden/publish/Submission/Record/FixedCoefficient.lean (Apache-2.0), retargeted.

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


