-- Prove2me | solution 1 for MarkovScattering.GraphMomentum.Polygon.bubble4_not_integrable
-- status  : ACCEPTED   (prove)
-- author  : @jleeg
-- created : 2026-11-30T04:23:29.216577+00:00
-- url     : https://prove2.me/submissions/79e9788b-6976-4d79-8014-613cbccb1bcb

import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

set_option autoImplicit false
open MeasureTheory Set
noncomputable section

private theorem not_integrable_radial :
    ¬ Integrable (fun k : Fin 4 → ℝ => ((1 + ‖k‖^2)^2)⁻¹) := by
  intro h
  have h' := (integrable_fun_norm_addHaar (volume : Measure (Fin 4 → ℝ))
    (f := fun r : ℝ => ((1+r^2)^2)⁻¹)).mp h
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h'
  have htail := h'.mono_set (Ioi_subset_Ioi (by norm_num : (0 : ℝ) ≤ 1))
  have hi : IntegrableOn (fun r : ℝ => (r^(-1 : ℝ))) (Ioi 1) := by
    have hh := htail.const_mul (4 : ℝ)
    refine hh.mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr' : 1 < r := hr
    have hpos : 0 < r := by linarith
    simp only [show 4-1 = 3 by decide, smul_eq_mul]
    rw [Real.norm_eq_abs, Real.rpow_neg_one, abs_of_nonneg (inv_nonneg.mpr hpos.le)]
    have hb : 1 + r^2 ≤ 2*r^2 := by nlinarith
    have hb' : (1 + r^2)^2 ≤ (2*r^2)^2 := by gcongr
    rw [← div_eq_mul_inv, ← mul_div_assoc, inv_eq_one_div, div_le_div_iff₀ hpos (by positivity)]
    convert hb' using 1 <;> first | rfl | ring
  have := (integrableOn_Ioi_rpow_iff (by norm_num : (0 : ℝ)<1)).mp hi
  linarith

private def denominator (m : ℝ) (s k : Fin 4 → ℝ) :=
  m^2 + ∑ j, (k j+s j)^2

private def upperConstant (m : ℝ) (s : Fin 4 → ℝ) :=
  m^2 + 2*(∑ j, (s j)^2) + 8

private theorem upper_bound (m : ℝ) (s k : Fin 4 → ℝ) :
    denominator m s k ≤ upperConstant m s * (1+‖k‖^2) := by
  have h (j : Fin 4) : (k j+s j)^2 ≤ 2*‖k‖^2 + 2*(s j)^2 := by
    have hn : |k j| ≤ ‖k‖ := by
      simpa only [Real.norm_eq_abs] using
        (pi_norm_le_iff_of_nonneg (norm_nonneg k)).1 le_rfl j
    have hsq : (k j)^2 ≤ ‖k‖^2 := by
      rw [← sq_abs (k j)]
      gcongr
    nlinarith [sq_nonneg (k j-s j)]
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun j _ => h j)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum] at hs
  norm_num at hs
  unfold denominator upperConstant
  have hsum : 0 ≤ ∑ j, (s j)^2 := Finset.sum_nonneg fun j _ => sq_nonneg _
  nlinarith [mul_nonneg (sq_nonneg m) (sq_nonneg ‖k‖),
    mul_nonneg hsum (sq_nonneg ‖k‖)]

theorem solution {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (s t : Fin 4 → ℝ) :
    ¬ Integrable (fun k : Fin 4 → ℝ =>
      (a^2 + ∑ j, (k j+s j)^2)⁻¹ * (b^2 + ∑ j, (k j+t j)^2)⁻¹) := by
  intro h
  change Integrable (fun k => (denominator a s k)⁻¹ * (denominator b t k)⁻¹) at h
  apply not_integrable_radial
  have hm : Continuous (fun k : Fin 4 → ℝ => ((1+‖k‖^2)^2)⁻¹) := by
    apply Continuous.inv₀ (by fun_prop)
    intro k
    positivity
  refine (h.const_mul (upperConstant a s * upperConstant b t)).mono' hm.aestronglyMeasurable ?_
  filter_upwards with k
  have hda : 0 < denominator a s k := by
    unfold denominator
    exact add_pos_of_pos_of_nonneg (sq_pos_of_pos ha) (Finset.sum_nonneg fun j _ => sq_nonneg _)
  have hdb : 0 < denominator b t k := by
    unfold denominator
    exact add_pos_of_pos_of_nonneg (sq_pos_of_pos hb) (Finset.sum_nonneg fun j _ => sq_nonneg _)
  have hc (m : ℝ) (q : Fin 4 → ℝ) : 0 < upperConstant m q := by
    unfold upperConstant
    positivity
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), ← mul_inv,
    ← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (mul_pos hda hdb), one_mul]
  calc
    _ ≤ (upperConstant a s * (1+‖k‖^2)) * (upperConstant b t * (1+‖k‖^2)) :=
      mul_le_mul (upper_bound a s k) (upper_bound b t k) hdb.le (mul_nonneg (hc a s).le (by positivity))
    _ = _ := by ring
