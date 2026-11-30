-- Prove2me | solution 1 for OpenProblems.QEDE005.volume_U_tendsto
-- status  : ACCEPTED   (prove)
-- author  : @nirsi_math
-- created : 2026-11-29T02:12:28.811123+00:00
-- url     : https://prove2.me/submissions/4a681c76-4795-4c69-88a8-eb7097a328c3

import Mathlib
import Definitions.hex_c0.hex_15.Def_QED_E005

namespace OpenProblems.QEDE005
noncomputable section
open MeasureTheory Filter
open scoped Topology

private def square : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | |x 0| < 1 ∧ |x 1| < 1}

private lemma U_mono {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) : U a ⊆ U b := by
  intro x hx
  simp only [U, Set.mem_ofPred_eq] at hx ⊢
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hx0lt : |x 0| < 1 := by
    by_contra h
    push Not at h
    have h1 : (1 : ℝ) ≤ |x 0| ^ a := by
      simpa using Real.rpow_le_rpow zero_le_one h (le_of_lt ha0)
    nlinarith [Real.rpow_nonneg (abs_nonneg (x 1)) a]
  have hx1lt : |x 1| < 1 := by
    by_contra h
    push Not at h
    have h1 : (1 : ℝ) ≤ |x 1| ^ a := by
      simpa using Real.rpow_le_rpow zero_le_one h (le_of_lt ha0)
    nlinarith [Real.rpow_nonneg (abs_nonneg (x 0)) a]
  have h0 : |x 0| ^ b ≤ |x 0| ^ a := by
    rcases lt_or_eq_of_le (abs_nonneg (x 0)) with h | h
    · exact Real.rpow_le_rpow_of_exponent_ge h (le_of_lt hx0lt) hab
    · rw [← h]
      simp [Real.zero_rpow, ha0.ne', hb0.ne']
  have h1 : |x 1| ^ b ≤ |x 1| ^ a := by
    rcases lt_or_eq_of_le (abs_nonneg (x 1)) with h | h
    · exact Real.rpow_le_rpow_of_exponent_ge h (le_of_lt hx1lt) hab
    · rw [← h]
      simp [Real.zero_rpow, ha0.ne', hb0.ne']
  linarith

private lemma U_subset_square {a : ℝ} (ha : 2 ≤ a) : U a ⊆ square := by
  intro x hx
  simp only [U, square, Set.mem_ofPred_eq] at hx ⊢
  have ha0 : 0 < a := by linarith
  constructor
  · by_contra h
    push Not at h
    have h1 : (1 : ℝ) ≤ |x 0| ^ a := by
      simpa using Real.rpow_le_rpow zero_le_one h (le_of_lt ha0)
    nlinarith [Real.rpow_nonneg (abs_nonneg (x 1)) a]
  · by_contra h
    push Not at h
    have h1 : (1 : ℝ) ≤ |x 1| ^ a := by
      simpa using Real.rpow_le_rpow zero_le_one h (le_of_lt ha0)
    nlinarith [Real.rpow_nonneg (abs_nonneg (x 0)) a]

private lemma iUnion_U_max_eq_square :
    (⋃ p : ℝ, U (max p 0 + 2)) = square := by
  ext x
  constructor
  · intro hx
    rcases Set.mem_iUnion.mp hx with ⟨p, hp⟩
    exact U_subset_square (by have h : 0 ≤ max p 0 := le_max_right _ _; linarith) hp
  · intro hx
    simp only [square, Set.mem_ofPred_eq] at hx
    obtain ⟨hx0, hx1⟩ := hx
    set a : ℝ := max |x 0| |x 1| with ha_def
    have ha_lt : a < 1 := by
      rw [ha_def]
      exact max_lt hx0 hx1
    have ha_neg : -1 < a := by
      have h0 : 0 ≤ a := by rw [ha_def]; positivity
      linarith
    have htend : Tendsto (fun t : ℝ => a ^ t) atTop (nhds 0) :=
      tendsto_rpow_atTop_of_base_lt_one a ha_neg ha_lt
    have hev : ∀ᶠ t : ℝ in atTop, a ^ t < 1 / 2 :=
      htend.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
    rcases eventually_atTop.mp hev with ⟨T, hT⟩
    refine Set.mem_iUnion.mpr ⟨max T 0, ?_⟩
    have hTle : T ≤ max T 0 := le_max_left _ _
    have hpow : a ^ (max T 0 + 2) < 1 / 2 := hT (max T 0 + 2) (by linarith)
    have h0 : |x 0| ^ (max T 0 + 2) ≤ a ^ (max T 0 + 2) := by
      rw [ha_def]
      exact Real.rpow_le_rpow (abs_nonneg _) (le_max_left _ _) (by positivity)
    have h1 : |x 1| ^ (max T 0 + 2) ≤ a ^ (max T 0 + 2) := by
      rw [ha_def]
      exact Real.rpow_le_rpow (abs_nonneg _) (le_max_right _ _) (by positivity)
    have hmax : max (max T 0) 0 = max T 0 := max_eq_left (le_max_right T 0)
    simp only [U, Set.mem_ofPred_eq, hmax]
    linarith

private lemma volume_square : volume square = 4 := by
  have hmp : MeasurePreserving (⇑(MeasurableEquiv.toLp 2 (Fin 2 → ℝ))) volume volume := by
    simpa [MeasurableEquiv.coe_toLp] using PiLp.volume_preserving_toLp (Fin 2)
  have hpre : (⇑(MeasurableEquiv.toLp 2 (Fin 2 → ℝ))) ⁻¹' square
      = Set.univ.pi (fun _ : Fin 2 => Set.Ioo (-1 : ℝ) 1) := by
    ext x
    simp [square, Set.mem_pi, Fin.forall_fin_two, abs_lt, MeasurableEquiv.coe_toLp]
  rw [← hmp.measure_preimage_equiv square, hpre, volume_pi_pi]
  simp [Real.volume_Ioo]
  norm_num

theorem volume_U_tendsto :
    Filter.Tendsto (fun p : ℝ => (volume (U p)).toReal) Filter.atTop (nhds 4) := by
  let s : ℝ → Set (EuclideanSpace ℝ (Fin 2)) := fun p => U (max p 0 + 2)
  have hmono : Monotone s := by
    intro p q hpq
    exact U_mono (by have h : 0 ≤ max p 0 := le_max_right _ _; linarith)
      (by have h : max p 0 ≤ max q 0 := max_le_max_right 0 hpq; linarith)
  have hunion : (⋃ p : ℝ, s p) = square := by
    simpa [s] using iUnion_U_max_eq_square
  have hvol : Tendsto (fun p : ℝ => volume (s p)) atTop (nhds (4 : ENNReal)) := by
    have h := tendsto_measure_iUnion_atTop (μ := volume) hmono
    change Tendsto (fun p : ℝ => volume (s p)) atTop
      (nhds (volume (⋃ p, s p))) at h
    simpa [hunion, volume_square] using h
  have hshift : Tendsto (fun p : ℝ => p - 2) atTop atTop := by
    simpa [sub_eq_add_neg] using Filter.tendsto_atTop_add_const_right atTop (-2 : ℝ) tendsto_id
  have hvol_shift : Tendsto (fun p : ℝ => volume (s (p - 2))) atTop (nhds (4 : ENNReal)) :=
    hvol.comp hshift
  have hvol' : Tendsto (fun p : ℝ => volume (U p)) atTop (nhds (4 : ENNReal)) := by
    refine hvol_shift.congr' ?_
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with p hp
    have hmax : max (p - 2) 0 = p - 2 := max_eq_left (by linarith)
    simp [s, hmax, sub_add_cancel]
  have htoReal : Tendsto (fun x : ENNReal => x.toReal) (nhds (4 : ENNReal)) (nhds (4 : ℝ)) := by
    simpa using ENNReal.tendsto_toReal (by norm_num : (4 : ENNReal) ≠ ⊤)
  exact htoReal.comp hvol'

end
end OpenProblems.QEDE005

open MeasureTheory Filter in
/-- Submission wrapper: the target theorem `volume_U_tendsto`. -/
theorem solution :
    Filter.Tendsto (fun p : ℝ => (volume (OpenProblems.QEDE005.U p)).toReal)
      Filter.atTop (nhds 4) :=
  OpenProblems.QEDE005.volume_U_tendsto
