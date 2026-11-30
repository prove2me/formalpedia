-- Prove2me | solution 1 for Kyprianou.Ch05.cosineExponentialSmallMeanV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T20:46:16.831358+00:00
-- url     : https://prove2.me/submissions/e18b9448-0ad5-476e-9ee6-d48b867cecf0

import Mathlib
import Theorems.hex_90.hex_3c.Thm_cosine_sublevel_density
import Theorems.hex_cd.hex_f9.Thm_Kyprianou_Ch05_exponentialSublevelMeanBoundV1
open MeasureTheory Filter Set
open scoped ENNReal
set_option autoImplicit false
theorem solution
    (t : ℝ) (ht : 0 < t) (ε : ℝ≥0∞) (hε : 0 < ε) :
    ∃ M : ℝ, 0 < M ∧ ∀ m y : ℝ, M ≤ m → y ≠ 0 →
      ∃ R : ℝ, ∀ U : ℝ, R ≤ U →
        (∫⁻ u in Icc (0 : ℝ) U,
          ENNReal.ofReal (Real.exp (-2 * t * (m * (1 - Real.cos (u * y))))) ∂volume) *
          (ENNReal.ofReal U)⁻¹ ≤ ε := by
  by_cases htop : ε = ⊤
  · subst ε
    exact ⟨1, zero_lt_one, fun m y hm hy => ⟨1, fun U hU => le_top⟩⟩
  have hpos : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  have hfin : ε / 2 ≠ ⊤ := (lt_of_le_of_lt ENNReal.half_le_self
    (lt_top_iff_ne_top.mpr htop)).ne
  have hδ : 0 < (ε / 2).toReal := ENNReal.toReal_pos hpos.ne' hfin
  have hlim : Tendsto (fun K : ℝ => Real.exp (-(2 * t * K))) atTop (nhds 0) := by
    have h1 : Tendsto (fun K : ℝ => K * (2 * t)) atTop atTop :=
      Tendsto.atTop_mul_const (by linarith : (0 : ℝ) < 2 * t) tendsto_id
    exact Real.tendsto_exp_neg_atTop_nhds_zero.comp (h1.congr fun K => mul_comm _ _)
  obtain ⟨K0, hK0⟩ := eventually_atTop.mp (hlim.eventually (eventually_lt_nhds hδ))
  have hc : ENNReal.ofReal (Real.exp (-2 * t * K0)) ≤ ε / 2 := by
    rw [← ENNReal.ofReal_toReal hfin]
    apply ENNReal.ofReal_le_ofReal
    have he : -2 * t * K0 = -(2 * t * K0) := by ring
    rw [he]
    exact (hK0 K0 le_rfl).le
  obtain ⟨M0, hM0⟩ := cosine_sublevel_density K0 (ε / 2) hpos
  refine ⟨max M0 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  intro m y hm hy
  have hm0 : 0 ≤ m := (zero_le_one.trans (le_max_right _ _)).trans hm
  obtain ⟨R, hR⟩ := hM0 m |y| ((le_max_left _ _).trans hm) (abs_pos.mpr hy)
  refine ⟨max R 1, fun U hU => ?_⟩
  have hUp : 0 < U := (zero_lt_one.trans_le (le_max_right _ _)).trans_le hU
  have he (u : ℝ) : Real.cos (u * y) = Real.cos (u * |y|) := by
    by_cases hp : 0 ≤ y
    · rw [abs_of_nonneg hp]
    · rw [abs_of_neg (lt_of_not_ge hp), mul_neg, Real.cos_neg]
  have hb := Kyprianou.Ch05.exponentialSublevelMeanBoundV1
    (fun u => m * (1 - Real.cos (u * y)))
    (fun u => mul_nonneg hm0 (sub_nonneg.mpr (Real.cos_le_one _))) t ht.le K0 U hUp
  have hs := hR U ((le_max_left _ _).trans hU)
  simp only [he] at hb
  simp only [he]
  exact hb.trans ((add_le_add hc hs).trans_eq (ENNReal.add_halves ε))

