-- Prove2me | solution 1 for komlos_reciprocal_cauchy_subsequence
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T08:56:22.006356+00:00
-- url     : https://prove2.me/submissions/5b6173e4-4dca-4978-a6e6-8c5bac00f2f7

import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.MeasureTheory.Group.Arithmetic

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

theorem solution {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (Y : ℕ → Ω → ℝ≥0∞) (hY : ∀ n, Measurable (Y n))
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hc : ∀ ε : ℝ, 0 < ε → ∃ N, ∀ n m, N ≤ n → N ≤ m →
      (∫ ω, (((1 + Y n ω)⁻¹ : ℝ≥0∞).toReal -
        ((1 + Y m ω)⁻¹ : ℝ≥0∞).toReal)^2 ∂P) < ε) :
    ∃ (u : ℕ → ℕ) (L : Ω → ℝ≥0∞), (∀ n, n ≤ u n) ∧ Measurable L ∧
      ∀ᵐ ω ∂P, Tendsto (fun n => Y (u n) ω) atTop (𝓝 (L ω)) := by
  let Z (n : ℕ) (ω : Ω) : ℝ := ((1 + Y n ω)⁻¹ : ℝ≥0∞).toReal
  have hZm (n : ℕ) : Measurable (Z n) :=
    ((measurable_const.add (hY n)).inv).ennreal_toReal
  have hfin (n : ℕ) (ω : Ω) : (1 + Y n ω)⁻¹ ≠ (∞ : ℝ≥0∞) :=
    ENNReal.inv_ne_top.mpr (by simp)
  have hZle (n : ℕ) (ω : Ω) : Z n ω ≤ 1 := by
    have h : (1 + Y n ω)⁻¹ ≤ (1 : ℝ≥0∞) :=
      ENNReal.inv_le_one.mpr (by simp)
    simpa [Z] using ENNReal.toReal_mono ENNReal.one_ne_top h
  have hZ0 (n : ℕ) (ω : Ω) : 0 ≤ Z n ω := ENNReal.toReal_nonneg
  have hLp (n : ℕ) : MemLp (Z n) 2 P :=
    MemLp.of_bound (hZm n).aestronglyMeasurable 1
      (Eventually.of_forall fun ω => by rw [Real.norm_of_nonneg (hZ0 n ω)]; exact hZle n ω)
  let G (n : ℕ) : Lp ℝ 2 P := (hLp n).toLp (Z n)
  have hG (n : ℕ) : G n =ᵐ[P] Z n := (hLp n).coeFn_toLp
  have hdist (n m : ℕ) : dist (G n) (G m) =
      (∫ ω, (Z n ω - Z m ω)^2 ∂P) ^ (2 : ℝ)⁻¹ := by
    rw [dist_eq_norm, Lp.norm_def]
    have hsub : (⇑(G n - G m)) =ᵐ[P] Z n - Z m :=
      (Lp.coeFn_sub _ _).trans ((hG n).sub (hG m))
    rw [eLpNorm_congr_ae hsub]
    rw [toReal_eLpNorm ((hZm n).sub (hZm m)).aestronglyMeasurable]
    change lpNorm (Z n - Z m) 2 P = _
    rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num)
      ((hZm n).sub (hZm m)).aestronglyMeasurable]
    norm_num only [ENNReal.toReal_ofNat]
    congr 1
    apply integral_congr_ae
    filter_upwards [] with ω
    simp [Real.norm_eq_abs, sq_abs]
  have hC : CauchySeq G := by
    rw [Metric.cauchySeq_iff]
    intro ε he
    obtain ⟨N, hN⟩ := hc (ε ^ 2) (by positivity)
    refine ⟨N, fun n hn m hm => ?_⟩
    rw [hdist]
    have h0 : 0 ≤ ∫ ω, (Z n ω - Z m ω)^2 ∂P :=
      integral_nonneg fun ω => sq_nonneg _
    rw [← one_div, ← Real.sqrt_eq_rpow]
    exact (Real.sqrt_lt' he).2 (hN n m hn hm)
  obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete hC
  have hmeas := tendstoInMeasure_of_tendsto_Lp hg
  obtain ⟨u, hu, htu⟩ := hmeas.exists_seq_tendsto_ae
  have hgZ : ∀ᵐ ω ∂P, ∀ n, G n ω = Z n ω := ae_all_iff.2 hG
  have hgM : AEStronglyMeasurable (⇑g) P := Lp.aestronglyMeasurable g
  let z := hgM.mk g
  have hz : g =ᵐ[P] z := hgM.ae_eq_mk
  let L (ω : Ω) : ℝ≥0∞ := (ENNReal.ofReal (z ω))⁻¹ - 1
  refine ⟨u, L, fun n => hu.id_le n, ?_, ?_⟩
  · exact ((hgM.stronglyMeasurable_mk.measurable.ennreal_ofReal).inv).sub measurable_const
  · filter_upwards [htu, hgZ, hz] with ω hω hωG hωz
    have ht : Tendsto (fun n => Z (u n) ω) atTop (𝓝 (z ω)) := by
      simpa only [hωG, hωz] using hω
    have he := ENNReal.continuous_ofReal.continuousAt.tendsto.comp ht
    have hi := (tendsto_inv_iff.2 he)
    have hs := (ENNReal.continuous_sub_right 1).continuousAt.tendsto.comp hi
    have hident (n : ℕ) : (ENNReal.ofReal (Z (u n) ω))⁻¹ - 1 = Y (u n) ω := by
      simp only [Z, ENNReal.ofReal_toReal (hfin _ _), inv_inv]
      simp
    simpa only [Function.comp_def, hident, L] using hs
