-- Prove2me | solution 1 for Kyprianou.Ch09.B1.sourceRussianGamePremiumAndAllStopsV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T20:24:53.156479+00:00
-- url     : https://prove2.me/submissions/e453c057-b198-4d95-8437-fb8b4935993f

import Definitions.hex_7a.hex_3f.Def_Kyprianou_Ch09_SourceCore
import Theorems.hex_93.hex_40.Thm_Kyprianou_Ch09_B1_sourceRussianScaleZBasicV1
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Definitions.hex_82.hex_14.Def_Kyprianou_Ch09_SourceValues
import Mathlib.Probability.Process.Stopping
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal Topology
open Kyprianou.Ch09.B1

private theorem premiumBound (q a θ : ℝ) (W : ℝ → ℝ) (hq : 0 ≤ q) (ha : 0 ≤ a)
    (hθ : 1 ≤ θ) (hWc : ContinuousOn W (Ici 0)) (hWp : ∀ u ≥ 0, 0 ≤ W u)
    (hTilt : MonotoneOn (fun u => Real.exp (-θ*u)*W u) (Ici 0)) :
    ∀ y ≥ 0, Real.exp y ≤ Real.exp y * scaleZ q W (a-y) ∧
      Real.exp y * scaleZ q W (a-y) ≤ Real.exp y + (scaleZ q W a - 1) := by
  obtain ⟨_, hZzero, hZ⟩ := sourceRussianScaleZBasicV1 q W hq hWc hWp
  intro y hy
  refine ⟨le_mul_of_one_le_right (Real.exp_nonneg _) (hZ _), ?_⟩
  by_cases hay : a ≤ y
  · rw [hZzero _ (sub_nonpos.mpr hay), mul_one]
    exact le_add_of_nonneg_right (sub_nonneg.mpr (hZ a))
  have hy' : y ≤ a := (lt_of_not_ge hay).le
  have hy'' := sub_nonneg.mpr hy'
  have hI (u v : ℝ) (hu : 0 ≤ u) (huv : u ≤ v) : IntervalIntegrable W volume u v :=
    (hWc.mono (fun _ hz => hu.trans hz.1 : Icc u v ⊆ Ici 0)).intervalIntegrable_of_Icc huv
  have hTr (u : ℝ) (hu : 0 ≤ u) : Real.exp y * W u ≤ W (u + y) := by
    have he : (-θ * u) + θ * (u + y) = θ*y := by ring
    have hf : (-θ * (u+y)) + θ * (u+y) = 0 := by ring
    have hm := mul_le_mul_of_nonneg_right
      (hTilt hu (add_nonneg hu hy) (le_add_of_nonneg_right hy)) (Real.exp_nonneg (θ*(u+y)))
    have hg := mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (by nlinarith [mul_nonneg (sub_nonneg.mpr hθ) hy] : y ≤ θ*y)) (hWp u hu)
    have hm' : Real.exp (θ*y) * W u ≤ W (u+y) := by
      calc
        _ = (Real.exp (-θ*u)*W u)*Real.exp (θ*(u+y)) := by
          rw [mul_right_comm, ← Real.exp_add, he]
        _ ≤ (Real.exp (-θ*(u+y))*W (u+y))*Real.exp (θ*(u+y)) := hm
        _ = _ := by rw [mul_right_comm, ← Real.exp_add, hf, Real.exp_zero, one_mul]
    exact hg.trans hm'
  have hC : ContinuousOn (fun u => W (u + y)) (Icc 0 (a-y)) :=
    hWc.comp (continuous_id.add continuous_const).continuousOn
      (fun u hu => add_nonneg hu.1 hy)
  have hh : Real.exp y * (∫ u in (0:ℝ)..(a-y), W u) ≤ ∫ u in y..a, W u := by
    rw [← intervalIntegral.integral_const_mul]
    calc
      _ ≤ ∫ u in (0:ℝ)..(a-y), W (u+y) :=
        intervalIntegral.integral_mono_on hy'' ((hI 0 (a-y) le_rfl hy'').const_mul _)
          (hC.intervalIntegrable_of_Icc hy'') (fun u hu => hTr u hu.1)
      _ = _ := by rw [intervalIntegral.integral_comp_add_right, zero_add, sub_add_cancel]
  have hAll : (∫ u in y..a, W u) ≤ ∫ u in (0:ℝ)..a, W u := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hI 0 y le_rfl hy) (hI y a hy hy')]
    exact le_add_of_nonneg_left (intervalIntegral.integral_nonneg hy (fun u hu => hWp u hu.1))
  simp only [scaleZ, max_eq_left hy'', max_eq_left ha]
  linarith [mul_le_mul_of_nonneg_left (hh.trans hAll) hq]

private theorem upperAllStops {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X : ℝ≥0 → Ω → ℝ) (q x v : ℝ) (hv : 0 ≤ v)
    (hI : ∀ τ, AdmissibleStop F τ → Integrable (russianGain X q x τ) P)
    (hU : ∀ τ, AdmissibleFiniteStop P F τ →
      (∫ w, russianGain X q x τ w ∂P) ≤ v) :
    ∀ τ, AdmissibleStop F τ → (∫ w, russianGain X q x τ w ∂P) ≤ v := by
  intro τ hτ
  let τn := fun (n : ℕ) (w : Ω) => min (τ w) (↑(n : ℝ≥0) : WithTop ℝ≥0)
  have hτn (n : ℕ) : AdmissibleFiniteStop P F (τn n) := by
    refine ⟨(show IsStoppingTime F τ from hτ).min_const _, ?_⟩
    filter_upwards with w
    exact ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_right _ _)
  have hR0 (ρ : Ω → WithTop ℝ≥0) (w : Ω) : 0 ≤ russianGain X q x ρ w := by
    unfold russianGain
    split
    · rfl
    · exact Real.exp_nonneg _
  let K := fun (n : ℕ) w => ENNReal.ofReal (russianGain X q x (τn n) w)
  have hPoint (w : Ω) : ENNReal.ofReal (russianGain X q x τ w) ≤
      liminf (fun n => K n w) atTop := by
    by_cases hw : τ w = ⊤
    · simp only [russianGain, hw, ENNReal.ofReal_zero, zero_le]
    · obtain ⟨t,ht⟩ := WithTop.ne_top_iff_exists.mp hw
      obtain ⟨n,hn⟩ := exists_nat_ge (t : ℝ)
      have he : (fun n => K n w) =ᶠ[atTop] (fun _ => ENNReal.ofReal (russianGain X q x τ w)) := by
        filter_upwards [eventually_ge_atTop n] with m hm
        have hb : t ≤ (m : ℝ≥0) := by exact_mod_cast hn.trans (Nat.cast_le.mpr hm)
        have hc : τn m w = τ w := by
          dsimp [τn]
          rw [min_eq_left]
          rw [← ht]
          exact WithTop.coe_le_coe.mpr hb
        unfold K russianGain
        rw [hc]
      rw [liminf_congr he, liminf_const]
  have hMeas (n : ℕ) : AEMeasurable (K n) P :=
    (hI (τn n) (hτn n).1).aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hN (n : ℕ) : ∫⁻ w, K n w ∂P ≤ ENNReal.ofReal v := by
    dsimp [K]
    rw [← ofReal_integral_eq_lintegral_ofReal (hI (τn n) (hτn n).1) (ae_of_all P (hR0 (τn n)))]
    exact ENNReal.ofReal_le_ofReal (hU (τn n) (hτn n))
  apply (ENNReal.ofReal_le_ofReal_iff hv).1
  rw [ofReal_integral_eq_lintegral_ofReal (hI τ hτ) (ae_of_all P (hR0 τ))]
  exact (lintegral_mono hPoint).trans
    ((lintegral_liminf_le' hMeas).trans (liminf_le_of_frequently_le' (Frequently.of_forall hN)))

theorem solution :
    (∀ (q a θ : ℝ) (W : ℝ → ℝ) (hq : 0 ≤ q) (ha : 0 ≤ a)
    (hθ : 1 ≤ θ) (hWc : ContinuousOn W (Ici 0)) (hWp : ∀ u ≥ 0, 0 ≤ W u)
    (hTilt : MonotoneOn (fun u => Real.exp (-θ*u)*W u) (Ici 0)),
    ∀ y ≥ 0, Real.exp y ≤ Real.exp y * scaleZ q W (a-y) ∧
      Real.exp y * scaleZ q W (a-y) ≤ Real.exp y + (scaleZ q W a - 1)) ∧
    (∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X : ℝ≥0 → Ω → ℝ) (q x v : ℝ) (hv : 0 ≤ v)
    (hI : ∀ τ, AdmissibleStop F τ → Integrable (russianGain X q x τ) P)
    (hU : ∀ τ, AdmissibleFiniteStop P F τ →
      (∫ w, russianGain X q x τ w ∂P) ≤ v),
    ∀ τ, AdmissibleStop F τ → (∫ w, russianGain X q x τ w ∂P) ≤ v) := by
  exact ⟨premiumBound, upperAllStops⟩
