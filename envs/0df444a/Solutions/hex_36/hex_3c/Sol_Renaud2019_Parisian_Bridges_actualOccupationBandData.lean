-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.actualOccupationBandData
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T03:50:41.341396+00:00
-- url     : https://prove2.me/submissions/f8c7e7e5-1e0c-4a9e-84e8-e36341346bfe

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Theorems.hex_72.hex_43.Thm_Renaud2019_Parisian_Bridges_occupationCashMeasurable
import Theorems.hex_b0.hex_74.Thm_Renaud2019_Parisian_Bridges_adaptedOccupationDiscount
import Theorems.hex_fb.hex_56.Thm_Renaud2019_Parisian_Bridges_occupationDiscountGlobalExtension
import Theorems.hex_5d.hex_3b.Thm_Renaud2019_Parisian_Bridges_actualControlledReserveOneSidedLimits
import Theorems.hex_6d.hex_8d.Thm_Renaud2019_Parisian_Bridges_nestedAdaptedBandMask
import Theorems.hex_eb.hex_67.Thm_Renaud2019_Parisian_Bridges_initialBandFromRightReserveLimit
import Theorems.hex_f1.hex_b7.Thm_Renaud2019_Parisian_Bridges_initialDividendFundedByReserve
import Theorems.hex_3c.hex_9b.Thm_Renaud2019_Parisian_Bridges_bandBoundFromLeftMask
import Theorems.hex_d5.hex_54.Thm_AvramDividend_Classical_chat04_levy_joint_time_state_measurable
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (D : ℝ≥0 → Ω → ℝ) (x p q R : ℝ) (hD : IsParisianPolicy L x D) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hR : |x| < R) :
    let U := riskProcess L x D
    let V (s : ℝ) := U s.toNNReal
    let B (s : ℝ) (ω : Ω) := Real.exp (-q*(max 0 s)-p*(negativeOccupation U s.toNNReal ω).toReal)
    let S (s : ℝ) : Set Ω := {ω | U s.toNNReal ω ∈ Icc (-R) R ∧
        ∀ a : ℚ, (a : ℝ).toNNReal ≤ s.toNNReal → U (a : ℝ).toNNReal ω ∈ Icc (-R) R}
    let Ui (ω : Ω) := x-rightLimit D 0 ω
    (Antitone S ∧ (∀ s, MeasurableSet[𝓕 s.toNNReal] (S s)) ∧
      MeasurableSet {z : ℝ × Ω | z.2 ∈ S z.1}) ∧
    (Measurable (Function.uncurry B) ∧ (∀ s ω, 0 ≤ B s ω ∧ B s ω ≤ 1) ∧
      (∀ s, Measurable[𝓕 s.toNNReal] (B s)) ∧ (∀ ω, Continuous (fun t => B t ω)) ∧
      (∀ ω, LipschitzOnWith ((p+q).toNNReal) (fun s => B s ω) (Ici 0)) ∧
      (∀ ω, ∀ᵐ s ∂volume, 0 < s →
        HasDerivAt (fun t => B t ω) (-(q+(if V s ω < 0 then p else 0))*B s ω) s)) ∧
    (∀ ω, (∀ᶠ s in 𝓝[>] (0:ℝ), ω ∈ S s) ∧
       Tendsto (fun s => V s ω) (𝓝[>] (0:ℝ)) (𝓝 (Ui ω)) ∧
       Tendsto (fun s => B s ω) (𝓝[>] (0:ℝ)) (𝓝 1)) ∧
    (∀ ω t, 0 < t → (∀ s<t, ω ∈ S s) → V t ω ≤ R) := by
  dsimp only
  let U := riskProcess L x D
  let V (s : ℝ) := U s.toNNReal
  let B (s : ℝ) (ω : Ω) := Real.exp (-q*(max 0 s)-p*(negativeOccupation U s.toNNReal ω).toReal)
  let S₀ (s : ℝ≥0) : Set Ω := {ω | U s ω ∈ Icc (-R) R ∧
      ∀ a : ℚ, (a : ℝ).toNNReal ≤ s → U (a : ℝ).toNNReal ω ∈ Icc (-R) R}
  let S (s : ℝ) := S₀ s.toNNReal
  let Ui (ω : Ω) := x-rightLimit D 0 ω
  have hmU : Measurable (Function.uncurry U) :=
    (measurable_const.add (chat04_levy_joint_time_state_measurable L)).sub hD.2.1
  have hUa (s : ℝ≥0) : Measurable[𝓕 s] (U s) :=
    (measurable_const.add (L.adapted s)).sub (hD.1.2.2.2 s)
  have hmap : Measurable (fun z : ℝ × Ω => (z.1.toNNReal,z.2)) :=
    (measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd
  have hlim (ω : Ω) := Renaud2019.Parisian.Bridges.actualControlledReserveOneSidedLimits L D x hD.1 ω
  obtain ⟨hS₀,hSa,hS₀m⟩ := Renaud2019.Parisian.Bridges.nestedAdaptedBandMask U hUa hmU R
    (fun ω => (hlim ω).2.2.1) (fun ω => (hlim ω).2.2.2)
  have hSb : Antitone S := fun _ _ hab => hS₀ (Real.toNNReal_mono hab)
  have hmB : Measurable (Function.uncurry B) := by
    have H := (Renaud2019.Parisian.Bridges.occupationCashMeasurable L D x hD).1
    exact (((measurable_const.mul (measurable_const.max measurable_fst)).sub
      (measurable_const.mul (H.comp hmap).ennreal_toReal))).exp
  have hBa (s : ℝ) : Measurable[𝓕 s.toNNReal] (B s) := by
    have he : (s.toNNReal:ℝ) = max 0 s := by
      by_cases h : 0 ≤ s
      · rw [max_eq_right h,Real.coe_toNNReal _ h]
      · rw [max_eq_left (le_of_not_ge h),Real.toNNReal_eq_zero.mpr (le_of_not_ge h)]
        rfl
    simpa only [B,he,U] using
      Renaud2019.Parisian.Bridges.adaptedOccupationDiscount L x D hD.1 s.toNNReal p q
  have hB (ω : Ω) := Renaud2019.Parisian.Bridges.occupationDiscountGlobalExtension U ω
    (hmU.comp (measurable_id.prodMk measurable_const)) p q hp hq
  refine ⟨⟨hSb,fun s => hSa s.toNNReal,hmap hS₀m⟩,
    ⟨hmB,fun s ω => (hB ω).2.1 s,hBa,fun ω => (hB ω).2.2.1,
      fun ω => (hB ω).2.2.2.1,fun ω => (hB ω).2.2.2.2⟩,?_ ,?_⟩
  · intro ω
    obtain ⟨hU₀,_,_,hUb,_⟩ := Renaud2019.Parisian.Bridges.initialDividendFundedByReserve L D x hD ω
    have h₀ : V 0 ω = x := by simpa [V,U] using hU₀
    have hLR : Tendsto (fun s => V s ω) (𝓝[>] (0:ℝ)) (𝓝 (Ui ω)) := by
      simpa only [V,Ui,Real.toNNReal_zero,L.X_zero,add_zero] using (hlim ω).2.1 0 le_rfl
    have h0 : V 0 ω ∈ Icc (-R) R := by
      rw [h₀]; exact ⟨by linarith [neg_abs_le x],by linarith [le_abs_self x]⟩
    have h0R : Ui ω ∈ Ioo (-R) R := by
      change x-rightLimit D 0 ω ∈ Ioo (-R) R
      exact ⟨by linarith [neg_abs_le (x-rightLimit D 0 ω)],by linarith [le_abs_self (x-rightLimit D 0 ω)]⟩
    refine ⟨?_,hLR,?_⟩
    · have hInit := Renaud2019.Parisian.Bridges.initialBandFromRightReserveLimit _ (Ui ω) R h0 h0R hLR
      filter_upwards [hInit,self_mem_nhdsWithin] with s hs hsp
      have hsp' : 0 < s := hsp
      have hs₀ : 0 ≤ s := hsp'.le
      change U s.toNNReal ω ∈ Icc (-R) R ∧
        ∀ a : ℚ, (a : ℝ).toNNReal ≤ s.toNNReal → U (a : ℝ).toNNReal ω ∈ Icc (-R) R
      refine ⟨hs s ⟨hs₀,le_rfl⟩,fun a ha => ?_⟩
      have ha' : ((a:ℝ).toNNReal:ℝ) ≤ s := by
        exact (Real.coe_toNNReal _ hs₀) ▸ (show ((a:ℝ).toNNReal:ℝ) ≤ (s.toNNReal:ℝ) from ha)
      have H := hs ((a:ℝ).toNNReal:ℝ) ⟨NNReal.coe_nonneg _,ha'⟩
      change U (((a:ℝ).toNNReal:ℝ).toNNReal) ω ∈ Icc (-R) R at H
      simpa only [Real.toNNReal_coe] using H
    · have H : Tendsto (fun s => B s ω) (𝓝[>] (0:ℝ)) (𝓝 (B 0 ω)) :=
        (hB ω).2.2.1.continuousAt.continuousWithinAt
      have hB0 : B 0 ω = 1 := (hB ω).1
      rw [hB0] at H
      exact H
  · intro ω t ht hleft
    exact Renaud2019.Parisian.Bridges.bandBoundFromLeftMask (fun s => V s ω) {s | ω ∈ S s} R
      (fun s hs => (show U s.toNNReal ω ∈ Icc (-R) R from hs.1).2) (hlim ω).1 t ht hleft
