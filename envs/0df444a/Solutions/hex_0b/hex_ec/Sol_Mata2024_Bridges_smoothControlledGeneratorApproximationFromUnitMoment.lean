-- Prove2me | solution 1 for Mata2024.Bridges.smoothControlledGeneratorApproximationFromUnitMoment
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:54:23.022542+00:00
-- url     : https://prove2.me/submissions/64d2ce99-32f8-4325-a415-4ac0b96225db

import Theorems.hex_a3.hex_c5.Thm_Noba2021_Bridges_actualLevySmoothUniformStep
import Theorems.hex_f7.hex_7b.Thm_Noba2021_Bridges_discountedUniformGeneratorError
import Theorems.hex_34.hex_47.Thm_Noba2021_Bridges_lipschitzAdditiveTransition
import Theorems.hex_49.hex_a9.Thm_Mata2024_Bridges_levyLevelIntegrableFromUnitMoment
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F) (hM : Integrable (M.X 1) P)
    (hBig : IntegrableOn (fun z : ℝ => |z|) {z : ℝ | 1≤|z|} M.ν)
    (w : ℝ → ℝ) (L : ℝ≥0) (hw : LipschitzWith L w) (hD : ContDiff ℝ 3 w)
    (B₂ B₃ : ℝ) (h₂ : 0 ≤ B₂) (h₃ : 0 ≤ B₃)
    (hb₂ : ∀ x, |iteratedDeriv 2 w x|≤B₂) (hb₃ : ∀ x, |iteratedDeriv 3 w x|≤B₃)
    (q a : ℝ) (hq : 0≤q) :
    let Γ := generator M w (deriv w) (iteratedDeriv 2 w)
    let g (x : ℝ) := Γ x-q*w x
    Continuous g ∧ ∃ B : ℝ → ℝ, (∀ t, 0≤B t) ∧ Tendsto B (𝓝[>] (0:ℝ)) (𝓝 0) ∧
      ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), ∀ y∈Icc (0:ℝ) a,
       |Real.exp (-q*t)*(∫ z,w (y+M.X (Real.toNNReal t) z) ∂P)-w y-t*g y|≤t*B t := by
  let Γ := generator M w (deriv w) (iteratedDeriv 2 w)
  let V (t x : ℝ) := ∫ ω,w (x+M.X (Real.toNNReal t) ω) ∂P
  obtain ⟨e,he,hE,heq⟩ :=
    Noba2021.Bridges.actualLevySmoothUniformStep M hBig w L hw hD B₂ B₃ h₂ h₃ hb₂ hb₃
  have hStep : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), ∀ y, |V t y-w y-t*Γ y|≤t*e t := by
    have H : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), t<1 :=
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)
    filter_upwards [H,self_mem_nhdsWithin] with t ht ht₀
    have hp : (0:ℝ)<t := ht₀
    have htr : Real.toNNReal t≤1 := by exact_mod_cast (show (t.toNNReal:ℝ)≤1 by simpa [Real.coe_toNNReal _ hp.le] using ht.le)
    intro y
    simpa only [V,Γ,Real.coe_toNNReal _ hp.le] using heq t.toNNReal
      (Real.toNNReal_pos.mpr hp) htr y
  let f (t x : ℝ) := (V t x-w x)/t
  have hF (t : ℝ) : Continuous (f t) :=
    ((Noba2021.Bridges.lipschitzAdditiveTransition P (M.X t.toNNReal)
      (Mata2024.Bridges.levyLevelIntegrableFromUnitMoment M hM t.toNNReal) w L hw).2.continuous.sub
        hw.continuous).div_const _
  have hUni : TendstoUniformly f Γ (𝓝[>] (0:ℝ)) := by
    rw [Metric.tendstoUniformly_iff]
    intro η hη
    filter_upwards [hStep,hE.eventually (gt_mem_nhds hη),self_mem_nhdsWithin] with t ht ht' ht0
    have hp : (0:ℝ)<t := ht0
    intro x
    rw [dist_comm,Real.dist_eq]
    change |(V t x-w x)/t-Γ x|<η
    rw [show (V t x-w x)/t-Γ x=(V t x-w x-t*Γ x)/t by field_simp [hp.ne'] <;> ring,
      abs_div,abs_of_pos hp]
    exact ((div_le_iff₀ hp).mpr (by simpa only [mul_comm] using ht x)).trans_lt ht'
  have hΓ := hUni.continuous (Eventually.of_forall hF).frequently
  constructor
  · exact hΓ.sub (hw.continuous.const_mul q)
  · obtain ⟨W,hW⟩ := (isCompact_Icc.image hw.continuous).isBounded.subset_ball (0:ℝ)
    obtain ⟨G,hG⟩ := (isCompact_Icc.image hΓ).isBounded.subset_ball (0:ℝ)
    have hBound (k : ℝ → ℝ) (C : ℝ) (h : k '' Icc (0:ℝ) a ⊆ Metric.ball 0 C)
        (y : ℝ) (hy : y∈Icc 0 a) : |k y| ≤ max C 0 := by
      have hh := h (show k y∈k '' Icc (0:ℝ) a from ⟨y,hy,rfl⟩)
      rw [Metric.mem_ball,Real.dist_eq,sub_zero] at hh
      exact hh.le.trans (le_max_left ..)
    exact Noba2021.Bridges.discountedUniformGeneratorError q hq (Icc 0 a) w Γ
      (max W 0) (max G 0) (le_max_right ..) (le_max_right ..)
      (hBound w W hW) (hBound Γ G hG) V e hE he
      (hStep.mono fun _ h _ _ => h _)
