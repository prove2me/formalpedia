-- Prove2me | solution 1 for RefractedLevy2010.Bridges.refractedMovingKernelLimit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T14:56:16.696002+00:00
-- url     : https://prove2.me/submissions/db66f2ef-c843-492b-a338-5351970ea4e3

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory Set Filter RefractedLevy2010
open scoped Topology NNReal ENNReal
noncomputable section

theorem solution (W V : ℝ → ℝ) (δ b x y : ℝ) (X Y : ℕ → ℝ)
    (hX : Tendsto X atTop (𝓝 x)) (hY : Tendsto Y atTop (𝓝 y))
    (hy : y ≤ b) (hYn : ∀ᶠ n in atTop,Y n ≤ b)
    (hW : Continuous W) (hV : Continuous V) (hV0 : ∀ t<0,V t=0)
    (hVn : ∀ t,0≤V t) (hVm : Monotone V)
    (hD : ∀ L ≥ (0:ℝ),IntegrableOn (deriv W) (Ioc 0 L))
    (hDn : ∀ t,0≤deriv W t) :
    Tendsto (fun n => w W V δ b (X n) (Y n)) atTop (𝓝 (w W V δ b x y)) := by
  let R := max (x-y) 0+1
  have hR : 0≤R := by dsimp [R]; linarith [le_max_right (x-y) (0:ℝ)]
  let μ := volume.restrict (Ioc (0:ℝ) R)
  let F (p q s : ℝ) := if b-q<s then V (p-q-s)*deriv W s else 0
  have hR' : x-y<R := by dsimp [R]; linarith [le_max_left (x-y) (0:ℝ)]
  have hEq (p q : ℝ) (hq : q≤b) (hp : p-q≤R) :
      (∫ z in b..p,V (p-z)*deriv W (z-q)) = ∫ s,F p q s ∂μ := by
    have hTr := intervalIntegral.integral_comp_sub_right
      (fun s => V (p-q-s)*deriv W s) q (a := b) (b := p)
    have heq : (fun z => V (p-q-(z-q))*deriv W (z-q)) =
        fun z => V (p-z)*deriv W (z-q) := by
      funext z
      rw [show p-q-(z-q)=p-z by ring]
    rw [heq] at hTr
    rw [hTr] -- translate the integration interval
    by_cases h : b≤p
    · rw [intervalIntegral.integral_of_le (sub_le_sub_right h q)]
      have hs : Ioc (b-q) (p-q) ⊆ Ioc 0 R :=
        Ioc_subset_Ioc (sub_nonneg.mpr hq) hp
      have hE : (Ioc (b-q) (p-q)).indicator (fun s => V (p-q-s)*deriv W s) =ᵐ[μ] F p q := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc (μ := volume) (s := Ioc (0:ℝ) R)]
          with s hs
        by_cases hl : b-q<s
        · by_cases hu : s≤p-q
          · simp [F,hl,indicator_of_mem (show s ∈ Ioc (b-q) (p-q) from ⟨hl,hu⟩)]
          · rw [indicator_of_notMem (fun H : s∈Ioc (b-q) (p-q) => hu H.2),show F p q s=V (p-q-s)*deriv W s from if_pos hl,
              hV0 _ (sub_neg.mpr (lt_of_not_ge hu)),zero_mul]
        · simp [F,hl,indicator_of_notMem (fun H : s∈Ioc (b-q) (p-q) => hl H.1)]
      rw [← integral_congr_ae hE,integral_indicator measurableSet_Ioc,Measure.restrict_restrict
        measurableSet_Ioc,inter_eq_left.mpr hs]
    · have hlt := lt_of_not_ge h
      rw [intervalIntegral.integral_symm,intervalIntegral.integral_of_le (by linarith : p-q≤b-q)]
      have hI : (∫ s in Ioc (p-q) (b-q),V (p-q-s)*deriv W s)=0 := by
        rw [setIntegral_congr_fun measurableSet_Ioc (g := fun _ => 0)]
        · simp
        · intro s hs
          simp [hV0 _ (sub_neg.mpr hs.1)]
      rw [hI,neg_zero]
      have H : ∀ s,F p q s=0 := by
        intro s
        dsimp [F]; split_ifs with H
        · rw [hV0 _ (by linarith),zero_mul]
        · rfl
      simp [H]
  have hM (p q : ℝ) : AEStronglyMeasurable (F p q) μ :=
    (((hV.measurable.comp (measurable_const.sub measurable_id)).mul (measurable_deriv W)).ite
      (measurableSet_lt measurable_const measurable_id) measurable_const).aestronglyMeasurable
  have hBd (p q : ℝ) (h : p-q≤R) : ∀ᵐ s ∂μ, ‖F p q s‖ ≤ V R*deriv W s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc (μ := volume) (s := Ioc (0:ℝ) R)] with s hs
    dsimp only [F]
    split_ifs
    · rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hVn _) (hDn _))]
      exact mul_le_mul_of_nonneg_right (hVm (by linarith [hs.1])) (hDn _)
    · simpa only [norm_zero] using mul_nonneg (hVn R) (hDn s)
  have hJ : Tendsto (fun n => ∫ s,F (X n) (Y n) s ∂μ) atTop (𝓝 (∫ s,F x y s ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun s => V R * deriv W s)
    · exact .of_forall fun n => hM _ _
    · exact ((tendsto_order.mp (hX.sub hY)).2 _ hR').mono (fun _ hn => hBd _ _ hn.le)
    · exact (hD R hR).const_mul _
    · filter_upwards [μ.ae_ne (b-y)] with s hs
      have hj : Tendsto (fun n => b-Y n) atTop (𝓝 (b-y)) := tendsto_const_nhds.sub hY
      rcases lt_or_gt_of_ne hs with h|h
      · have H : Tendsto (fun n : ℕ => (0:ℝ)) atTop (𝓝 0) := tendsto_const_nhds
        rw [show F x y s=0 from if_neg h.not_gt]
        refine H.congr' ?_
        filter_upwards [(tendsto_order.mp hj).1 _ h] with n hN
        rw [show F (X n) (Y n) s=0 from if_neg hN.not_gt]
      · rw [show F x y s=V (x-y-s)*deriv W s from if_pos h]
        refine (((hV.continuousAt.tendsto.comp ((hX.sub hY).sub tendsto_const_nhds))).mul_const _).congr' ?_
        filter_upwards [(tendsto_order.mp hj).2 _ h] with n hN
        rw [show F (X n) (Y n) s=V (X n-Y n-s)*deriv W s from if_pos hN]
        rfl
  have hWc := hW.continuousAt.tendsto.comp (hX.sub hY)
  have hI : Tendsto (fun n => ∫ z in b..X n,V (X n-z)*deriv W (z-Y n)) atTop
      (𝓝 (∫ z in b..x,V (x-z)*deriv W (z-y))) := by
    rw [hEq x y hy hR'.le]
    refine hJ.congr' ?_
    filter_upwards [hYn,(tendsto_order.mp (hX.sub hY)).2 _ hR'] with n hn hR
    exact (hEq _ _ hn hR.le).symm
  exact hWc.add (hI.const_mul δ)
