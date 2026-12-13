-- Prove2me | solution 1 for RefractedLevy2010.Bridges.randomRoughDriver
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T11:06:56.466012+00:00
-- url     : https://prove2.me/submissions/bd9146b9-9321-4d94-bb4c-48373b033eb2

import Mathlib
import Theorems.hex_e5.hex_8b.Thm_RefractedLevy2010_Bridges_roughDriverLevelAvoidance

open MeasureTheory Set Filter
open scoped Topology ENNReal

theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : ℝ → Ω → ℝ) (hF : Measurable (Function.uncurry F)) (δ : ℝ)
    (hSmall : ∀ t : ℝ, 0 < t →
      Tendsto (fun h : ℝ => P {ω | |F (t+h) ω-F t ω| ≤ δ*h}) (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    ∀ᵐ ω ∂P, ∀ (C : ℝ → ℝ) (b : ℝ), Measurable C →
      (∀ t s : ℝ, 0 ≤ t → t ≤ s → 0 ≤ C s-C t ∧ C s-C t ≤ δ*(s-t)) →
      ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), F t ω-C t ≠ b := by
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  let m : Measure ℝ := volume.restrict (Ioc 0 1)
  let e : ℕ → ℝ := fun n => 1 / ((n : ℝ)+1)
  have he (n : ℕ) : 0 < e n := by dsimp [e]; positivity
  let G (n : ℕ) (z : (ℝ × Ω) × ℝ) : ℝ≥0∞ :=
    if |F (z.1.1+e n*z.2) z.1.2-F z.1.1 z.1.2| ≤ δ*(e n*z.2) then 1 else 0
  let K (n : ℕ) (z : ℝ × Ω) : ℝ≥0∞ := ∫⁻ u, G n (z,u) ∂m
  have hG (n : ℕ) : Measurable (G n) := by
    have ht : Measurable (fun z : (ℝ × Ω) × ℝ => z.1.1) :=
      measurable_fst.comp measurable_fst
    have hω : Measurable (fun z : (ℝ × Ω) × ℝ => z.1.2) :=
      measurable_snd.comp measurable_fst
    have he' : Measurable (fun z : (ℝ × Ω) × ℝ => e n*z.2) :=
      measurable_const.mul measurable_snd
    have ha := hF.comp ((ht.add he').prodMk hω)
    have hb := hF.comp (ht.prodMk hω)
    exact measurable_const.ite (measurableSet_le ((ha.sub hb).abs) (measurable_const.mul he')) measurable_const
  have hK (n : ℕ) : Measurable (K n) := (hG n).lintegral_prod_right'
  have hEL (t : ℝ) (ht : 0 < t) : Tendsto (fun n => ∫⁻ ω, K n (t,ω) ∂P) atTop (𝓝 0) := by
    let H (n : ℕ) (u : ℝ) : ℝ≥0∞ := ∫⁻ ω, G n ((t,ω),u) ∂P
    have hH (n : ℕ) : Measurable (fun z : Ω × ℝ => G n ((t,z.1),z.2)) :=
      (hG n).comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
    have heq (n : ℕ) : (∫⁻ ω, K n (t,ω) ∂P) = ∫⁻ u, H n u ∂m :=
      lintegral_lintegral_swap (hH n).aemeasurable
    simp_rw [heq]
    have hZ : (∫⁻ _u, (0 : ℝ≥0∞) ∂m) = 0 := lintegral_zero
    rw [← hZ]
    apply tendsto_lintegral_of_dominated_convergence (fun _ => 1)
    · exact fun n => (hH n).lintegral_prod_left'
    · exact fun n => Eventually.of_forall fun u => by
        dsimp [H]
        refine (lintegral_mono (g := fun _ => 1) fun ω => ?_).trans_eq (by simp)
        dsimp [G]
        split_ifs <;> simp
    · simp [m]
    · filter_upwards [ae_restrict_mem measurableSet_Ioc (μ := volume) (s := Ioc (0 : ℝ) 1)] with u hu
      have hε : Tendsto (fun n => e n*u) atTop (𝓝[>] (0 : ℝ)) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall fun n => mul_pos (he n) hu.1⟩
        simpa only [zero_mul] using
          (tendsto_one_div_add_atTop_nhds_zero_nat : Tendsto e atTop (𝓝 0)).mul_const u
      have hHq (n : ℕ) : H n u = P {ω | |F (t+e n*u) ω-F t ω| ≤ δ*(e n*u)} := by
        change (∫⁻ ω, ({ω | |F (t+e n*u) ω-F t ω| ≤ δ*(e n*u)} : Set Ω).indicator
          (fun _ => (1 : ℝ≥0∞)) ω ∂P) = _
        apply lintegral_indicator_one
        exact measurableSet_le (((hF.comp (measurable_const.prodMk measurable_id)).sub
          (hF.comp (measurable_const.prodMk measurable_id))).abs) measurable_const
      simpa only [hHq,Function.comp_def] using (hSmall t ht).comp hε
  have hz : ∀ᵐ t ∂μ, ∀ᵐ ω ∂P, liminf (fun n => K n (t,ω)) atTop = 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi (μ := volume)] with t ht
    have HH := lintegral_liminf_le (u := atTop) (f := fun n ω => K n (t,ω)) (μ := P)
      (fun n => (hK n).comp (measurable_const.prodMk measurable_id))
    rw [(hEL t ht).liminf_eq] at HH
    exact (lintegral_eq_zero_iff (Measurable.liminf
      (fun n => (hK n).comp (measurable_const.prodMk measurable_id)))).mp (le_antisymm HH bot_le)
  have hsw : ∀ᵐ ω ∂P, ∀ᵐ t ∂μ, liminf (fun n => K n (t,ω)) atTop = 0 :=
    (Measure.ae_ae_comm
      (show MeasurableSet {z : ℝ × Ω | liminf (fun n => K n z) atTop = 0} from
        measurableSet_eq_fun (Measurable.liminf hK) measurable_const)).mp hz
  filter_upwards [hsw] with ω hω
  have hmF : Measurable (fun t => F t ω) := hF.comp (measurable_id.prodMk measurable_const)
  apply RefractedLevy2010.Bridges.roughDriverLevelAvoidance (fun t => F t ω) hmF δ
  refine hω.mono fun t ht => ?_
  have hEq (n : ℕ) : K n (t,ω) =
      ENNReal.ofReal (((n : ℝ)+1) * ∫ s in t..(t+e n),
        if |F s ω-F t ω| ≤ δ*(s-t) then (1 : ℝ) else 0) := by
    let f : ℝ → ℝ := fun s => if |F s ω-F t ω| ≤ δ*(s-t) then 1 else 0
    have hfm : Measurable f := measurable_const.ite
      (measurableSet_le (hmF.sub measurable_const).abs
        (measurable_const.mul (measurable_id.sub measurable_const))) measurable_const
    have heq : (fun u => G n ((t,ω),u)) = fun u => ENNReal.ofReal (f (t+e n*u)) := by
      funext u
      simp only [G,f,add_sub_cancel_left]
      split_ifs <;> simp
    have hi : IntervalIntegrable (fun u => f (t+e n*u)) volume 0 1 :=
      (intervalIntegrable_const (c := (1 : ℝ))).mono_fun
        (hfm.comp (measurable_const.add (measurable_const.mul measurable_id))).aestronglyMeasurable
        (Eventually.of_forall fun u => by dsimp [f]; split_ifs <;> simp)
    have hn0 : ∀ᵐ u ∂m, 0 ≤ f (t+e n*u) := Eventually.of_forall fun u => by
      dsimp [f]
      split_ifs <;> simp
    change (∫⁻ u, G n ((t,ω),u) ∂m) = _
    simp_rw [heq]
    rw [← ofReal_integral_eq_lintegral_ofReal hi.1 hn0,← intervalIntegral.integral_of_le zero_le_one]
    have hx := intervalIntegral.integral_comp_mul_left (a := 0) (b := 1)
      (f := fun u : ℝ => f (t+u)) (he n).ne'
    simp only [mul_zero,mul_one,smul_eq_mul] at hx
    rw [hx]
    have hy := intervalIntegral.integral_comp_add_left (a := 0) (b := e n) f t
    rw [hy,add_zero]
    simp [e,add_comm,f]
  simpa only [hEq] using ht
