-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.generatorAboveOfScaleHarmonic
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T23:51:45.73693+00:00
-- url     : https://prove2.me/submissions/0d64df38-0f1c-45f5-85f8-f61ebf33d3dd

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Theorems.hex_b2.hex_c5.Thm_LoeffenRenaud2010_Bridges_barrier_tangent_generator_comparison
import Theorems.hex_f4.hex_64.Thm_AvramDividend_Classical_levy_generatorIntegrable_const_mul
import Theorems.hex_9f.hex_96.Thm_AvramDividend_Classical_levy_generator_const_mul
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Convex.Function
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

private theorem tangentValues (Z g : ℝ → ℝ) (b x : ℝ) (hbx : b < x)
    (hZ : Continuous Z) (hmonoZ : Monotone Z) (hZb : 0 ≤ Z b)
    (hgb : 0 < g b) (hmono : MonotoneOn g (Ici b))
    (hder : ∀ t ∈ Ioo b x, HasDerivAt Z (g t) t) :
    let f := fun y => if y ≤ b then Z y / g b else y-b+Z b/g b
    let j := fun y => Z y / g x
    j x ≤ f x ∧ ∀ y ≤ x, f y - j y ≤ f x - j x := by
  dsimp only
  let T : ℝ → ℝ := fun y => y-b+Z b/g b-Z y/g x
  have hbgx : g b ≤ g x := hmono (mem_Ici.mpr (le_refl b)) (mem_Ici.mpr hbx.le) hbx.le
  have hgx : 0 < g x := hgb.trans_le hbgx
  have hT : MonotoneOn T (Icc b x) := by
    have hc : Continuous T :=
      ((continuous_id.sub continuous_const).add continuous_const).sub
        (hZ.div_const _)
    have hd (t : ℝ) (ht : t ∈ Ioo b x) :
        HasDerivAt T (1 - g t / g x) t :=
      (((hasDerivAt_id t).sub_const b).add_const (Z b/g b)).sub
        ((hder t ht).div_const _)
    refine monotoneOn_of_deriv_nonneg (convex_Icc b x) hc.continuousOn ?_ ?_
    · rw [interior_Icc]
      exact fun t ht => (hd t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro t ht
      rw [(hd t ht).deriv, sub_nonneg, div_le_iff₀ hgx, one_mul]
      exact hmono (mem_Ici.mpr ht.1.le) (mem_Ici.mpr hbx.le) ht.2.le
  have hbTx : T b ≤ T x := hT ⟨le_rfl, hbx.le⟩ ⟨hbx.le,le_rfl⟩ hbx.le
  have hcoeff : 0 ≤ (g b)⁻¹-(g x)⁻¹ :=
    sub_nonneg.mpr (inv_anti₀ hgb hbgx)
  have he (y : ℝ) : Z y / g b - Z y / g x =
      Z y * ((g b)⁻¹-(g x)⁻¹) := by simp only [div_eq_mul_inv, mul_sub]
  have hbT : T b = Z b * ((g b)⁻¹-(g x)⁻¹) := by simpa [T] using he b
  have hxT : 0 ≤ T x := by rw [hbT] at hbTx; exact (mul_nonneg hZb hcoeff).trans hbTx
  have hx' : ¬ x ≤ b := not_le.mpr hbx
  constructor
  · rw [if_neg hx', ← sub_nonneg]
    exact hxT
  · intro y hy
    rw [if_neg hx']
    by_cases hyb : y ≤ b
    · rw [if_pos hyb, he]
      exact (mul_le_mul_of_nonneg_right (hmonoZ hyb) hcoeff).trans (hbT ▸ hbTx)
    · rw [if_neg hyb]
      exact hT ⟨le_of_not_ge hyb,hy⟩ ⟨hbx.le,le_rfl⟩ hy

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : SpectrallyNegativeLevy P 𝓕) (p q : ℝ) (hq : 0 ≤ q) (W : ℝ → ℝ)
    (b : ℝ) (hb : 0 ≤ b) :
    let Z := parisianScale L p q W
    let g := parisianDeriv L p q W
    let f := barrierProfile L p q W b
    Continuous Z → Monotone Z → 0 ≤ Z b → 0 < g b →
    ConvexOn ℝ (Ici 0) g → (∀ t ≥ 0, g b ≤ g t) →
    (∀ t > 0, HasDerivAt Z (g t) t) →
    (∀ t > 0, L.GeneratorIntegrable Z t ∧ L.generator Z t - q*Z t = 0) →
    (∀ t > b, L.GeneratorIntegrable f t) →
    ∀ x > b, killedGenerator L p q f x ≤ 0 := by
  dsimp only
  intro hc hmonoZ hZb hgb hconv hmin hder hZd hfI x hx
  let Z := parisianScale L p q W
  let g := parisianDeriv L p q W
  let f := barrierProfile L p q W b
  let j : ℝ → ℝ := fun y => Z y/g x
  have hmono : MonotoneOn g (Ici b) := by
    intro u hu v hv huv
    have hu' := mem_Ici.mp hu
    have hv' := mem_Ici.mp hv
    rcases eq_or_lt_of_le hu' with heq | hbu
    · rw [← heq]
      exact hmin v (hb.trans hv')
    rcases eq_or_lt_of_le huv with rfl | huv
    · exact le_rfl
    exact hconv.le_right_of_left_le'' (mem_Ici.mpr hb) (mem_Ici.mpr (hb.trans hv'))
      hbu huv.le (hmin u (hb.trans hu'))
  have hx0 : 0 < x := hb.trans_lt hx
  have hgx : 0 < g x := hgb.trans_le (hmin x hx0.le)
  obtain ⟨hv, hj⟩ := tangentValues Z g b x hx hc hmonoZ hZb hgb hmono
    (fun t ht => hder t (hb.trans_lt ht.1))
  have hjd : deriv j x = 1 := by
    have h := (hder x hx0).div_const (g x)
    exact h.deriv.trans (div_self (ne_of_gt hgx))
  let a : ℝ → ℝ := fun y => y-b+Z b/g b
  have ha (t : ℝ) : HasDerivAt a 1 t :=
    ((hasDerivAt_id t).sub_const b).add_const (Z b/g b)
  have he (t : ℝ) (ht : b < t) : f =ᶠ[𝓝 t] a := by
    filter_upwards [Ioi_mem_nhds ht] with y hy
    exact if_neg (not_le.mpr hy)
  have hfd : deriv f x = 1 := ((ha x).congr_of_eventuallyEq (he x hx)).deriv
  have hfd₂ : iteratedDeriv 2 f x = 0 := by
    have hfe : deriv f =ᶠ[𝓝 x] fun _ => 1 := by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      exact ((ha y).congr_of_eventuallyEq (he y hy)).deriv
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one,
      hfe.deriv_eq, deriv_const]
  have hZd₂ : iteratedDeriv 2 Z x = deriv g x := by
    have he' : deriv Z =ᶠ[𝓝 x] g := by
      filter_upwards [Ioi_mem_nhds hx0] with y hy
      exact (hder y hy).deriv
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, he'.deriv_eq]
  have hgj : 0 ≤ deriv g x := by
    rw [← derivWithin_of_mem_nhds (Ici_mem_nhds hx)]
    exact hmono.derivWithin_nonneg
  have hcurv : L.σ^2/2 * iteratedDeriv 2 f x ≤ L.σ^2/2 * iteratedDeriv 2 j x := by
    rw [hfd₂, mul_zero, show iteratedDeriv 2 j x = iteratedDeriv 2 Z x / g x from
      iteratedDeriv_div_const Z (g x), hZd₂]
    exact mul_nonneg (div_nonneg (sq_nonneg _) (by norm_num)) (div_nonneg hgj hgx.le)
  have hjI : L.GeneratorIntegrable j x := by
    simpa only [j, div_eq_mul_inv, mul_comm] using
      levy_generatorIntegrable_const_mul L Z (g x)⁻¹ x (hZd x hx0).1
  have hjh : L.generator j x - q*j x = 0 := by
    have hjej : j = fun y => (g x)⁻¹ * Z y := by funext y; simp [j, div_eq_mul_inv, mul_comm]
    rw [hjej, levy_generator_const_mul]
    linear_combination ((g x)⁻¹) * (hZd x hx0).2
  rw [killedGenerator, if_neg hx0.ne', if_neg (not_lt.mpr hx0.le), add_zero, ← hjh]
  exact LoeffenRenaud2010.Bridges.barrier_tangent_generator_comparison L f j q x hq hv
    (hfd.trans hjd.symm) hcurv (fun y hy => hj (x+y) (by linarith)) (hfI x hx) hjI
