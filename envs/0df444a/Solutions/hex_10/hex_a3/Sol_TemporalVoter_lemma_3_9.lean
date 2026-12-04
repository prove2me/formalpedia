-- Prove2me | solution 1 for TemporalVoter.lemma_3_9
-- status  : ACCEPTED   (prove)
-- author  : @holgerdell
-- created : 2026-12-04T09:40:28.532789+00:00
-- url     : https://prove2.me/submissions/740e3f12-55c4-4e8b-a553-7e2bcc491090

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Probability.ConditionalProbability
import Mathlib.Probability.Martingale.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open MeasureTheory ProbabilityTheory

private theorem log_downward_bound (a : ℝ) (ha : 0 ≤ a) (ha1 : a < 1) :
    Real.log (1 - a) ≤ -a - a ^ 2 / 2 := by
  have hp : 0 < 1 - a := by linarith
  have h := Real.le_log_one_add_of_nonneg (div_nonneg ha hp.le)
  have he : 1 + a / (1 - a) = (1 - a)⁻¹ := by field_simp; ring
  have hratio : 2 * (a / (1 - a)) / (a / (1 - a) + 2) = 2 * a / (2 - a) := by
    have hden : 0 < 2 - a := by linarith
    field_simp
    ring
  rw [hratio, he, Real.log_inv] at h
  have hquad : a + a ^ 2 / 2 ≤ 2 * a / (2 - a) := by
    apply (le_div_iff₀ (by linarith : 0 < 2 - a)).2
    nlinarith [mul_nonneg ha (sq_nonneg a)]
  linarith

private theorem log_one_add_bound (u : ℝ) (hu : -1 < u) :
    Real.log (1 + u) ≤ u - (max (-u) 0) ^ 2 / 2 := by
  by_cases hn : u < 0
  · rw [max_eq_left (by linarith : 0 ≤ -u)]
    convert log_downward_bound (-u) (by linarith) (by linarith) using 1 <;> ring_nf
  · rw [max_eq_right (by linarith : -u ≤ 0)]
    linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + u by linarith)]

theorem solution {Ω : Type*} {m0 : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
    (ℱ : Filtration ℕ m0) (X : ℕ → Ω → ℝ) (hX : Supermartingale X ℱ P)
    (hX_nat : ∀ t ω, ∃ n : ℕ, X t ω = n) (t : ℕ) (E : Set Ω) (hE : MeasurableSet[ℱ t] E)
    (hE_pos : 0 < P E) (x : ℝ) (hx : ∀ ω ∈ E, X t ω = x) (ξ : ℝ) (hξ : 0 ≤ ξ)
    (hdev : ξ * x ≤ ∫ ω, |X (t + 1) ω - x| ∂P[|E]) :
    ∫ ω, (Real.log (1 + X (t + 1) ω) - Real.log (1 + X t ω)) ∂P[|E] ≤
      -(if 0 < x then ξ ^ 2 / 96 else 0) := by
  let ν := P[|E]
  have : IsProbabilityMeasure ν := cond_isProbabilityMeasure hE_pos.ne'
  let Y := X (t + 1)
  have hEn : E.Nonempty := Set.nonempty_iff_ne_empty.mpr fun h => by simp [h] at hE_pos
  obtain ⟨ω₀, hω₀⟩ := hEn
  obtain ⟨n, hn⟩ := hX_nat t ω₀
  have hxn : x = (n : ℝ) := (hx ω₀ hω₀).symm.trans hn
  have hx0 : 0 ≤ x := hxn ▸ Nat.cast_nonneg n
  have h1x : 0 < 1 + x := by positivity
  have hY0 (ω : Ω) : 0 ≤ Y ω := by
    obtain ⟨m, hm⟩ := hX_nat (t + 1) ω
    change 0 ≤ X (t + 1) ω
    rw [hm]
    positivity
  have hY : Integrable Y ν :=
    (hX.integrable (t + 1)).integrableOn.smul_measure (ENNReal.inv_ne_top.mpr hE_pos.ne')
  have hXe : X t =ᵐ[ν] fun _ => x :=
    (ae_cond_mem (ℱ.le t E hE)).mono hx
  have hmean : ∫ ω, Y ω ∂ν ≤ x := by
    calc
      (∫ ω, Y ω ∂ν) ≤ ∫ ω, X t ω ∂ν := by
        simp only [ν, ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul]
        exact mul_le_mul_of_nonneg_left (hX.setIntegral_le (Nat.le_succ t) hE) ENNReal.toReal_nonneg
      _ = x := by rw [integral_congr_ae hXe]; simp
  let u (ω : Ω) := (Y ω - x) / (1 + x)
  let z (ω : Ω) := max (-u ω) 0
  let a := ξ * x / (2 * (1 + x))
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hu : Integrable u ν := (hY.sub (integrable_const x)).div_const _
  have hz : Integrable z ν := hu.neg.sup (integrable_const 0)
  have huv : (∫ ω, u ω ∂ν) ≤ 0 := by
    simp only [u, integral_div, integral_sub hY (integrable_const x)]
    simp
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hmean) h1x.le
  have hdev' : ξ * x / (1 + x) ≤ ∫ ω, |u ω| ∂ν := by
    simp only [u, abs_div, abs_of_pos h1x, integral_div]
    exact div_le_div_of_nonneg_right hdev h1x.le
  have habs : (∫ ω, |u ω| ∂ν) = (∫ ω, u ω ∂ν) + 2 * ∫ ω, z ω ∂ν := by
    calc
      (∫ ω, |u ω| ∂ν) = ∫ ω, u ω + 2 * z ω ∂ν := by
        apply integral_congr_ae
        exact ae_of_all _ fun ω => by
          change |u ω| = u ω + 2 * z ω
          by_cases h : 0 ≤ u ω
          · simp [z, abs_of_nonneg h, max_eq_right (neg_nonpos.mpr h)]
          · have hn := le_of_lt (lt_of_not_ge h)
            simp [z, abs_of_nonpos hn, max_eq_left (neg_nonneg.mpr hn)]
            ring
      _ = _ := by rw [integral_add hu (hz.const_mul 2), integral_const_mul]
  have haz : a ≤ ∫ ω, z ω ∂ν := by
    have he : 2 * a = ξ * x / (1 + x) := by dsimp [a]; field_simp
    rw [← he, habs] at hdev'
    linarith
  have hlogY : Integrable (fun ω => Real.log (1 + Y ω)) ν := by
    have hy : Measurable Y := (hX.stronglyAdapted (t + 1)).measurable.mono (ℱ.le (t + 1)) le_rfl
    have hl : Measurable (fun ω => Real.log (1 + Y ω)) :=
      Real.measurable_log.comp (measurable_const.add hy)
    apply hY.mono' hl.aestronglyMeasurable
    exact ae_of_all _ fun ω => by
      rw [Real.norm_of_nonneg (Real.log_nonneg (by linarith [hY0 ω]))]
      linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + Y ω by linarith [hY0 ω])]
  have hlin : (∫ ω, (Real.log (1 + Y ω) - Real.log (1 + x)) ∂ν) ≤
      ∫ ω, u ω - a * z ω + a ^ 2 / 2 ∂ν := by
    refine integral_mono (hlogY.sub (integrable_const _))
      ((hu.sub (hz.const_mul a)).add (integrable_const _)) fun ω => ?_
    have h1y : 0 < 1 + Y ω := by linarith [hY0 ω]
    have he : 1 + u ω = (1 + Y ω) / (1 + x) := by dsimp [u]; field_simp; ring
    have hlog : Real.log (1 + Y ω) - Real.log (1 + x) = Real.log (1 + u ω) := by
      rw [he, Real.log_div h1y.ne' h1x.ne']
    have hut : -1 < u ω := by
      have : 0 < 1 + u ω := he.symm ▸ div_pos h1y h1x
      linarith
    have hb := log_one_add_bound (u ω) hut
    change Real.log (1 + u ω) ≤ u ω - z ω ^ 2 / 2 at hb
    rw [hlog]
    nlinarith [sq_nonneg (z ω - a)]
  have hprod : a * a ≤ a * (∫ ω, z ω ∂ν) := mul_le_mul_of_nonneg_left haz ha
  have hbound : (∫ ω, (Real.log (1 + Y ω) - Real.log (1 + x)) ∂ν) ≤ -(a ^ 2 / 2) := by
    rw [integral_add (f := fun ω => u ω - a * z ω) (g := fun _ => a ^ 2 / 2)
      (hu.sub (hz.const_mul a)) (integrable_const _),
      integral_sub (g := fun ω => a * z ω) hu (hz.const_mul a),
      integral_const_mul, integral_const] at hlin
    simp at hlin
    nlinarith
  change (∫ ω, (Real.log (1 + Y ω) - Real.log (1 + X t ω)) ∂ν) ≤ _
  rw [integral_congr_ae (hXe.mono fun ω h => by rw [h])]
  refine hbound.trans ?_
  by_cases hx_pos : 0 < x
  · rw [if_pos hx_pos]
    have hx1 : 1 ≤ x := by
      have hn_pos : 0 < (n : ℝ) := hxn ▸ hx_pos
      have hn1 : 1 ≤ n := Nat.succ_le_of_lt (by exact_mod_cast hn_pos)
      exact hxn.symm ▸ (by exact_mod_cast hn1 : (1 : ℝ) ≤ n)
    have hξa : ξ / 4 ≤ a := by
      dsimp [a]
      apply (le_div_iff₀ (by positivity : 0 < 2 * (1 + x))).2
      nlinarith [mul_nonneg hξ (sub_nonneg.mpr hx1)]
    have hmul := mul_le_mul hξa hξa (by positivity : 0 ≤ ξ / 4) ha
    nlinarith [sq_nonneg ξ]
  · rw [if_neg hx_pos]
    nlinarith [sq_nonneg a]
