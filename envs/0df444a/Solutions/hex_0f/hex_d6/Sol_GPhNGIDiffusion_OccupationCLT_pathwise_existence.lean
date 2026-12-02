-- Prove2me | solution 1 for GPhNGIDiffusion.OccupationCLT.pathwise_existence
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T14:40:04.15244+00:00
-- url     : https://prove2.me/submissions/03b6ff69-4405-49b5-99c3-17591ae5af22

import Mathlib
import Definitions.hex_de.hex_7b.Def_GPhNGIDiffusion_OccupationCLT_Diffusion


open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal

namespace GPhNGIDiffusion.OccupationCLT.MN

open GPhNGIDiffusion.OccupationCLT

variable {d : ℕ}

/-- Picard iterates for `u t = y + ∫₀ᵗ b(u s + F s) ds`. -/
noncomputable def pic (b : E d → E d) (F : ℝ → E d) (y : E d) : ℕ → ℝ → E d
  | 0 => fun _ => y
  | k + 1 => fun t => y + ∫ s in (0:ℝ)..t, b (pic b F y k s + F s)

lemma pic_cont (b : E d → E d) (hb : Continuous b) (F : ℝ → E d) (hF : Continuous F) (y : E d) :
    ∀ k, Continuous (pic b F y k) := by
  intro k
  induction k with
  | zero => exact continuous_const
  | succ k ih =>
    exact continuous_const.add (intervalIntegral.continuous_primitive
      (fun a c => (hb.comp (ih.add hF)).intervalIntegrable a c) 0)

lemma pic_diff (b : E d → E d) (L : ℝ) (hL : 0 ≤ L) (hbL : ∀ u v, ‖b u - b v‖ ≤ L * ‖u - v‖)
    (F : ℝ → E d) (hF : Continuous F) (y : E d) (n M₀ : ℝ)
    (hM : ∀ s ∈ Icc 0 n, ‖b (y + F s)‖ ≤ M₀) :
    ∀ k : ℕ, ∀ t ∈ Icc 0 n,
      ‖pic b F y (k + 1) t - pic b F y k t‖ ≤ M₀ * L ^ k * t ^ (k + 1) / (k + 1).factorial := by
  have hb : Continuous b := (LipschitzWith.of_dist_le_mul (K := L.toNNReal) fun u v => by
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hL]; exact hbL u v).continuous
  have hpc := pic_cont b hb F hF y
  intro k
  induction k with
  | zero =>
    intro t ht
    simp only [pic, add_sub_cancel_left, pow_zero, mul_one, zero_add, pow_one,
      Nat.factorial_one, Nat.cast_one, div_one]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t)
      (f := fun s => b (y + F s)) (C := M₀) (fun s hs => by
        rw [uIoc_of_le ht.1] at hs
        exact hM s ⟨hs.1.le, hs.2.trans ht.2⟩)
    rwa [sub_zero, abs_of_nonneg ht.1] at this
  | succ k ih =>
    intro t ht
    have e : pic b F y (k + 1 + 1) t - pic b F y (k + 1) t =
        ∫ s in (0:ℝ)..t, (b (pic b F y (k + 1) s + F s) - b (pic b F y k s + F s)) := by
      have i1 : IntervalIntegrable (fun s => b (pic b F y (k + 1) s + F s)) volume 0 t :=
        (hb.comp ((hpc (k + 1)).add hF)).intervalIntegrable _ _
      have i2 : IntervalIntegrable (fun s => b (pic b F y k s + F s)) volume 0 t :=
        (hb.comp ((hpc k).add hF)).intervalIntegrable _ _
      rw [intervalIntegral.integral_sub i1 i2]
      show (y + ∫ s in (0:ℝ)..t, b (pic b F y (k + 1) s + F s)) -
        (y + ∫ s in (0:ℝ)..t, b (pic b F y k s + F s)) = _
      abel
    rw [e]
    have hbound : ∀ s ∈ Ioc (0:ℝ) t,
        ‖b (pic b F y (k + 1) s + F s) - b (pic b F y k s + F s)‖ ≤
          L * (M₀ * L ^ k * s ^ (k + 1) / (k + 1).factorial) := by
      intro s hs
      refine (hbL _ _).trans ?_
      rw [add_sub_add_right_eq_sub]
      exact mul_le_mul_of_nonneg_left (ih s ⟨hs.1.le, hs.2.trans ht.2⟩) hL
    have hgi : IntervalIntegrable
        (fun s : ℝ => L * (M₀ * L ^ k * s ^ (k + 1) / (k + 1).factorial)) volume 0 t :=
      (continuous_const.mul ((continuous_const.mul (continuous_pow (k + 1))).div_const
        _)).intervalIntegrable 0 t
    have h1 := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) ht.1
      (Eventually.of_forall fun s hs => hbound s hs) hgi
    refine h1.trans (le_of_eq ?_)
    have e2 : ∫ s in (0:ℝ)..t, L * (M₀ * L ^ k * s ^ (k + 1) / (k + 1).factorial) =
        L * M₀ * L ^ k / (k + 1).factorial * ∫ s in (0:ℝ)..t, s ^ (k + 1) := by
      rw [← intervalIntegral.integral_const_mul]
      congr 1; funext s; ring
    rw [e2, integral_pow]
    have hf : ((k + 1 + 1).factorial : ℝ) = (k + 2) * (k + 1).factorial := by
      rw [Nat.factorial_succ]; push_cast; ring
    rw [hf]
    have : ((k + 1).factorial : ℝ) ≠ 0 := by positivity
    field_simp
    push_cast
    ring

/-- Existence of a global solution of `u t = y + ∫₀ᵗ b(u s + F s) ds` on `[0, ∞)`. -/
lemma exists_fixed (b : E d → E d) (L : ℝ) (hL : 0 ≤ L) (hbL : ∀ u v, ‖b u - b v‖ ≤ L * ‖u - v‖)
    (F : ℝ → E d) (hF : Continuous F) (y : E d) :
    ∃ u : ℝ → E d, (∀ n : ℝ, ContinuousOn u (Icc 0 n)) ∧
      ∀ t : ℝ, 0 ≤ t → u t = y + ∫ s in (0:ℝ)..t, b (u s + F s) := by
  have hb : Continuous b := (LipschitzWith.of_dist_le_mul (K := L.toNNReal) fun u v => by
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hL]; exact hbL u v).continuous
  have hpc := pic_cont b hb F hF y
  -- uniform bounds on `[0, n]`
  have key : ∀ n : ℝ, 0 ≤ n → ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧
      ∀ t ∈ Icc 0 n, ∃ v : E d, Tendsto (fun k => pic b F y k t) atTop (𝓝 v) ∧
        ∀ k, dist (pic b F y k t) v ≤ δ k := by
    intro n hn
    obtain ⟨M₁, hM₁⟩ := (isCompact_Icc (a := (0:ℝ)) (b := n)).exists_bound_of_continuousOn
      ((hb.comp (continuous_const.add hF)).continuousOn)
    set M₀ := max M₁ 0 with hM₀
    have hM : ∀ s ∈ Icc 0 n, ‖b (y + F s)‖ ≤ M₀ := fun s hs => (hM₁ s hs).trans (le_max_left _ _)
    have hM0 : 0 ≤ M₀ := le_max_right _ _
    set D : ℕ → ℝ := fun k => M₀ * n * ((L * n) ^ k / k.factorial) with hD
    have hDs : Summable D := (Real.summable_pow_div_factorial (L * n)).mul_left (M₀ * n)
    have hstep : ∀ t ∈ Icc 0 n, ∀ k, dist (pic b F y k t) (pic b F y (k + 1) t) ≤ D k := by
      intro t ht k
      rw [dist_comm, dist_eq_norm]
      refine (pic_diff b L hL hbL F hF y n M₀ hM k t ht).trans ?_
      simp only [hD]
      have h1 : t ^ (k + 1) ≤ n ^ (k + 1) := pow_le_pow_left₀ ht.1 ht.2 _
      have h2 : (k.factorial : ℝ) ≤ (k + 1).factorial := by exact_mod_cast Nat.factorial_le (by omega)
      have h3 : (0:ℝ) < k.factorial := by positivity
      rw [mul_pow, div_le_iff₀ (by positivity)]
      calc M₀ * L ^ k * t ^ (k + 1) ≤ M₀ * L ^ k * n ^ (k + 1) := by
            apply mul_le_mul_of_nonneg_left h1; positivity
        _ = M₀ * n * (L ^ k * n ^ k / k.factorial) * k.factorial := by
            field_simp; ring
        _ ≤ M₀ * n * (L ^ k * n ^ k / k.factorial) * (k + 1).factorial := by
            apply mul_le_mul_of_nonneg_left h2; positivity
    refine ⟨fun k => ∑' m, D (k + m), ?_, fun t ht => ?_⟩
    · have := tendsto_sum_nat_add D
      simpa only [add_comm] using this
    · have hc : CauchySeq (fun k => pic b F y k t) := cauchySeq_of_dist_le_of_summable D (hstep t ht) hDs
      obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete hc
      exact ⟨v, hv, fun k => dist_le_tsum_of_dist_le_of_tendsto D (hstep t ht) hDs hv k⟩
  -- the limit
  have hlim : ∀ t : ℝ, 0 ≤ t → Tendsto (fun k => pic b F y k t) atTop
      (𝓝 (limUnder atTop (fun k => pic b F y k t))) := by
    intro t ht
    obtain ⟨δ, -, hδ⟩ := key t ht
    obtain ⟨v, hv, -⟩ := hδ t ⟨ht, le_rfl⟩
    exact tendsto_nhds_limUnder ⟨v, hv⟩
  set u : ℝ → E d := fun t => limUnder atTop (fun k => pic b F y k t) with hu
  have hunif : ∀ n : ℝ, 0 ≤ n → ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧
      ∀ t ∈ Icc 0 n, ∀ k, dist (pic b F y k t) (u t) ≤ δ k := by
    intro n hn
    obtain ⟨δ, hδ0, hδ⟩ := key n hn
    refine ⟨δ, hδ0, fun t ht k => ?_⟩
    obtain ⟨v, hv, hvk⟩ := hδ t ht
    have : u t = v := tendsto_nhds_unique (hlim t ht.1) hv
    rw [this]; exact hvk k
  have hcont : ∀ n : ℝ, ContinuousOn u (Icc 0 n) := by
    intro n
    rcases lt_or_ge n 0 with hn | hn
    · rw [Icc_eq_empty (by linarith)]; exact continuousOn_empty _
    obtain ⟨δ, hδ0, hδ⟩ := hunif n hn
    have hU : TendstoUniformlyOn (fun k => pic b F y k) u atTop (Icc 0 n) := by
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      filter_upwards [(tendsto_order.1 hδ0).2 ε hε] with k hk t ht
      rw [dist_comm]; exact lt_of_le_of_lt (hδ t ht k) hk
    exact hU.continuousOn (Frequently.of_forall fun k => (hpc k).continuousOn)
  refine ⟨u, hcont, fun t ht => ?_⟩
  obtain ⟨δ, hδ0, hδ⟩ := hunif t ht
  have hA : Tendsto (fun k => pic b F y (k + 1) t) atTop (𝓝 (u t)) :=
    (hlim t ht).comp (tendsto_add_atTop_nat 1)
  have hint_u : IntervalIntegrable (fun s => b (u s + F s)) volume 0 t := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le ht]
    exact hb.comp_continuousOn ((hcont t).add hF.continuousOn)
  have hB : Tendsto (fun k => pic b F y (k + 1) t) atTop
      (𝓝 (y + ∫ s in (0:ℝ)..t, b (u s + F s))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hle : ∀ k, ‖pic b F y (k + 1) t - (y + ∫ s in (0:ℝ)..t, b (u s + F s))‖ ≤
        L * δ k * t := by
      intro k
      have e : pic b F y (k + 1) t - (y + ∫ s in (0:ℝ)..t, b (u s + F s)) =
          ∫ s in (0:ℝ)..t, (b (pic b F y k s + F s) - b (u s + F s)) := by
        have i1 : IntervalIntegrable (fun s => b (pic b F y k s + F s)) volume 0 t :=
          (hb.comp ((hpc k).add hF)).intervalIntegrable _ _
        rw [intervalIntegral.integral_sub i1 hint_u]
        show (y + ∫ s in (0:ℝ)..t, b (pic b F y k s + F s)) - _ = _
        abel
      rw [e]
      have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t)
        (f := fun s => b (pic b F y k s + F s) - b (u s + F s)) (C := L * δ k) (fun s hs => by
          rw [uIoc_of_le ht] at hs
          refine (hbL _ _).trans ?_
          rw [add_sub_add_right_eq_sub, ← dist_eq_norm]
          exact mul_le_mul_of_nonneg_left (hδ s ⟨hs.1.le, hs.2⟩ k) hL)
      rwa [sub_zero, abs_of_nonneg ht] at this
    refine squeeze_zero (fun k => norm_nonneg _) hle ?_
    have := (hδ0.const_mul L).mul_const t
    simpa using this
  exact tendsto_nhds_unique hA hB

/-- Global existence of a continuous solution of `z t = y + ∫₀ᵗ b(z s) ds + σ w t` for every
continuous driving path `w`. -/
theorem exists_sol (b : E d → E d) (L : ℝ) (hL : 0 ≤ L) (hbL : ∀ u v, ‖b u - b v‖ ≤ L * ‖u - v‖)
    (σ : Matrix (Fin d) (Fin d) ℝ) (w : ℝ≥0 → E d) (hw : Continuous w) (y : E d) :
    ∃ z : ℝ≥0 → E d, Continuous z ∧
      ∀ t : ℝ≥0, z t = y + (∫ s in (0 : ℝ)..(t : ℝ), b (z s.toNNReal)) + mat σ (w t) := by
  set F : ℝ → E d := fun s => mat σ (w s.toNNReal) with hF
  have hFc : Continuous F := (mat σ).continuous.comp (hw.comp continuous_real_toNNReal)
  obtain ⟨u, hu, hue⟩ := exists_fixed b L hL hbL F hFc y
  refine ⟨fun t => u t + mat σ (w t), ?_, fun t => ?_⟩
  · refine Continuous.add ?_ ((mat σ).continuous.comp hw)
    rw [continuous_iff_continuousAt]
    intro t₀
    have h1 : ContinuousOn (fun t : ℝ≥0 => u t) (Iic (t₀ + 1)) := by
      refine (hu ((t₀ : ℝ) + 1)).comp NNReal.continuous_coe.continuousOn ?_
      intro t ht
      exact ⟨t.2, by have : t ≤ t₀ + 1 := ht; exact_mod_cast this⟩
    exact h1.continuousAt (Iic_mem_nhds (lt_add_one t₀))
  · simp only
    rw [hue t t.2]
    congr 2
    refine intervalIntegral.integral_congr (fun s hs => ?_)
    have hs0 : 0 ≤ s := by rw [uIcc_of_le (NNReal.coe_nonneg t)] at hs; exact hs.1
    simp only [hF, Real.coe_toNNReal _ hs0]

end GPhNGIDiffusion.OccupationCLT.MN

open MeasureTheory
open scoped NNReal

theorem solution {d : ℕ} (b : GPhNGIDiffusion.OccupationCLT.E d → GPhNGIDiffusion.OccupationCLT.E d)
    (L : ℝ) (hL : 0 ≤ L)
    (hbL : ∀ u v, ‖b u - b v‖ ≤ L * ‖u - v‖) (σ : Matrix (Fin d) (Fin d) ℝ)
    (w : ℝ≥0 → GPhNGIDiffusion.OccupationCLT.E d) (hw : Continuous w)
    (y : GPhNGIDiffusion.OccupationCLT.E d) :
    ∃ z : ℝ≥0 → GPhNGIDiffusion.OccupationCLT.E d, Continuous z ∧
      ∀ t : ℝ≥0, z t = y + (∫ s in (0 : ℝ)..(t : ℝ), b (z s.toNNReal)) +
        GPhNGIDiffusion.OccupationCLT.mat σ (w t) :=
  GPhNGIDiffusion.OccupationCLT.MN.exists_sol b L hL hbL σ w hw y
