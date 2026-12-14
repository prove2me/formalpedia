-- Prove2me | solution 1 for SimpleOmega94.lambda_dim_growth
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-14T09:36:25.10583+00:00
-- url     : https://prove2.me/submissions/3244e12e-5a3c-40bf-9204-536405457863

import Definitions.hex_0c.hex_9c.Def_SimpleOmega94_CauchyPairing
import Mathlib.NumberTheory.ZetaValues
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds

set_option autoImplicit false

open BigOperators Filter Topology
open scoped Classical

namespace SimpleOmega94.LambdaDim

/-! ## Step 1: Alternating Basel series `∑_{k ≥ 1} (-1)^{k-1}/k^2 = π^2 / 12` -/

private lemma alternating_basel_tendsto :
    Tendsto (fun K : ℕ => ∑ k ∈ Finset.range K, ((-1 : ℝ) ^ k) / ((k + 1 : ℕ) : ℝ) ^ 2)
      atTop (𝓝 (Real.pi ^ 2 / 12)) := by
  -- Partial sum up to `2*n` equals `∑_{j=1}^{2n} 1/j^2 - 2 * ∑_{j=1}^{n} 1/(2j)^2`
  have hzeta : Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N, (1 : ℝ) / (k : ℝ) ^ 2)
      atTop (𝓝 (Real.pi ^ 2 / 6)) := by
    have h := hasSum_zeta_two
    exact h.tendsto_sum_nat
  have hzeta1 : Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N, (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2)
      atTop (𝓝 (Real.pi ^ 2 / 6)) := by
    have hshift : (fun N : ℕ => ∑ k ∈ Finset.range N, (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2) =
        (fun N : ℕ => ∑ k ∈ Finset.range (N + 1), (1 : ℝ) / (k : ℝ) ^ 2) := by
      ext N
      rw [Finset.sum_range_succ']
      simp
    rw [hshift]
    exact hzeta.comp (tendsto_add_atTop_nat 1)
  have heven : ∀ n : ℕ,
      (∑ k ∈ Finset.range (2 * n), ((-1 : ℝ) ^ k) / ((k + 1 : ℕ) : ℝ) ^ 2) =
      (∑ k ∈ Finset.range (2 * n), (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2) -
        (1 / 2 : ℝ) * (∑ j ∈ Finset.range n, (1 : ℝ) / ((j + 1 : ℕ) : ℝ) ^ 2) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have h2 : 2 * (n + 1) = 2 * n + 1 + 1 := by omega
      rw [h2, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih]
      have hpow1 : (-1 : ℝ) ^ (2 * n) = 1 := by simp [pow_mul]
      have hpow2 : (-1 : ℝ) ^ (2 * n + 1) = -1 := by simp [pow_succ, pow_mul]
      rw [hpow1, hpow2]
      push_cast
      field_simp
      ring
  have heven_lim : Tendsto (fun n : ℕ =>
      ∑ k ∈ Finset.range (2 * n), ((-1 : ℝ) ^ k) / ((k + 1 : ℕ) : ℝ) ^ 2)
      atTop (𝓝 (Real.pi ^ 2 / 12)) := by
    simp_rw [heven]
    have hsub2 : Tendsto (fun n : ℕ => 2 * n) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b => ⟨b, fun a ha => by omega⟩
    have h1 := hzeta1.comp hsub2
    have h2 := hzeta1.const_mul (1 / 2 : ℝ)
    have hval : Real.pi ^ 2 / 6 - (1 / 2 : ℝ) * (Real.pi ^ 2 / 6) = Real.pi ^ 2 / 12 := by ring
    rw [← hval]
    exact h1.sub h2
  rw [Metric.tendsto_atTop] at heven_lim ⊢
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := heven_lim (ε / 2) (by linarith)
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (2 / ε)
  refine ⟨max (2 * N₁) (2 * N₂ + 2), fun K hK => ?_⟩
  have hhalf : N₁ ≤ K / 2 := by
    have : 2 * N₁ ≤ K := le_trans (le_max_left _ _) hK
    omega
  have h1 := hN₁ (K / 2) hhalf
  rcases Nat.even_or_odd K with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hm : (m + m) / 2 = m := by omega
    have h2m : 2 * m = m + m := by omega
    rw [hm, h2m] at h1
    exact lt_trans h1 (by linarith)
  · have hm : (2 * m + 1) / 2 = m := by omega
    rw [hm] at h1
    rw [Finset.sum_range_succ]
    have hpow : (-1 : ℝ) ^ (2 * m) = 1 := by simp [pow_mul]
    rw [hpow]
    have hbig : 2 * N₂ + 2 ≤ 2 * m + 1 := le_trans (le_max_right _ _) hK
    have hm_gt : (2 / ε : ℝ) < (2 * m + 1 : ℝ) := by
      have : N₂ < 2 * m + 1 := by omega
      exact lt_trans hN₂ (by exact_mod_cast this)
    have hpos : (0 : ℝ) < (2 * m + 1 : ℝ) := by positivity
    have hsmall : (1 : ℝ) / ((2 * m + 1 : ℕ) : ℝ) ^ 2 < ε / 2 := by
      have hle : (2 * m + 1 : ℝ) ≤ (2 * m + 1 : ℝ) ^ 2 := by
        nlinarith [show (1 : ℝ) ≤ (2 * m + 1 : ℝ) by linarith]
      have hinv : (1 : ℝ) / (2 * m + 1 : ℝ) < ε / 2 := by
        rw [div_lt_iff₀ hpos]
        have := (div_lt_iff₀ hε).mp hm_gt
        linarith
      have hdiv : (1 : ℝ) / ((2 * m + 1 : ℕ) : ℝ) ^ 2 ≤ (1 : ℝ) / (2 * m + 1 : ℝ) := by
        push_cast
        exact div_le_div_of_nonneg_left zero_le_one hpos hle
      linarith
    rw [Real.dist_eq] at h1 ⊢
    have htri := abs_add_le
      ((∑ k ∈ Finset.range (2 * m), (-1 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ) ^ 2) - Real.pi ^ 2 / 12)
      ((1 : ℝ) / ((2 * m + 1 : ℕ) : ℝ) ^ 2)
    have hnonneg : 0 ≤ (1 : ℝ) / ((2 * m + 1 : ℕ) : ℝ) ^ 2 := by positivity
    rw [abs_of_nonneg hnonneg] at htri
    have hrearr : (∑ k ∈ Finset.range (2 * m), (-1 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ) ^ 2) +
        1 / ((2 * m + 1 : ℕ) : ℝ) ^ 2 - Real.pi ^ 2 / 12 =
        ((∑ k ∈ Finset.range (2 * m), (-1 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ) ^ 2) - Real.pi ^ 2 / 12) +
        1 / ((2 * m + 1 : ℕ) : ℝ) ^ 2 := by ring
    rw [hrearr]
    linarith

/-! ## Step 2: Elementary alternating bounds for `log(1 + u)` on `[0, 1]` -/

private lemma log_one_add_le_odd_partial (K : ℕ) {u : ℝ} (hu0 : 0 ≤ u) :
    Real.log (1 + u) ≤ ∑ k ∈ Finset.range (2 * K + 1), ((-1 : ℝ) ^ k / (k + 1 : ℝ)) * u ^ (k + 1) := by
  let f : ℝ → ℝ := fun t =>
    (∑ k ∈ Finset.range (2 * K + 1), ((-1 : ℝ) ^ k / (k + 1 : ℝ)) * t ^ (k + 1)) - Real.log (1 + t)
  have hf0 : f 0 = 0 := by simp [f]
  have hderiv : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivAt f (t ^ (2 * K + 1) / (1 + t)) t := by
    intro t ht
    have ht1 : (1 + t : ℝ) ≠ 0 := by linarith [Set.mem_Ici.mp ht]
    have hsum : HasDerivAt
        (fun x => ∑ k ∈ Finset.range (2 * K + 1), ((-1 : ℝ) ^ k / (k + 1 : ℝ)) * x ^ (k + 1))
        (∑ k ∈ Finset.range (2 * K + 1), (-1 : ℝ) ^ k * t ^ k) t := by
      have hterm : ∀ k ∈ Finset.range (2 * K + 1),
          HasDerivAt (fun x => ((-1 : ℝ) ^ k / (k + 1 : ℝ)) * x ^ (k + 1))
            ((-1 : ℝ) ^ k * t ^ k) t := by
        intro k _
        have hd := (hasDerivAt_pow (k + 1) t).const_mul ((-1 : ℝ) ^ k / (k + 1 : ℝ))
        refine hd.congr_deriv ?_
        have hk : (k + 1 : ℝ) ≠ 0 := by positivity
        push_cast; field_simp [hk]
      exact HasDerivAt.fun_sum hterm
    have hlog : HasDerivAt (fun x => Real.log (1 + x)) (1 / (1 + t)) t := by
      have h1 := ((hasDerivAt_id t).const_add (1 : ℝ)).log ht1
      simpa using h1
    refine (hsum.sub hlog).congr_deriv ?_
    -- Geometric sum `∑_{k < 2K+1} (-t)^k = (1 + t^(2K+1)) / (1 + t)`!
    have hgeom : (∑ k ∈ Finset.range (2 * K + 1), (-t) ^ k) * (1 + t) = 1 + t ^ (2 * K + 1) := by
      have hg := geom_sum_mul (-t) (2 * K + 1)
      have hpow : (-t) ^ (2 * K + 1) = -(t ^ (2 * K + 1)) := by
        rw [neg_pow, show (-1 : ℝ) ^ (2 * K + 1) = -1 by simp [pow_succ, pow_mul]]; ring
      rw [hpow] at hg
      linarith
    have hrew : (∑ k ∈ Finset.range (2 * K + 1), (-1 : ℝ) ^ k * t ^ k) =
        ∑ k ∈ Finset.range (2 * K + 1), (-t) ^ k := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← mul_pow, neg_one_mul]
    rw [hrew]
    field_simp [ht1]
    linarith
  have hmono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t ht => (hderiv t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [(hderiv t (interior_subset ht)).deriv]
        have ht0 : 0 ≤ t := Set.mem_Ici.mp (interior_subset ht)
        positivity)
  have hle : f 0 ≤ f u := hmono (Set.mem_Ici.mpr le_rfl) hu0 hu0
  rw [hf0] at hle
  simp only [f] at hle
  linarith

private lemma even_partial_le_log_one_add (K : ℕ) {u : ℝ} (hu0 : 0 ≤ u) :
    (∑ k ∈ Finset.range (2 * K), ((-1 : ℝ) ^ k / (k + 1 : ℝ)) * u ^ (k + 1)) ≤ Real.log (1 + u) := by
  let f : ℝ → ℝ := fun t =>
    Real.log (1 + t) - (∑ k ∈ Finset.range (2 * K), ((-1 : ℝ) ^ k / (k + 1 : ℝ)) * t ^ (k + 1))
  have hf0 : f 0 = 0 := by simp [f]
  have hderiv : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivAt f (t ^ (2 * K) / (1 + t)) t := by
    intro t ht
    have ht1 : (1 + t : ℝ) ≠ 0 := by linarith [Set.mem_Ici.mp ht]
    have hsum : HasDerivAt
        (fun x => ∑ k ∈ Finset.range (2 * K), ((-1 : ℝ) ^ k / (k + 1 : ℝ)) * x ^ (k + 1))
        (∑ k ∈ Finset.range (2 * K), (-1 : ℝ) ^ k * t ^ k) t := by
      have hterm : ∀ k ∈ Finset.range (2 * K),
          HasDerivAt (fun x => ((-1 : ℝ) ^ k / (k + 1 : ℝ)) * x ^ (k + 1))
            ((-1 : ℝ) ^ k * t ^ k) t := by
        intro k _
        have hd := (hasDerivAt_pow (k + 1) t).const_mul ((-1 : ℝ) ^ k / (k + 1 : ℝ))
        refine hd.congr_deriv ?_
        have hk : (k + 1 : ℝ) ≠ 0 := by positivity
        push_cast; field_simp [hk]
      exact HasDerivAt.fun_sum hterm
    have hlog : HasDerivAt (fun x => Real.log (1 + x)) (1 / (1 + t)) t := by
      have h1 := ((hasDerivAt_id t).const_add (1 : ℝ)).log ht1
      simpa using h1
    refine (hlog.sub hsum).congr_deriv ?_
    have hgeom : (∑ k ∈ Finset.range (2 * K), (-t) ^ k) * (1 + t) = 1 - t ^ (2 * K) := by
      have hg := geom_sum_mul (-t) (2 * K)
      have hpow : (-t) ^ (2 * K) = t ^ (2 * K) := by
        rw [neg_pow, show (-1 : ℝ) ^ (2 * K) = 1 by simp [pow_mul], one_mul]
      rw [hpow] at hg
      linarith
    have hrew : (∑ k ∈ Finset.range (2 * K), (-1 : ℝ) ^ k * t ^ k) =
        ∑ k ∈ Finset.range (2 * K), (-t) ^ k := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← mul_pow, neg_one_mul]
    rw [hrew]
    field_simp [ht1]
    linarith
  have hmono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t ht => (hderiv t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [(hderiv t (interior_subset ht)).deriv]
        have ht0 : 0 ≤ t := Set.mem_Ici.mp (interior_subset ht)
        positivity)
  have hle : f 0 ≤ f u := hmono (Set.mem_Ici.mpr le_rfl) hu0 hu0
  rw [hf0] at hle
  simp only [f] at hle
  linarith

/-! ## Step 3: Exact integral & midpoint sum bounds for `log(1 + exp(-λ x))` -/

private lemma integral_exp_neg_mul {a : ℝ} (ha : 0 < a) (N : ℝ) :
    ∫ x in (0 : ℝ)..N, Real.exp (-(a * x)) = (1 - Real.exp (-(a * N))) / a := by
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) N,
      HasDerivAt (fun t => -Real.exp (-(a * t)) / a) (Real.exp (-(a * x))) x := by
    intro x _
    have h1 : HasDerivAt (fun t => -(a * t)) (-a) x :=
      (((hasDerivAt_id x).const_mul a).neg).congr_deriv (by ring)
    have h2 := (h1.exp.neg).div_const a
    refine h2.congr_deriv ?_
    field_simp [ne_of_gt ha]
  have hint : IntervalIntegrable (fun x => Real.exp (-(a * x))) MeasureTheory.volume 0 N :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [mul_zero, neg_zero, Real.exp_zero]
  ring

private lemma integral_log_one_add_exp_le {lam : ℝ} (hlam : 0 < lam) {M : ℝ} (hM : 0 ≤ M) :
    ∫ x in (0 : ℝ)..M, Real.log (1 + Real.exp (-(lam * x))) ≤ Real.pi ^ 2 / (12 * lam) := by
  -- For any `K : ℕ` and `N ≥ M`, bound by the odd partial sum on `[0, N]`, then send `N → ∞`, `K → ∞`!
  have hbound_K : ∀ K : ℕ,
      ∫ x in (0 : ℝ)..M, Real.log (1 + Real.exp (-(lam * x))) ≤
        (1 / lam) * ∑ k ∈ Finset.range (2 * K + 1), ((-1 : ℝ) ^ k) / ((k + 1 : ℕ) : ℝ) ^ 2 := by
    intro K
    have hbound_N : ∀ N : ℝ, M ≤ N →
        ∫ x in (0 : ℝ)..M, Real.log (1 + Real.exp (-(lam * x))) ≤
          (1 / lam) * ∑ k ∈ Finset.range (2 * K + 1),
            ((-1 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ) ^ 2) * (1 - Real.exp (-((k + 1 : ℝ) * lam * N))) := by
      intro N hMN
      have hN0 : 0 ≤ N := le_trans hM hMN
      have hcont : Continuous (fun x => Real.log (1 + Real.exp (-(lam * x)))) :=
        Continuous.log (continuous_const.add (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg))
          (fun x => by positivity)
      have hle_MN : ∫ x in (0 : ℝ)..M, Real.log (1 + Real.exp (-(lam * x))) ≤
          ∫ x in (0 : ℝ)..N, Real.log (1 + Real.exp (-(lam * x))) := by
        rw [← intervalIntegral.integral_add_adjacent_intervals
          (hcont.intervalIntegrable 0 M) (hcont.intervalIntegrable M N)]
        have hnonneg : 0 ≤ ∫ x in M..N, Real.log (1 + Real.exp (-(lam * x))) :=
          intervalIntegral.integral_nonneg hMN fun x _ =>
            Real.log_nonneg (by linarith [Real.exp_pos (-(lam * x))])
        linarith
      have hle_sum : ∫ x in (0 : ℝ)..N, Real.log (1 + Real.exp (-(lam * x))) ≤
          ∫ x in (0 : ℝ)..N, ∑ k ∈ Finset.range (2 * K + 1),
            ((-1 : ℝ) ^ k / (k + 1 : ℝ)) * Real.exp (-((k + 1 : ℝ) * lam * x)) := by
        refine intervalIntegral.integral_mono_on hN0 (hcont.intervalIntegrable 0 N) ?_ ?_
        · exact (continuous_finsetSum _ fun k _ => continuous_const.mul
            (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg)).intervalIntegrable 0 N
        · intro x _
          have h1 := log_one_add_le_odd_partial K (le_of_lt (Real.exp_pos (-(lam * x))))
          refine h1.trans_eq (Finset.sum_congr rfl fun k _ => ?_)
          congr 1
          rw [← Real.exp_nat_mul]
          congr 1; push_cast; ring
      have hint_sum : (∫ x in (0 : ℝ)..N, ∑ k ∈ Finset.range (2 * K + 1),
            ((-1 : ℝ) ^ k / (k + 1 : ℝ)) * Real.exp (-((k + 1 : ℝ) * lam * x))) =
          (1 / lam) * ∑ k ∈ Finset.range (2 * K + 1),
            ((-1 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ) ^ 2) * (1 - Real.exp (-((k + 1 : ℝ) * lam * N))) := by
        rw [intervalIntegral.integral_finsetSum]
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [intervalIntegral.integral_const_mul,
            integral_exp_neg_mul (by positivity : 0 < (k + 1 : ℝ) * lam) N]
          have hk : (k : ℝ) + 1 ≠ 0 := by positivity
          push_cast; field_simp [ne_of_gt hlam, hk]
        · intro k _
          exact (continuous_const.mul
            (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg)).intervalIntegrable 0 N
      linarith
    have hlim : Tendsto (fun N : ℝ =>
        (1 / lam) * ∑ k ∈ Finset.range (2 * K + 1),
          ((-1 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ) ^ 2) * (1 - Real.exp (-((k + 1 : ℝ) * lam * N))))
        atTop (𝓝 ((1 / lam) * ∑ k ∈ Finset.range (2 * K + 1),
          ((-1 : ℝ) ^ k) / ((k + 1 : ℕ) : ℝ) ^ 2)) := by
      refine Tendsto.const_mul (1 / lam) ?_
      have hterm : ∀ k ∈ Finset.range (2 * K + 1),
          Tendsto (fun N : ℝ => ((-1 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ) ^ 2) *
            (1 - Real.exp (-((k + 1 : ℝ) * lam * N))))
            atTop (𝓝 (((-1 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ) ^ 2) * (1 - 0))) := by
        intro k _
        refine Tendsto.const_mul _ (tendsto_const_nhds.sub ?_)
        exact Real.tendsto_exp_atBot.comp
          (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop (by positivity : 0 < (k + 1 : ℝ) * lam)))
      simpa using tendsto_finsetSum _ hterm
    refine ge_of_tendsto hlim ?_
    filter_upwards [Filter.eventually_ge_atTop M] with N hMN
    exact hbound_N N hMN
  have hlimK : Tendsto (fun K : ℕ =>
      (1 / lam) * ∑ k ∈ Finset.range (2 * K + 1), ((-1 : ℝ) ^ k) / ((k + 1 : ℕ) : ℝ) ^ 2)
      atTop (𝓝 ((1 / lam) * (Real.pi ^ 2 / 12))) := by
    have hsub : Tendsto (fun K : ℕ => 2 * K + 1) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b => ⟨b, fun a ha => by omega⟩
    exact (alternating_basel_tendsto.comp hsub).const_mul (1 / lam)
  have hres : ∫ x in (0 : ℝ)..M, Real.log (1 + Real.exp (-(lam * x))) ≤ (1 / lam) * (Real.pi ^ 2 / 12) :=
    ge_of_tendsto hlimK (Eventually.of_forall hbound_K)
  linarith [show (1 / lam) * (Real.pi ^ 2 / 12) = Real.pi ^ 2 / (12 * lam) by ring]

/-- Midpoint convexity inequality: `ln(1 + exp(-λ(i + 1/2))) ≤ ∫_i^{i+1} ln(1 + exp(-λx)) dx`. -/
private lemma log_one_add_exp_midpoint_le {lam : ℝ} (hlam : 0 < lam) (a : ℝ) :
    Real.log (1 + Real.exp (-(lam * (a + 1 / 2)))) ≤
      ∫ x in a..(a + 1), Real.log (1 + Real.exp (-(lam * x))) := by
  let g : ℝ → ℝ := fun x => Real.log (1 + Real.exp (-(lam * x)))
  let g' : ℝ → ℝ := fun x => -lam * Real.exp (-(lam * x)) / (1 + Real.exp (-(lam * x)))
  have hg_deriv : ∀ x : ℝ, HasDerivAt g (g' x) x := by
    intro x
    have h1 : HasDerivAt (fun t => -(lam * t)) (-lam) x :=
      (((hasDerivAt_id x).const_mul lam).neg).congr_deriv (by ring)
    have h2 := (h1.exp.const_add (1 : ℝ)).log (by positivity)
    exact h2.congr_deriv (by simp only [g']; ring)
  have hg'_mono : Monotone g' := by
    intro x y hxy
    simp only [g']
    have hx : 0 < Real.exp (-(lam * x)) := Real.exp_pos _
    have hy : 0 < Real.exp (-(lam * y)) := Real.exp_pos _
    have hexp : Real.exp (-(lam * y)) ≤ Real.exp (-(lam * x)) :=
      Real.exp_le_exp.mpr (by nlinarith)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  -- Tangent line at `c = a + 1/2` lies below `g` everywhere!
  let c : ℝ := a + 1 / 2
  have htangent : ∀ x : ℝ, g c + g' c * (x - c) ≤ g x := by
    intro x
    rcases le_total c x with hcx | hxc
    · rcases eq_or_lt_of_le hcx with rfl | hlt
      · simp
      · obtain ⟨ξ, hξ, hmvt⟩ := exists_hasDerivAt_eq_slope g g' hlt
          (fun t _ => (hg_deriv t).continuousAt.continuousWithinAt)
          (fun t _ => hg_deriv t)
        have hslope : g' c ≤ g' ξ := hg'_mono (le_of_lt hξ.1)
        have hdiff : g x - g c = g' ξ * (x - c) := by
          have hne : x - c ≠ 0 := by linarith
          have := congrArg (· * (x - c)) hmvt
          field_simp [hne] at this
          linarith
        nlinarith
    · rcases eq_or_lt_of_le hxc with rfl | hlt
      · simp
      · obtain ⟨ξ, hξ, hmvt⟩ := exists_hasDerivAt_eq_slope g g' hlt
          (fun t _ => (hg_deriv t).continuousAt.continuousWithinAt)
          (fun t _ => hg_deriv t)
        have hslope : g' ξ ≤ g' c := hg'_mono (le_of_lt hξ.2)
        have hdiff : g c - g x = g' ξ * (c - x) := by
          have hne : c - x ≠ 0 := by linarith
          have := congrArg (· * (c - x)) hmvt
          field_simp [hne] at this
          linarith
        nlinarith
  have hlin_int : ∫ x in a..(a + 1), (g c + g' c * (x - c)) = g c := by
    have hderiv : ∀ x ∈ Set.uIcc a (a + 1),
        HasDerivAt (fun t => g c * t + g' c * ((t - c) ^ 2 / 2)) (g c + g' c * (x - c)) x := by
      intro x _
      have h1 : HasDerivAt (fun t => g c * t) (g c) x := by simpa using (hasDerivAt_id x).const_mul (g c)
      have h2 : HasDerivAt (fun t => (t - c) ^ 2 / 2) (x - c) x :=
        ((((hasDerivAt_id x).sub_const c).pow 2).div_const 2).congr_deriv (by dsimp; ring)
      exact h1.add (h2.const_mul (g' c))
    have hint : IntervalIntegrable (fun x => g c + g' c * (x - c)) MeasureTheory.volume a (a + 1) :=
      (continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const))).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    simp only [c]; ring
  have hg_cont : Continuous g :=
    Continuous.log
      (continuous_const.add (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg))
      (fun x => by positivity)
  change g c ≤ ∫ x in a..(a + 1), g x
  rw [← hlin_int]
  refine intervalIntegral.integral_mono_on (by linarith) ?_ (hg_cont.intervalIntegrable _ _) (fun x _ => htangent x)
  exact (continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const))).intervalIntegrable _ _

private lemma sum_log_one_add_exp_le {lam : ℝ} (hlam : 0 < lam) (M : ℕ) :
    (∑ i ∈ Finset.range M, Real.log (1 + Real.exp (-(lam * ((i : ℝ) + 1 / 2))))) ≤
      Real.pi ^ 2 / (12 * lam) := by
  have hsum_int : (∑ i ∈ Finset.range M, Real.log (1 + Real.exp (-(lam * ((i : ℝ) + 1 / 2))))) ≤
      ∫ x in (0 : ℝ)..(M : ℝ), Real.log (1 + Real.exp (-(lam * x))) := by
    have hcont : Continuous (fun x => Real.log (1 + Real.exp (-(lam * x)))) :=
      Continuous.log
        (continuous_const.add (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg))
        (fun x => by positivity)
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.sum_range_succ, Nat.cast_succ]
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable 0 (M : ℝ)) (hcont.intervalIntegrable (M : ℝ) ((M : ℝ) + 1))]
      exact add_le_add ih (log_one_add_exp_midpoint_le hlam (M : ℝ))
  exact hsum_int.trans (integral_log_one_add_exp_le hlam (Nat.cast_nonneg M))

/-! ## Step 4: Upper bounds for `strictPartPowDim r m` and `strictPartDim m` -/

/-- Generating-function bound: `e^{-λ m / 2} · dim V_{m/2}^{(r)} ≤ ∏_{i < m} (1 + e^{-λ(i + 1/2)})^r`. -/
private lemma strictPartPowDim_genfun {lam : ℝ} (_hlam : 0 < lam) (r m : ℕ) :
    (strictPartPowDim r m : ℝ) * Real.exp (-(lam * ((m : ℝ) / 2))) ≤
      (∏ i ∈ Finset.range m, (1 + Real.exp (-(lam * ((i : ℝ) + 1 / 2))))) ^ r := by
  let w (i : ℕ) : ℝ := Real.exp (-(lam * ((i : ℝ) + 1 / 2)))
  have hw_nonneg : ∀ i, 0 ≤ w i := fun i => le_of_lt (Real.exp_pos _)
  -- Expand `∏_{i < m} (1 + w i) = ∑_{S ⊆ range m} ∏_{i ∈ S} w i`!
  have hprod_one : (∏ i ∈ Finset.range m, (1 + w i)) =
      ∑ S ∈ (Finset.range m).powerset, ∏ i ∈ S, w i := by
    simp_rw [add_comm (1 : ℝ) (w _)]
    rw [Finset.prod_add]
    refine Finset.sum_congr rfl fun S _ => ?_
    simp [Finset.prod_const_one]
  -- Raise to `r`-th power = `∑_{I : Fin r → powerset (range m)} ∏_{s : Fin r} ∏_{i ∈ I s} w i`!
  have hprod_r : (∏ i ∈ Finset.range m, (1 + w i)) ^ r =
      ∑ I : Fin r → { S : Finset ℕ // S ∈ (Finset.range m).powerset },
        ∏ s : Fin r, ∏ i ∈ (I s).1, w i := by
    rw [hprod_one]
    have hpow : (∑ S ∈ (Finset.range m).powerset, ∏ i ∈ S, w i) ^ r =
        ∏ _s : Fin r, ∑ S : { S : Finset ℕ // S ∈ (Finset.range m).powerset }, ∏ i ∈ S.1, w i := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      congr 1
      exact (Finset.sum_attach (Finset.range m).powerset (fun S => ∏ i ∈ S, w i)).symm
    rw [hpow, Fintype.prod_sum]
  rw [hprod_r]
  -- Map `StrictPartPow r m` injectively into `Fin r → powerset (range m)` where every term equals `exp(-λ m / 2)`!
  let emb : StrictPartPow r m ↪ (Fin r → { S : Finset ℕ // S ∈ (Finset.range m).powerset }) :=
    ⟨fun I s => ⟨I.1 s, Finset.mem_powerset.mpr (strictPartPow_subset_range I s)⟩,
     fun _ _ h => Subtype.ext (funext fun s => congrArg Subtype.val (congrFun h s))⟩
  have hterm_eq : ∀ I : StrictPartPow r m,
      (∏ s : Fin r, ∏ i ∈ (emb I s).1, w i) = Real.exp (-(lam * ((m : ℝ) / 2))) := by
    intro I
    have h1 : ∀ s : Fin r, (∏ i ∈ I.1 s, w i) =
        Real.exp (-(lam * ((∑ i ∈ I.1 s, (2 * i + 1) : ℕ) : ℝ) / 2)) := by
      intro s
      simp only [w, ← Real.exp_sum]
      congr 1
      push_cast
      rw [Finset.mul_sum, Finset.sum_div, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    show (∏ s : Fin r, ∏ i ∈ I.1 s, w i) = Real.exp (-(lam * ((m : ℝ) / 2)))
    simp_rw [h1]
    rw [← Real.exp_sum]
    congr 1
    have hsum := I.2
    have hcast : ((∑ s : Fin r, ∑ i ∈ I.1 s, (2 * i + 1) : ℕ) : ℝ) = (m : ℝ) := by exact_mod_cast hsum
    rw [← hcast, ← mul_div_assoc, Nat.cast_sum, Finset.mul_sum, Finset.sum_div, ← Finset.sum_neg_distrib]
  have hle : ∑ I ∈ Finset.univ.map emb, (∏ s : Fin r, ∏ i ∈ (I s).1, w i) ≤
      ∑ I : Fin r → { S : Finset ℕ // S ∈ (Finset.range m).powerset },
        ∏ s : Fin r, ∏ i ∈ (I s).1, w i :=
    Finset.sum_le_univ_sum_of_nonneg fun _ => Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => hw_nonneg _
  rw [Finset.sum_map] at hle
  have hsum_emb : (∑ I : StrictPartPow r m, ∏ s : Fin r, ∏ i ∈ (emb I s).1, w i) =
      (strictPartPowDim r m : ℝ) * Real.exp (-(lam * ((m : ℝ) / 2))) := by
    simp_rw [hterm_eq]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, strictPartPowDim]
  linarith

private lemma log_strictPartPowDim_le (r m : ℕ) :
    Real.log (strictPartPowDim r m : ℝ) ≤
      lambdaConst * Real.sqrt ((r : ℝ) * ((m : ℝ) / 2)) := by
  by_cases hzero : r = 0 ∨ m = 0
  · rcases hzero with rfl | rfl
    · have hcard : strictPartPowDim 0 m ≤ 1 := by
        unfold strictPartPowDim
        have hsub : Subsingleton (StrictPartPow 0 m) :=
          ⟨fun a b => Subtype.ext (funext fun s => Fin.elim0 s)⟩
        exact Fintype.card_le_one_iff_subsingleton.mpr hsub
      have hlog : Real.log (strictPartPowDim 0 m : ℝ) ≤ 0 := by
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard with h0 | h1
        · simp [h0]
        · simp [h1]
      have hrhs : 0 ≤ lambdaConst * Real.sqrt ((0 : ℝ) * ((m : ℝ) / 2)) := by
        simp [lambdaConst]
      linarith
    · have hcard : strictPartPowDim r 0 ≤ 1 := by
        unfold strictPartPowDim
        have hsub : Subsingleton (StrictPartPow r 0) := ⟨fun a b => by
          apply Subtype.ext; funext s; ext i
          have h1 := strictPartPow_subset_range a s
          have h2 := strictPartPow_subset_range b s
          simp at h1 h2
          simp [h1, h2]⟩
        exact Fintype.card_le_one_iff_subsingleton.mpr hsub
      have hlog : Real.log (strictPartPowDim r 0 : ℝ) ≤ 0 := by
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard with h0 | h1
        · simp [h0]
        · simp [h1]
      have hrhs : 0 ≤ lambdaConst * Real.sqrt ((r : ℝ) * ((0 : ℝ) / 2)) := by
        simp [lambdaConst]
      linarith
  · push Not at hzero
    rcases hzero with ⟨hr0, hm0⟩
    by_cases hdim0 : strictPartPowDim r m = 0
    · simp only [hdim0, Nat.cast_zero, Real.log_zero]
      exact mul_nonneg (div_nonneg (le_of_lt Real.pi_pos) (Real.sqrt_nonneg 3)) (Real.sqrt_nonneg _)
    have hdim_pos : (0 : ℝ) < (strictPartPowDim r m : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hdim0)
    have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hr0)
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hm0)
    let lam : ℝ := Real.pi * Real.sqrt ((r : ℝ) / (6 * (m : ℝ)))
    have hlam_pos : 0 < lam := by
      simp only [lam]
      exact mul_pos Real.pi_pos (Real.sqrt_pos.mpr (by positivity))
    have hgf := strictPartPowDim_genfun hlam_pos r m
    have hprod_pos : 0 < (∏ i ∈ Finset.range m, (1 + Real.exp (-(lam * ((i : ℝ) + 1 / 2))))) ^ r :=
      pow_pos (Finset.prod_pos fun i _ => by positivity) r
    have hlog_le := Real.log_le_log (mul_pos hdim_pos (Real.exp_pos _)) hgf
    rw [Real.log_mul (ne_of_gt hdim_pos) (ne_of_gt (Real.exp_pos _)), Real.log_exp, Real.log_pow,
      Real.log_prod (fun i _ => by positivity)] at hlog_le
    have hsum := sum_log_one_add_exp_le hlam_pos m
    have hupper : Real.log (strictPartPowDim r m : ℝ) ≤
        lam * ((m : ℝ) / 2) + (r : ℝ) * (Real.pi ^ 2 / (12 * lam)) := by
      have := mul_le_mul_of_nonneg_left hsum (le_of_lt hr_pos)
      linarith
    have hopt : lam * ((m : ℝ) / 2) + (r : ℝ) * (Real.pi ^ 2 / (12 * lam)) =
        lambdaConst * Real.sqrt ((r : ℝ) * ((m : ℝ) / 2)) := by
      have hlam_ne : lam ≠ 0 := ne_of_gt hlam_pos
      have hsq : Real.sqrt ((r : ℝ) / (6 * (m : ℝ))) * Real.sqrt (6 * (m : ℝ)) = Real.sqrt (r : ℝ) := by
        rw [← Real.sqrt_mul (by positivity), div_mul_cancel₀ _ (by positivity)]
      have h1 : lam * ((m : ℝ) / 2) = Real.pi / (2 * Real.sqrt 3) * Real.sqrt ((r : ℝ) * ((m : ℝ) / 2)) := by
        have hposL : 0 ≤ lam * ((m : ℝ) / 2) := by positivity
        have hposR : 0 ≤ Real.pi / (2 * Real.sqrt 3) * Real.sqrt ((r : ℝ) * ((m : ℝ) / 2)) := by positivity
        refine (sq_eq_sq₀ hposL hposR).mp ?_
        simp only [lam, mul_pow, div_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (r : ℝ) / (6 * (m : ℝ))),
          Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3),
          Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (r : ℝ) * ((m : ℝ) / 2))]
        field_simp [ne_of_gt hm_pos]
        ring
      have h2 : (r : ℝ) * (Real.pi ^ 2 / (12 * lam)) =
          Real.pi / (2 * Real.sqrt 3) * Real.sqrt ((r : ℝ) * ((m : ℝ) / 2)) := by
        have hposL : 0 ≤ (r : ℝ) * (Real.pi ^ 2 / (12 * lam)) := by positivity
        have hposR : 0 ≤ Real.pi / (2 * Real.sqrt 3) * Real.sqrt ((r : ℝ) * ((m : ℝ) / 2)) := by positivity
        refine (sq_eq_sq₀ hposL hposR).mp ?_
        simp only [lam, mul_pow, div_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (r : ℝ) / (6 * (m : ℝ))),
          Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3),
          Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (r : ℝ) * ((m : ℝ) / 2))]
        field_simp [ne_of_gt Real.pi_pos, ne_of_gt hr_pos, ne_of_gt hm_pos]
        ring
      rw [h1, h2]
      unfold lambdaConst
      ring
    linarith

private lemma strictPartDim_eq_pow_one (m : ℕ) : strictPartDim m = strictPartPowDim 1 m := by
  unfold strictPartDim strictPartPowDim
  refine Fintype.card_congr
    { toFun := fun I => ⟨fun _ => I.1, by simp [I.2]⟩
      invFun := fun I => ⟨I.1 0, by simpa using I.2⟩
      left_inv := fun I => Subtype.ext rfl
      right_inv := fun I => Subtype.ext (funext fun s => by fin_cases s; rfl) }

private lemma log_strictPartDim_le (m : ℕ) :
    Real.log (strictPartDim m : ℝ) ≤ lambdaConst * Real.sqrt ((m : ℝ) / 2) := by
  rw [strictPartDim_eq_pow_one]
  simpa using log_strictPartPowDim_le 1 m

/-! ## Step 5: Asymptotic lower bound via independent Bernoulli sampling + Chebyshev -/

/-- Lower bound on `∫_0^M ln(1 + exp(-λx)) dx` via even partial sums + tail bound. -/
private lemma integral_log_one_add_exp_ge {lam : ℝ} (hlam : 0 < lam) {M : ℝ} (hM : 0 ≤ M) :
    Real.pi ^ 2 / (12 * lam) - (1 / lam) * Real.exp (-(lam * M)) ≤
      ∫ x in (0 : ℝ)..M, Real.log (1 + Real.exp (-(lam * x))) := by
  have hcont : Continuous (fun x => Real.log (1 + Real.exp (-(lam * x)))) :=
    Continuous.log
      (continuous_const.add (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg))
      (fun x => by positivity)
  -- For any `K : ℕ`, `∫_0^M log(1 + e^{-λx}) dx ≥ ∫_0^M (even partial sum) dx`,
  -- and the difference from `∫_0^∞` is `≤ ∫_M^∞ e^{-λx} dx = e^{-λM}/λ`!
  have hge_K : ∀ K : ℕ,
      (1 / lam) * (∑ k ∈ Finset.range (2 * K), ((-1 : ℝ) ^ k) / ((k + 1 : ℕ) : ℝ) ^ 2) -
        (1 / lam) * Real.exp (-(lam * M)) ≤
        ∫ x in (0 : ℝ)..M, Real.log (1 + Real.exp (-(lam * x))) := by
    intro K
    -- Bound on `[0, N]` for `N ≥ M`, then subtract `[M, N]` which is `≤ ∫_M^N e^{-λx} dx ≤ e^{-λM}/λ`!
    have hN_bound : ∀ N : ℝ, M ≤ N →
        (1 / lam) * (∑ k ∈ Finset.range (2 * K),
          ((-1 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ) ^ 2) * (1 - Real.exp (-((k + 1 : ℝ) * lam * N)))) -
          (1 / lam) * Real.exp (-(lam * M)) ≤
          ∫ x in (0 : ℝ)..M, Real.log (1 + Real.exp (-(lam * x))) := by
      intro N hMN
      have hN0 : 0 ≤ N := le_trans hM hMN
      have hge_N : (∫ x in (0 : ℝ)..N, ∑ k ∈ Finset.range (2 * K),
            ((-1 : ℝ) ^ k / (k + 1 : ℝ)) * Real.exp (-((k + 1 : ℝ) * lam * x))) ≤
          ∫ x in (0 : ℝ)..N, Real.log (1 + Real.exp (-(lam * x))) := by
        refine intervalIntegral.integral_mono_on hN0 ?_ (hcont.intervalIntegrable 0 N) ?_
        · exact (continuous_finsetSum _ fun k _ => continuous_const.mul
            (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg)).intervalIntegrable 0 N
        · intro x _
          have h1 := even_partial_le_log_one_add K (le_of_lt (Real.exp_pos (-(lam * x))))
          refine le_trans (le_of_eq (Finset.sum_congr rfl fun k _ => ?_)) h1
          congr 1
          rw [← Real.exp_nat_mul]
          congr 1; push_cast; ring
      have hint_sum : (∫ x in (0 : ℝ)..N, ∑ k ∈ Finset.range (2 * K),
            ((-1 : ℝ) ^ k / (k + 1 : ℝ)) * Real.exp (-((k + 1 : ℝ) * lam * x))) =
          (1 / lam) * ∑ k ∈ Finset.range (2 * K),
            ((-1 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ) ^ 2) * (1 - Real.exp (-((k + 1 : ℝ) * lam * N))) := by
        rw [intervalIntegral.integral_finsetSum]
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [intervalIntegral.integral_const_mul,
            integral_exp_neg_mul (by positivity : 0 < (k + 1 : ℝ) * lam) N]
          have hk : (k : ℝ) + 1 ≠ 0 := by positivity
          push_cast; field_simp [ne_of_gt hlam, hk]
        · intro k _
          exact (continuous_const.mul
            (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg)).intervalIntegrable 0 N
      have htail : ∫ x in M..N, Real.log (1 + Real.exp (-(lam * x))) ≤
          (1 / lam) * Real.exp (-(lam * M)) := by
        have hle_exp : ∫ x in M..N, Real.log (1 + Real.exp (-(lam * x))) ≤
            ∫ x in M..N, Real.exp (-(lam * x)) := by
          refine intervalIntegral.integral_mono_on hMN (hcont.intervalIntegrable M N)
            ((Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).intervalIntegrable M N) ?_
          intro x _
          have := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + Real.exp (-(lam * x)))
          linarith
        have hexp_int : ∫ x in M..N, Real.exp (-(lam * x)) =
            (Real.exp (-(lam * M)) - Real.exp (-(lam * N))) / lam := by
          have h0N := integral_exp_neg_mul hlam N
          have h0M := integral_exp_neg_mul hlam M
          have hexp_cont : Continuous (fun x : ℝ => Real.exp (-(lam * x))) :=
            Real.continuous_exp.comp (continuous_const.mul continuous_id).neg
          have hadd := intervalIntegral.integral_add_adjacent_intervals
            (μ := MeasureTheory.volume)
            (hexp_cont.intervalIntegrable 0 M)
            (hexp_cont.intervalIntegrable M N)
          rw [h0M, h0N] at hadd
          have hlam_ne : lam ≠ 0 := ne_of_gt hlam
          field_simp [hlam_ne] at hadd ⊢
          linarith
        have hpos_N : 0 ≤ Real.exp (-(lam * N)) / lam := by positivity
        rw [hexp_int] at hle_exp
        have : (Real.exp (-(lam * M)) - Real.exp (-(lam * N))) / lam =
            (1 / lam) * Real.exp (-(lam * M)) - Real.exp (-(lam * N)) / lam := by ring
        linarith
      have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
        (hcont.intervalIntegrable 0 M) (hcont.intervalIntegrable M N)
      linarith
    have hlim : Tendsto (fun N : ℝ =>
        (1 / lam) * (∑ k ∈ Finset.range (2 * K),
          ((-1 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ) ^ 2) * (1 - Real.exp (-((k + 1 : ℝ) * lam * N)))) -
          (1 / lam) * Real.exp (-(lam * M)))
        atTop (𝓝 ((1 / lam) * (∑ k ∈ Finset.range (2 * K),
          ((-1 : ℝ) ^ k) / ((k + 1 : ℕ) : ℝ) ^ 2) - (1 / lam) * Real.exp (-(lam * M)))) := by
      refine (Tendsto.const_mul (1 / lam) ?_).sub tendsto_const_nhds
      have hterm : ∀ k ∈ Finset.range (2 * K),
          Tendsto (fun N : ℝ => ((-1 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ) ^ 2) *
            (1 - Real.exp (-((k + 1 : ℝ) * lam * N))))
            atTop (𝓝 (((-1 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ) ^ 2) * (1 - 0))) := by
        intro k _
        refine Tendsto.const_mul _ (tendsto_const_nhds.sub ?_)
        exact Real.tendsto_exp_atBot.comp
          (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop (by positivity : 0 < (k + 1 : ℝ) * lam)))
      simpa using tendsto_finsetSum _ hterm
    refine le_of_tendsto hlim ?_
    filter_upwards [Filter.eventually_ge_atTop M] with N hMN
    exact hN_bound N hMN
  have hlimK : Tendsto (fun K : ℕ =>
      (1 / lam) * (∑ k ∈ Finset.range (2 * K), ((-1 : ℝ) ^ k) / ((k + 1 : ℕ) : ℝ) ^ 2) -
        (1 / lam) * Real.exp (-(lam * M)))
      atTop (𝓝 ((1 / lam) * (Real.pi ^ 2 / 12) - (1 / lam) * Real.exp (-(lam * M)))) := by
    have hsub : Tendsto (fun K : ℕ => 2 * K) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b => ⟨b, fun a ha => by omega⟩
    exact ((alternating_basel_tendsto.comp hsub).const_mul (1 / lam)).sub tendsto_const_nhds
  have hres := le_of_tendsto hlimK (Eventually.of_forall hge_K)
  linarith [show (1 / lam) * (Real.pi ^ 2 / 12) = Real.pi ^ 2 / (12 * lam) by ring]

/-- Lower bound on `∑_{i < M} log(1 + exp(-λ(i + 1/2)))`: differs from integral by at most `log 2`. -/
private lemma sum_log_one_add_exp_ge {lam : ℝ} (hlam : 0 < lam) (M : ℕ) :
    Real.pi ^ 2 / (12 * lam) - (1 / lam) * Real.exp (-(lam * (M : ℝ))) - Real.log 2 ≤
      ∑ i ∈ Finset.range M, Real.log (1 + Real.exp (-(lam * ((i : ℝ) + 1 / 2)))) := by
  -- Antitonicity of `g(x) = log(1 + e^{-λx})`: `∫_{i+1/2}^{i+3/2} g(x) dx ≤ g(i + 1/2)`,
  -- and `∫_0^{1/2} g(x) dx ≤ (1/2) log 2 ≤ log 2`!
  let g : ℝ → ℝ := fun x => Real.log (1 + Real.exp (-(lam * x)))
  have hg_cont : Continuous g :=
    Continuous.log
      (continuous_const.add (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg))
      (fun x => by positivity)
  have hg_anti : Antitone g := fun x y hxy =>
    Real.log_le_log (by positivity) (by linarith [Real.exp_le_exp.mpr (by nlinarith : -(lam * y) ≤ -(lam * x))])
  have hstep : ∀ i : ℕ, ∫ x in ((i : ℝ) + 1 / 2)..((i : ℝ) + 3 / 2), g x ≤ g ((i : ℝ) + 1 / 2) := by
    intro i
    have hle : (∫ x in ((i : ℝ) + 1 / 2)..((i : ℝ) + 3 / 2), g x) ≤
        ∫ _x in ((i : ℝ) + 1 / 2)..((i : ℝ) + 3 / 2), g ((i : ℝ) + 1 / 2) :=
      intervalIntegral.integral_mono_on (by linarith : (i : ℝ) + 1 / 2 ≤ (i : ℝ) + 3 / 2)
        (hg_cont.intervalIntegrable _ _) intervalIntegrable_const
        (fun x hx => hg_anti hx.1)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hle
    have hdiff : ((i : ℝ) + 3 / 2) - ((i : ℝ) + 1 / 2) = 1 := by ring
    rw [hdiff, one_mul] at hle
    exact hle
  have hsum_int : ∫ x in (1 / 2 : ℝ)..((M : ℝ) + 1 / 2), g x ≤
      ∑ i ∈ Finset.range M, g ((i : ℝ) + 1 / 2) := by
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.sum_range_succ, Nat.cast_succ]
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hg_cont.intervalIntegrable (1 / 2) ((M : ℝ) + 1 / 2))
        (hg_cont.intervalIntegrable ((M : ℝ) + 1 / 2) ((M : ℝ) + 1 + 1 / 2))]
      have h1 : (M : ℝ) + 1 + 1 / 2 = (M : ℝ) + 3 / 2 := by ring
      rw [h1]
      exact add_le_add ih (hstep M)
  have hhead : ∫ x in (0 : ℝ)..(1 / 2 : ℝ), g x ≤ Real.log 2 := by
    have hle : (∫ x in (0 : ℝ)..(1 / 2 : ℝ), g x) ≤ ∫ _x in (0 : ℝ)..(1 / 2 : ℝ), Real.log 2 :=
      intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (hg_cont.intervalIntegrable _ _) intervalIntegrable_const
        (fun x hx => (hg_anti hx.1).trans (by simp only [g, mul_zero, neg_zero, Real.exp_zero]; norm_num))
    have h1 : ∫ _x in (0 : ℝ)..(1 / 2 : ℝ), Real.log 2 = (1 / 2 : ℝ) * Real.log 2 := by
      simp [intervalIntegral.integral_const]
    rw [h1] at hle
    linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
  have h0M : ∫ x in (0 : ℝ)..(M : ℝ), g x ≤ ∫ x in (0 : ℝ)..((M : ℝ) + 1 / 2), g x := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable 0 (M : ℝ)) (hg_cont.intervalIntegrable (M : ℝ) ((M : ℝ) + 1 / 2))]
    have hpos : 0 ≤ ∫ x in (M : ℝ)..((M : ℝ) + 1 / 2), g x :=
      intervalIntegral.integral_nonneg (by linarith) fun x _ =>
        Real.log_nonneg (by linarith [Real.exp_pos (-(lam * x))])
    linarith
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
    (hg_cont.intervalIntegrable 0 (1 / 2)) (hg_cont.intervalIntegrable (1 / 2) ((M : ℝ) + 1 / 2))
  have hge := integral_log_one_add_exp_ge hlam (Nat.cast_nonneg M)
  simp only [g] at hsum_int hhead h0M hsplit
  linarith

/-- Mean estimate via integration by parts + convexity of `log Z(λ)`:
since `μ(λ) = -d/dλ log Z(λ)` is decreasing in `λ`, for any `0 < δ < λ`,
`(log Z(λ - δ) - log Z(λ)) / δ ≥ μ(λ) ≥ (log Z(λ) - log Z(λ + δ)) / δ`! -/
private lemma bernoulli_mean_bounds {lam : ℝ} (_hlam : 0 < lam) (M : ℕ)
    {δ : ℝ} (hδ0 : 0 < δ) (_hδl : δ < lam) :
    let logZ (a : ℝ) : ℝ := ∑ i ∈ Finset.range M, Real.log (1 + Real.exp (-(a * ((i : ℝ) + 1 / 2))))
    let μ : ℝ := ∑ i ∈ Finset.range M, ((i : ℝ) + 1 / 2) / (1 + Real.exp (lam * ((i : ℝ) + 1 / 2)))
    (logZ lam - logZ (lam + δ)) / δ ≤ μ ∧ μ ≤ (logZ (lam - δ) - logZ lam) / δ := by
  intro logZ μ
  let logZ' (a : ℝ) : ℝ := -∑ i ∈ Finset.range M, ((i : ℝ) + 1 / 2) / (1 + Real.exp (a * ((i : ℝ) + 1 / 2)))
  have hderiv : ∀ a : ℝ, HasDerivAt logZ (logZ' a) a := by
    intro a
    simp only [logZ, logZ', ← Finset.sum_neg_distrib]
    refine HasDerivAt.fun_sum fun i _ => ?_
    have h1 : HasDerivAt (fun t => -(t * ((i : ℝ) + 1 / 2))) (-((i : ℝ) + 1 / 2)) a :=
      (((hasDerivAt_id a).mul_const ((i : ℝ) + 1 / 2)).neg).congr_deriv (by ring)
    have h2 := (h1.exp.const_add (1 : ℝ)).log (by positivity)
    refine h2.congr_deriv ?_
    have hexp_pos : 0 < Real.exp (a * ((i : ℝ) + 1 / 2)) := Real.exp_pos _
    rw [Real.exp_neg]
    field_simp [ne_of_gt hexp_pos]
    ring
  have hmono : Monotone logZ' := by
    intro a b hab
    simp only [logZ', neg_le_neg_iff]
    refine Finset.sum_le_sum fun i _ => ?_
    refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
    have : a * ((i : ℝ) + 1 / 2) ≤ b * ((i : ℝ) + 1 / 2) :=
      mul_le_mul_of_nonneg_right hab (by positivity)
    linarith [Real.exp_le_exp.mpr this]
  constructor
  · obtain ⟨ξ, hξ, hmvt⟩ := exists_hasDerivAt_eq_slope logZ logZ' (by linarith : lam < lam + δ)
      (fun t _ => (hderiv t).continuousAt.continuousWithinAt) (fun t _ => hderiv t)
    have h1 : logZ' lam ≤ logZ' ξ := hmono (le_of_lt hξ.1)
    have h2 : logZ' ξ = (logZ (lam + δ) - logZ lam) / δ := by
      have : lam + δ - lam = δ := by ring
      rwa [this] at hmvt
    have h3 : logZ' lam = -μ := rfl
    linarith [show (logZ lam - logZ (lam + δ)) / δ = -((logZ (lam + δ) - logZ lam) / δ) by ring]
  · obtain ⟨ξ, hξ, hmvt⟩ := exists_hasDerivAt_eq_slope logZ logZ' (by linarith : lam - δ < lam)
      (fun t _ => (hderiv t).continuousAt.continuousWithinAt) (fun t _ => hderiv t)
    have h1 : logZ' ξ ≤ logZ' lam := hmono (le_of_lt hξ.2)
    have h2 : logZ' ξ = (logZ lam - logZ (lam - δ)) / δ := by
      have : lam - (lam - δ) = δ := by ring
      rwa [this] at hmvt
    have h3 : logZ' lam = -μ := rfl
    linarith [show (logZ (lam - δ) - logZ lam) / δ = -((logZ lam - logZ (lam - δ)) / δ) by ring]

/-- Clean variance bound with constant `25 / λ^3` (using `1 - exp(-t) ≥ (3/4) t` for `t ∈ (0, 1/2]`). -/
private lemma bernoulli_var_le_25 {lam : ℝ} (hlam : 0 < lam) (hlam1 : lam ≤ 1) (M : ℕ) :
    (∑ i ∈ Finset.range M,
      ((i : ℝ) + 1 / 2) ^ 2 *
        (1 / (1 + Real.exp (lam * ((i : ℝ) + 1 / 2)))) *
        (1 - 1 / (1 + Real.exp (lam * ((i : ℝ) + 1 / 2))))) ≤ 25 / lam ^ 3 := by
  have hexp_quad : ∀ y : ℝ, 0 ≤ y → y ^ 2 * Real.exp (-(y / 2)) ≤ 8 := by
    intro y hy
    have h1 : (y / 2) ^ 2 / 2 ≤ Real.exp (y / 2) := by
      have := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ y / 2) 3
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at this
      norm_num at this
      linarith
    have hpos : 0 < Real.exp (y / 2) := Real.exp_pos _
    rw [Real.exp_neg]
    have h2 : y ^ 2 ≤ 8 * Real.exp (y / 2) := by linarith
    calc y ^ 2 * (Real.exp (y / 2))⁻¹
        ≤ (8 * Real.exp (y / 2)) * (Real.exp (y / 2))⁻¹ :=
          mul_le_mul_of_nonneg_right h2 (le_of_lt (inv_pos.mpr hpos))
      _ = 8 := by field_simp [ne_of_gt hpos]
  have hterm : ∀ i : ℕ,
      ((i : ℝ) + 1 / 2) ^ 2 *
        (1 / (1 + Real.exp (lam * ((i : ℝ) + 1 / 2)))) *
        (1 - 1 / (1 + Real.exp (lam * ((i : ℝ) + 1 / 2)))) ≤
      (8 / lam ^ 2) * Real.exp (-(lam / 2) * (i : ℝ)) := by
    intro i
    have he : 0 < Real.exp (lam * ((i : ℝ) + 1 / 2)) := Real.exp_pos _
    have hp1 : 1 / (1 + Real.exp (lam * ((i : ℝ) + 1 / 2))) ≤ Real.exp (-(lam * ((i : ℝ) + 1 / 2))) := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ he (by linarith)
    have hp2 : 1 - 1 / (1 + Real.exp (lam * ((i : ℝ) + 1 / 2))) ≤ 1 := by
      have : 0 ≤ 1 / (1 + Real.exp (lam * ((i : ℝ) + 1 / 2))) := by positivity
      linarith
    have hstep1 : ((i : ℝ) + 1 / 2) ^ 2 *
        (1 / (1 + Real.exp (lam * ((i : ℝ) + 1 / 2)))) *
        (1 - 1 / (1 + Real.exp (lam * ((i : ℝ) + 1 / 2)))) ≤
        ((i : ℝ) + 1 / 2) ^ 2 * Real.exp (-(lam * ((i : ℝ) + 1 / 2))) := by
      have hA : ((i : ℝ) + 1 / 2) ^ 2 * (1 / (1 + Real.exp (lam * ((i : ℝ) + 1 / 2)))) ≤
          ((i : ℝ) + 1 / 2) ^ 2 * Real.exp (-(lam * ((i : ℝ) + 1 / 2))) :=
        mul_le_mul_of_nonneg_left hp1 (sq_nonneg _)
      calc _ ≤ ((i : ℝ) + 1 / 2) ^ 2 * (1 / (1 + Real.exp (lam * ((i : ℝ) + 1 / 2)))) * 1 :=
            mul_le_mul_of_nonneg_left hp2 (by positivity)
        _ ≤ _ := by simpa using hA
    have hsplit : Real.exp (-(lam * ((i : ℝ) + 1 / 2))) =
        Real.exp (-(lam * ((i : ℝ) + 1 / 2) / 2)) * Real.exp (-(lam * ((i : ℝ) + 1 / 2) / 2)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hq := hexp_quad (lam * ((i : ℝ) + 1 / 2)) (by positivity)
    have hlam2 : 0 < lam ^ 2 := sq_pos_of_pos hlam
    have hq' : ((i : ℝ) + 1 / 2) ^ 2 * Real.exp (-(lam * ((i : ℝ) + 1 / 2) / 2)) ≤ 8 / lam ^ 2 := by
      rw [le_div_iff₀ hlam2]
      have : ((i : ℝ) + 1 / 2) ^ 2 * Real.exp (-(lam * ((i : ℝ) + 1 / 2) / 2)) * lam ^ 2 =
          (lam * ((i : ℝ) + 1 / 2)) ^ 2 * Real.exp (-(lam * ((i : ℝ) + 1 / 2) / 2)) := by ring
      linarith
    have htail : Real.exp (-(lam * ((i : ℝ) + 1 / 2) / 2)) ≤ Real.exp (-(lam / 2) * (i : ℝ)) :=
      Real.exp_le_exp.mpr (by nlinarith)
    calc _ ≤ ((i : ℝ) + 1 / 2) ^ 2 * Real.exp (-(lam * ((i : ℝ) + 1 / 2))) := hstep1
      _ = (((i : ℝ) + 1 / 2) ^ 2 * Real.exp (-(lam * ((i : ℝ) + 1 / 2) / 2))) *
            Real.exp (-(lam * ((i : ℝ) + 1 / 2) / 2)) := by rw [hsplit]; ring
      _ ≤ (8 / lam ^ 2) * Real.exp (-(lam / 2) * (i : ℝ)) :=
          mul_le_mul hq' htail (le_of_lt (Real.exp_pos _)) (by positivity)
  have hsum_le : (∑ i ∈ Finset.range M,
      ((i : ℝ) + 1 / 2) ^ 2 *
        (1 / (1 + Real.exp (lam * ((i : ℝ) + 1 / 2)))) *
        (1 - 1 / (1 + Real.exp (lam * ((i : ℝ) + 1 / 2))))) ≤
      (8 / lam ^ 2) * ∑ i ∈ Finset.range M, (Real.exp (-(lam / 2))) ^ i := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    refine (hterm i).trans_eq ?_
    congr 1; rw [← Real.exp_nat_mul]; congr 1; ring
  have hr_lt1 : Real.exp (-(lam / 2)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hgeom : (∑ i ∈ Finset.range M, (Real.exp (-(lam / 2))) ^ i) ≤
      1 / (1 - Real.exp (-(lam / 2))) := by
    rw [geom_sum_eq (ne_of_lt hr_lt1)]
    have h1 : 0 < 1 - Real.exp (-(lam / 2)) := by linarith
    have h2 : (Real.exp (-(lam / 2)) ^ M - 1) / (Real.exp (-(lam / 2)) - 1) =
        (1 - Real.exp (-(lam / 2)) ^ M) / (1 - Real.exp (-(lam / 2))) := by
      have hne1 : Real.exp (-(lam / 2)) - 1 ≠ 0 := by linarith
      have hne2 : 1 - Real.exp (-(lam / 2)) ≠ 0 := by linarith
      field_simp [hne1, hne2]; ring
    rw [h2]
    exact div_le_div_of_nonneg_right (by linarith [pow_nonneg (le_of_lt (Real.exp_pos (-(lam / 2)))) M]) (le_of_lt h1)
  have hden : lam / 3 ≤ 1 - Real.exp (-(lam / 2)) := by
    have h1 : 1 + lam / 2 ≤ Real.exp (lam / 2) := by linarith [Real.add_one_le_exp (lam / 2)]
    have h2 : Real.exp (-(lam / 2)) ≤ 1 / (1 + lam / 2) := by
      rw [Real.exp_neg, one_div]; exact inv_anti₀ (by positivity) h1
    have h3 : lam / 3 ≤ 1 - 1 / (1 + lam / 2) := by
      have hpos : 0 < 1 + lam / 2 := by positivity
      have h4 : 1 - 1 / (1 + lam / 2) = (lam / 2) / (1 + lam / 2) := by field_simp [ne_of_gt hpos]; ring
      rw [h4, div_le_div_iff₀ (by norm_num) hpos]
      nlinarith
    linarith
  calc _ ≤ (8 / lam ^ 2) * (1 / (1 - Real.exp (-(lam / 2)))) :=
        hsum_le.trans (mul_le_mul_of_nonneg_left hgeom (by positivity))
    _ ≤ (8 / lam ^ 2) * (1 / (lam / 3)) :=
        mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity) hden) (by positivity)
    _ = 24 / lam ^ 3 := by field_simp [ne_of_gt hlam]; ring
    _ ≤ 25 / lam ^ 3 := div_le_div_of_nonneg_right (by norm_num) (by positivity)

/-- Explicit finite-product Bernoulli mean & variance identity on `Fin M → Bool`. -/
private lemma bernoulli_chebyshev (M : ℕ) (p : Fin M → ℝ) (w : Fin M → ℝ)
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1) {t : ℝ} (ht : 0 < t) :
    let prob (b : Fin M → Bool) : ℝ := ∏ i : Fin M, if b i then p i else 1 - p i
    let X (b : Fin M → Bool) : ℝ := ∑ i : Fin M, if b i then w i else 0
    let μ : ℝ := ∑ i : Fin M, p i * w i
    let V : ℝ := ∑ i : Fin M, p i * (1 - p i) * w i ^ 2
    (∑ b : Fin M → Bool, prob b = 1) ∧
    (∑ b : Fin M → Bool, prob b * (X b - μ) ^ 2 = V) ∧
    (∑ b ∈ Finset.univ.filter (fun b => |X b - μ| ≤ t), prob b ≥ 1 - V / t ^ 2) := by
  intro prob X μ V
  have hprob_nonneg : ∀ b : Fin M → Bool, 0 ≤ prob b := fun b =>
    Finset.prod_nonneg fun i _ => by split_ifs <;> linarith [hp0 i, hp1 i]
  -- General product-sum helper: `∑_b ∏_i f i (b i) = ∏_i (f i true + f i false)`.
  have hprod_sum : ∀ f : Fin M → Bool → ℝ,
      (∑ b : Fin M → Bool, ∏ i : Fin M, f i (b i)) = ∏ i : Fin M, (f i true + f i false) := by
    intro f
    rw [← Fintype.prod_sum]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp
  have hsum1 : ∑ b : Fin M → Bool, prob b = 1 := by
    have := hprod_sum (fun i c => if c then p i else 1 - p i)
    simp only [↓reduceIte, Bool.false_eq_true, add_sub_cancel, Finset.prod_const_one] at this
    exact this
  -- Centered coordinate `Y i c := (if c then w i else 0) - p i * w i`, with `E[Y i] = 0` and `E[Y i^2] = p_i(1-p_i)w_i^2`.
  let Y (i : Fin M) (c : Bool) : ℝ := (if c then w i else 0) - p i * w i
  have hEY0 : ∀ i : Fin M, p i * Y i true + (1 - p i) * Y i false = 0 := by
    intro i; simp only [Y, ↓reduceIte, Bool.false_eq_true]; ring
  have hEY2 : ∀ i : Fin M, p i * (Y i true) ^ 2 + (1 - p i) * (Y i false) ^ 2 = p i * (1 - p i) * w i ^ 2 := by
    intro i; simp only [Y, ↓reduceIte, Bool.false_eq_true]; ring
  have hX_sub : ∀ b : Fin M → Bool, X b - μ = ∑ i : Fin M, Y i (b i) := by
    intro b; simp only [X, μ, Y, Finset.sum_sub_distrib]
  have hvar : ∑ b : Fin M → Bool, prob b * (X b - μ) ^ 2 = V := by
    simp_rw [hX_sub, sq, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_single i]
    · have hfac : ∀ b : Fin M → Bool,
          prob b * (Y i (b i) * Y i (b i)) =
          ∏ k : Fin M, (if k = i then (if b k then p k else 1 - p k) * (Y k (b k)) ^ 2
                        else if b k then p k else 1 - p k) := by
        intro b
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
        simp only [↓reduceIte, prob]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
        have hrest : (∏ x ∈ Finset.univ.erase i,
              if x = i then (if b x then p x else 1 - p x) * Y x (b x) ^ 2
              else if b x then p x else 1 - p x) =
            ∏ x ∈ Finset.univ.erase i, if b x then p x else 1 - p x :=
          Finset.prod_congr rfl fun x hx => if_neg (Finset.ne_of_mem_erase hx)
        rw [hrest]; ring
      simp_rw [hfac]
      rw [hprod_sum (fun k c => if k = i then (if c then p k else 1 - p k) * (Y k c) ^ 2
                                else if c then p k else 1 - p k)]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      simp only [↓reduceIte, Bool.false_eq_true, hEY2 i]
      have hrest : (∏ x ∈ Finset.univ.erase i,
          ((if x = i then p x * Y x true ^ 2 else p x) +
           (if x = i then (1 - p x) * Y x false ^ 2 else 1 - p x))) = 1 :=
        Finset.prod_eq_one fun x hx => by simp [Finset.ne_of_mem_erase hx]
      rw [hrest, mul_one]
    · intro j _ hji
      have hfac : ∀ b : Fin M → Bool,
          prob b * (Y i (b i) * Y j (b j)) =
          ∏ k : Fin M, (if k = i then (if b k then p k else 1 - p k) * Y k (b k)
                        else if k = j then (if b k then p k else 1 - p k) * Y k (b k)
                        else if b k then p k else 1 - p k) := by
        intro b
        have hij : i ≠ j := Ne.symm hji
        have hmemj : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
            ← Finset.mul_prod_erase _ _ hmemj]
        simp only [↓reduceIte, hji, prob]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
            ← Finset.mul_prod_erase _ _ hmemj]
        have hrest : (∏ x ∈ (Finset.univ.erase i).erase j,
              if x = i then (if b x then p x else 1 - p x) * Y x (b x)
              else if x = j then (if b x then p x else 1 - p x) * Y x (b x)
              else if b x then p x else 1 - p x) =
            ∏ x ∈ (Finset.univ.erase i).erase j, if b x then p x else 1 - p x := by
          refine Finset.prod_congr rfl fun x hx => ?_
          have hxj : x ≠ j := (Finset.mem_erase.mp hx).1
          have hxi : x ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
          simp [hxi, hxj]
        rw [hrest]; ring
      simp_rw [hfac]
      rw [hprod_sum (fun k c => if k = i then (if c then p k else 1 - p k) * Y k c
                                else if k = j then (if c then p k else 1 - p k) * Y k c
                                else if c then p k else 1 - p k)]
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      simp only [↓reduceIte, Bool.false_eq_true, hEY0 i]
    · intro h; exact absurd (Finset.mem_univ _) h
  -- Chebyshev: `t^2 * P(|X - μ| > t) ≤ V`
  have hbad : t ^ 2 * (∑ b ∈ Finset.univ.filter (fun b => ¬ |X b - μ| ≤ t), prob b) ≤ V := by
    rw [← hvar, Finset.mul_sum]
    have h1 : (∑ b ∈ Finset.univ.filter (fun b => ¬ |X b - μ| ≤ t), t ^ 2 * prob b) ≤
        ∑ b ∈ Finset.univ.filter (fun b => ¬ |X b - μ| ≤ t), prob b * (X b - μ) ^ 2 := by
      refine Finset.sum_le_sum fun b hb => ?_
      have hgt : t < |X b - μ| := lt_of_not_ge (Finset.mem_filter.mp hb).2
      have hsq : t ^ 2 ≤ (X b - μ) ^ 2 := by
        rw [← sq_abs (X b - μ)]
        exact pow_le_pow_left₀ (le_of_lt ht) (le_of_lt hgt) 2
      nlinarith [hprob_nonneg b]
    have h2 : (∑ b ∈ Finset.univ.filter (fun b => ¬ |X b - μ| ≤ t), prob b * (X b - μ) ^ 2) ≤
        ∑ b : Fin M → Bool, prob b * (X b - μ) ^ 2 :=
      Finset.sum_le_univ_sum_of_nonneg fun b => mul_nonneg (hprob_nonneg b) (sq_nonneg _)
    exact h1.trans h2
  have hcompl := Finset.sum_filter_add_sum_filter_not Finset.univ (fun b : Fin M → Bool => |X b - μ| ≤ t) prob
  rw [hsum1] at hcompl
  have hbad_le : ∑ b ∈ Finset.univ.filter (fun b => ¬ |X b - μ| ≤ t), prob b ≤ V / t ^ 2 :=
    (le_div_iff₀ (sq_pos_of_pos ht)).mpr (by linarith)
  exact ⟨hsum1, hvar, by linarith⟩

/-- Standalone combinatorial injection from a family of `Fin M → Bool` vectors of doubled energy `≤ M`
into `Σ m : Fin (M + 1), StrictPart m`, decoupled from real-analysis `let` bindings. -/
private lemma card_subset_le_sum_strictPartDim (M : ℕ) (Good : Finset (Fin M → Bool))
    (hle : ∀ b ∈ Good,
      ∑ j ∈ (Finset.univ.filter fun i : Fin M => b i).image Fin.val, (2 * j + 1) ≤ M) :
    Good.card ≤ ∑ m : Fin (M + 1), strictPartDim m.1 := by
  let toPart (b : Fin M → Bool) : Finset ℕ :=
    (Finset.univ.filter fun i : Fin M => b i).image Fin.val
  have htoPart_inj : Function.Injective toPart := by
    intro b₁ b₂ heq
    funext i
    have hmem : i.1 ∈ toPart b₁ ↔ i.1 ∈ toPart b₂ := by rw [heq]
    simp only [toPart, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    have h1 : b₁ i = true ↔ b₂ i = true := by
      constructor
      · intro h; obtain ⟨j, hj, hjv⟩ := hmem.mp ⟨i, h, rfl⟩; rwa [Fin.ext hjv] at hj
      · intro h; obtain ⟨j, hj, hjv⟩ := hmem.mpr ⟨i, h, rfl⟩; rwa [Fin.ext hjv] at hj
    cases hb1 : b₁ i <;> cases hb2 : b₂ i <;> simp_all
  let f : { b : Fin M → Bool // b ∈ Good } → Σ m : Fin (M + 1), StrictPart m.1 := fun b =>
    ⟨⟨∑ j ∈ toPart b.1, (2 * j + 1), Nat.lt_succ_of_le (hle b.1 b.2)⟩, ⟨toPart b.1, rfl⟩⟩
  have hf_inj : Function.Injective f := by
    intro a b h
    apply Subtype.ext
    apply htoPart_inj
    exact congrArg (fun x : Σ m : Fin (M + 1), StrictPart m.1 => x.2.1) h
  have hc := Fintype.card_le_of_injective f hf_inj
  rw [Fintype.card_coe, Fintype.card_sigma] at hc
  exact hc

private lemma lambdaConst_le_three : lambdaConst ≤ 3 := by
  unfold lambdaConst
  rw [div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
  have hsq3 : (1.5 : ℝ) ≤ Real.sqrt 3 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  nlinarith only [hpi4, hsq3]

/-- Standalone mean and partition-function bounds at `s = (M/2)^(1/8) > 100`. -/
private lemma log_strictPartDim_mean_and_Z (M : ℕ) {s : ℝ} (hs100 : 100 < s)
    (hs8 : s ^ 8 = (M : ℝ) / 2) :
    let E₁ : ℝ := (M : ℝ) / 2 - s ^ 7
    let lam : ℝ := Real.pi / Real.sqrt (12 * E₁)
    let logZ : ℝ := ∑ i ∈ Finset.range M, Real.log (1 + Real.exp (-(lam * ((i : ℝ) + 1 / 2))))
    let μ : ℝ := ∑ i ∈ Finset.range M, ((i : ℝ) + 1 / 2) / (1 + Real.exp (lam * ((i : ℝ) + 1 / 2)))
    (0 < E₁ ∧ E₁ ≤ (M : ℝ) / 2) ∧
    (0 < lam ∧ 1 / (2 * s ^ 4) ≤ lam ∧ lam ≤ 2 / s ^ 4 ∧ lam ≤ 1) ∧
    (Real.pi ^ 2 / (12 * lam) - 5 ≤ logZ) ∧
    (E₁ - s ^ 7 / 2 ≤ μ ∧ μ ≤ E₁ + s ^ 7 / 2) := by
  intro E₁ lam logZ μ
  have hpi : 3 < Real.pi := Real.pi_gt_three
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  have hs_pos : 0 < s := by linarith only [hs100]
  let E : ℝ := (M : ℝ) / 2
  change s ^ 8 = E at hs8
  have hE_pos : 0 < E := by rw [← hs8]; exact pow_pos hs_pos 8
  have hE₁_eq : E₁ = s ^ 7 * (s - 1) := by
    change E - s ^ 7 = s ^ 7 * (s - 1); rw [← hs8]; ring
  have hE₁_pos : 0 < E₁ := by rw [hE₁_eq]; nlinarith only [hs100, pow_pos hs_pos 7]
  have hE₁_ge : E / 2 ≤ E₁ := by
    simp only [E₁, E, ← hs8]; nlinarith only [hs100, pow_pos hs_pos 7, show s ^ 8 = s ^ 7 * s by ring]
  have hE₁_le : E₁ ≤ E := by simp only [E₁, E]; linarith only [pow_pos hs_pos 7]
  have hlam_pos : 0 < lam := div_pos Real.pi_pos (Real.sqrt_pos.mpr (by positivity))
  have hlam_sq : lam ^ 2 = Real.pi ^ 2 / (12 * E₁) := by
    simp only [lam, div_pow, Real.sq_sqrt (by positivity : 0 ≤ 12 * E₁)]
  have hlam_inv_sq : Real.pi ^ 2 / (12 * lam ^ 2) = E₁ := by
    rw [hlam_sq]; field_simp [ne_of_gt Real.pi_pos, ne_of_gt hE₁_pos]
  have hlam_lo : 1 / (2 * s ^ 4) ≤ lam := by
    have hsq : Real.sqrt (12 * E₁) ≤ 4 * s ^ 4 := by
      rw [Real.sqrt_le_iff]
      exact ⟨by positivity, by rw [show (4 * s ^ 4) ^ 2 = 16 * s ^ 8 by ring, hs8]; linarith only [hE₁_le, hE_pos]⟩
    calc 1 / (2 * s ^ 4) ≤ Real.pi / (4 * s ^ 4) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith only [hpi, pow_pos hs_pos 4]
      _ ≤ Real.pi / Real.sqrt (12 * E₁) :=
          div_le_div_of_nonneg_left (le_of_lt Real.pi_pos) (Real.sqrt_pos.mpr (by positivity)) hsq
  have hlam_hi : lam ≤ 2 / s ^ 4 := by
    have hsq : 2 * s ^ 4 ≤ Real.sqrt (12 * E₁) := by
      rw [Real.le_sqrt (by positivity) (by positivity)]
      rw [show (2 * s ^ 4) ^ 2 = 4 * s ^ 8 by ring, hs8]; linarith only [hE₁_ge, hE_pos]
    calc Real.pi / Real.sqrt (12 * E₁) ≤ Real.pi / (2 * s ^ 4) :=
          div_le_div_of_nonneg_left (le_of_lt Real.pi_pos) (by positivity) hsq
      _ ≤ 2 / s ^ 4 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith only [hpi4, pow_pos hs_pos 4]
  have hlam1 : lam ≤ 1 := hlam_hi.trans (by
    rw [div_le_one (pow_pos hs_pos 4)]
    have hs2 : 100 ≤ s ^ 2 := by nlinarith only [hs100]
    nlinarith only [hs2, show s ^ 4 = s ^ 2 * s ^ 2 by ring])
  have hlamM : s ^ 4 ≤ lam * (M : ℝ) := by
    have hM2 : (M : ℝ) = 2 * E := by simp only [E]; ring
    rw [hM2, ← hs8]
    have hm := mul_le_mul_of_nonneg_right hlam_lo (by positivity : 0 ≤ 2 * s ^ 8)
    have hsimp : 1 / (2 * s ^ 4) * (2 * s ^ 8) = s ^ 4 := by field_simp [ne_of_gt (pow_pos hs_pos 4)]
    linarith only [hm, hsimp]
  have hexp_tail : Real.exp (-(lam * (M : ℝ))) ≤ 2 / s ^ 4 := by
    have h2 : s ^ 4 / 2 ≤ Real.exp (lam * (M : ℝ)) := by
      have h1 := Real.add_one_le_exp (lam * (M : ℝ))
      have hp := pow_pos hs_pos 4
      linarith only [hlamM, h1, hp]
    rw [Real.exp_neg]
    calc (Real.exp (lam * (M : ℝ)))⁻¹ ≤ (s ^ 4 / 2)⁻¹ := inv_anti₀ (by positivity) h2
      _ = 2 / s ^ 4 := by field_simp [ne_of_gt (pow_pos hs_pos 4)]
  let δ : ℝ := lam / (2 * s ^ 2)
  have hδ_pos : 0 < δ := by positivity
  have hδ_lt : δ < lam / 2 := by
    simp only [δ]; rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    have hs2 : 1 < s ^ 2 := by nlinarith only [hs100]
    nlinarith only [hs2, hlam_pos]
  have hδl : δ < lam := lt_trans hδ_lt (by linarith only [hlam_pos])
  let logZf (a : ℝ) : ℝ := ∑ i ∈ Finset.range M, Real.log (1 + Real.exp (-(a * ((i : ℝ) + 1 / 2))))
  obtain ⟨hμ_lo_raw, hμ_hi_raw⟩ := bernoulli_mean_bounds hlam_pos M hδ_pos hδl
  have hZ_lam_lo := sum_log_one_add_exp_ge hlam_pos M
  have hZ_plus_hi := sum_log_one_add_exp_le (by linarith only [hlam_pos, hδ_pos] : 0 < lam + δ) M
  have hZ_minus_hi := sum_log_one_add_exp_le (by linarith only [hδl] : 0 < lam - δ) M
  have hZ_err : (1 / lam) * Real.exp (-(lam * (M : ℝ))) + Real.log 2 ≤ 5 := by
    have h1 : (1 / lam) * Real.exp (-(lam * (M : ℝ))) ≤ (2 * s ^ 4) * (2 / s ^ 4) := by
      have hinv : 1 / lam ≤ 2 * s ^ 4 := by
        rw [div_le_iff₀ hlam_pos]
        have hm := mul_le_mul_of_nonneg_left hlam_lo (by positivity : 0 ≤ 2 * s ^ 4)
        field_simp [ne_of_gt (pow_pos hs_pos 4)] at hm
        linarith only [hm]
      exact mul_le_mul hinv hexp_tail (le_of_lt (Real.exp_pos _)) (by positivity)
    have hsimp : (2 * s ^ 4) * (2 / s ^ 4) = 4 := by field_simp [ne_of_gt (pow_pos hs_pos 4)]; ring
    have hlog2 : Real.log 2 ≤ 1 := by linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith only [h1, hsimp, hlog2]
  have hlogZ_lo : Real.pi ^ 2 / (12 * lam) - 5 ≤ logZ := by linarith only [hZ_lam_lo, hZ_err]
  have h5d : 5 / δ ≤ 20 * s ^ 6 := by
    rw [div_le_iff₀ hδ_pos]
    have ha : (20 * s ^ 6) * δ = 10 * s ^ 4 * lam := by
      simp only [δ]; field_simp [ne_of_gt (pow_pos hs_pos 2)]; ring
    have hb : 10 * s ^ 4 * (1 / (2 * s ^ 4)) = 5 := by field_simp [ne_of_gt (pow_pos hs_pos 4)]; ring
    have hc := mul_le_mul_of_nonneg_left hlam_lo (by positivity : 0 ≤ 10 * s ^ 4)
    linarith only [ha, hb, hc]
  have hE1_s2 : E₁ / s ^ 2 ≤ s ^ 6 := by
    rw [div_le_iff₀ (pow_pos hs_pos 2)]
    rw [show s ^ 6 * s ^ 2 = s ^ 8 by ring, hs8]; exact hE₁_le
  have h67 : 21 * s ^ 6 ≤ s ^ 7 / 2 := by
    nlinarith only [hs100, pow_pos hs_pos 6, show s ^ 7 = s ^ 6 * s by ring]
  have hμ_hi : μ ≤ E₁ + s ^ 7 / 2 := by
    have hnum : logZf (lam - δ) - logZf lam ≤
        Real.pi ^ 2 / (12 * (lam - δ)) - Real.pi ^ 2 / (12 * lam) + 5 := by
      linarith only [hZ_minus_hi, hlogZ_lo]
    have halg : (Real.pi ^ 2 / (12 * (lam - δ)) - Real.pi ^ 2 / (12 * lam)) / δ =
        E₁ * (lam / (lam - δ)) := by
      rw [← hlam_inv_sq]
      have hne1 : lam - δ ≠ 0 := by linarith only [hδl]
      field_simp [ne_of_gt hlam_pos, ne_of_gt hδ_pos, hne1]; ring
    have hratio : lam / (lam - δ) ≤ 1 + 1 / s ^ 2 := by
      rw [div_le_iff₀ (by linarith only [hδl] : 0 < lam - δ)]
      have h1 : δ * (1 + 1 / s ^ 2) = lam / (2 * s ^ 2) + lam / (2 * s ^ 4) := by simp only [δ]; ring
      have h2 : lam / (2 * s ^ 4) ≤ lam / (2 * s ^ 2) :=
        div_le_div_of_nonneg_left (le_of_lt hlam_pos) (by positivity)
          (by have hs2 : 1 ≤ s ^ 2 := by nlinarith only [hs100]
              nlinarith only [hs2, pow_pos hs_pos 2, show s ^ 4 = s ^ 2 * s ^ 2 by ring])
      have h3 : lam * (1 + 1 / s ^ 2) - lam = lam / s ^ 2 := by ring
      have h4 : (1 + 1 / s ^ 2) * (lam - δ) = lam * (1 + 1 / s ^ 2) - δ * (1 + 1 / s ^ 2) := by ring
      have h5 : lam / (2 * s ^ 2) + lam / (2 * s ^ 2) = lam / s ^ 2 := by ring
      linarith only [h1, h2, h3, h4, h5]
    have hd := div_le_div_of_nonneg_right hnum (le_of_lt hδ_pos)
    rw [add_div, halg] at hd
    have hmul : E₁ * (lam / (lam - δ)) ≤ E₁ * (1 + 1 / s ^ 2) :=
      mul_le_mul_of_nonneg_left hratio (le_of_lt hE₁_pos)
    have hrew : E₁ * (1 + 1 / s ^ 2) = E₁ + E₁ / s ^ 2 := by ring
    linarith only [hμ_hi_raw, hd, hmul, h5d, hE1_s2, hrew, h67]
  have hμ_lo : E₁ - s ^ 7 / 2 ≤ μ := by
    have hnum : Real.pi ^ 2 / (12 * lam) - Real.pi ^ 2 / (12 * (lam + δ)) - 5 ≤
        logZf lam - logZf (lam + δ) := by
      linarith only [hZ_plus_hi, hlogZ_lo]
    have halg : (Real.pi ^ 2 / (12 * lam) - Real.pi ^ 2 / (12 * (lam + δ))) / δ =
        E₁ * (lam / (lam + δ)) := by
      rw [← hlam_inv_sq]
      have hne1 : lam + δ ≠ 0 := by linarith only [hlam_pos, hδ_pos]
      field_simp [ne_of_gt hlam_pos, ne_of_gt hδ_pos, hne1]; ring
    have hratio : 1 - 1 / s ^ 2 ≤ lam / (lam + δ) := by
      rw [le_div_iff₀ (by linarith only [hlam_pos, hδ_pos] : 0 < lam + δ)]
      have h1 : (1 - 1 / s ^ 2) * (lam + δ) = lam + δ - lam / s ^ 2 - δ / s ^ 2 := by ring
      have h2 : δ ≤ lam / s ^ 2 := by
        simp only [δ]; exact div_le_div_of_nonneg_left (le_of_lt hlam_pos) (by positivity)
          (by nlinarith only [pow_pos hs_pos 2])
      have h3 : 0 ≤ δ / s ^ 2 := by positivity
      linarith only [h1, h2, h3]
    have hd := div_le_div_of_nonneg_right hnum (le_of_lt hδ_pos)
    rw [sub_div, halg] at hd
    have hmul : E₁ * (1 - 1 / s ^ 2) ≤ E₁ * (lam / (lam + δ)) :=
      mul_le_mul_of_nonneg_left hratio (le_of_lt hE₁_pos)
    have hrew : E₁ * (1 - 1 / s ^ 2) = E₁ - E₁ / s ^ 2 := by ring
    linarith only [hμ_lo_raw, hd, hmul, h5d, hE1_s2, hrew, h67]
  exact ⟨⟨hE₁_pos, hE₁_le⟩, ⟨hlam_pos, hlam_lo, hlam_hi, hlam1⟩, hlogZ_lo, ⟨hμ_lo, hμ_hi⟩⟩

/-- Asymptotic lower bound (Lemma 3.3(3)): for every `ε > 0`, eventually some `m ≤ M` satisfies
`(c_0 - ε) √(M/2) ≤ ln(dim V_{m/2})`. -/
private lemma log_strictPartDim_ge_asymptotic (ε : ℝ) (hε : 0 < ε) :
    ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
      ∃ m : ℕ, m ≤ M ∧
        (lambdaConst - ε) * Real.sqrt ((M : ℝ) / 2) ≤ Real.log (strictPartDim m : ℝ) := by
  let S₀ : ℝ := max 100 (100 / ε)
  have hS0_pos : 0 < S₀ := by positivity
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt (2 * S₀ ^ 8 + 10)
  refine ⟨M₀, fun M hM => ?_⟩
  let E : ℝ := (M : ℝ) / 2
  have hE_gt : S₀ ^ 8 < E := by
    have hM' : 2 * S₀ ^ 8 + 10 < (M : ℝ) := lt_of_lt_of_le hM₀ (by exact_mod_cast hM)
    simp only [E]; linarith only [hM']
  have hE_pos : 0 < E := lt_trans (pow_pos hS0_pos 8) hE_gt
  let s : ℝ := Real.sqrt (Real.sqrt (Real.sqrt E))
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hE_pos))
  have hs8 : s ^ 8 = E := by
    have h1 : s ^ 2 = Real.sqrt (Real.sqrt E) := Real.sq_sqrt (Real.sqrt_nonneg _)
    have h2 : (s ^ 2) ^ 2 = Real.sqrt E := by rw [h1, Real.sq_sqrt (Real.sqrt_nonneg _)]
    have h3 : ((s ^ 2) ^ 2) ^ 2 = E := by rw [h2, Real.sq_sqrt (le_of_lt hE_pos)]
    linarith only [h3, show ((s ^ 2) ^ 2) ^ 2 = s ^ 8 by ring]
  have hs4 : s ^ 4 = Real.sqrt E := by
    have h1 : s ^ 2 = Real.sqrt (Real.sqrt E) := Real.sq_sqrt (Real.sqrt_nonneg _)
    have h2 : (s ^ 2) ^ 2 = Real.sqrt E := by rw [h1, Real.sq_sqrt (Real.sqrt_nonneg _)]
    linarith only [h2, show (s ^ 2) ^ 2 = s ^ 4 by ring]
  have hs_gt : S₀ < s := by
    by_contra hle
    push Not at hle
    have : s ^ 8 ≤ S₀ ^ 8 := pow_le_pow_left₀ (le_of_lt hs_pos) hle 8
    linarith only [this, hs8, hE_gt]
  have hs100 : 100 < s := lt_of_le_of_lt (le_max_left _ _) hs_gt
  have hs_eps : 100 / ε < s := lt_of_le_of_lt (le_max_right _ _) hs_gt
  let E₁ : ℝ := E - s ^ 7
  let lam : ℝ := Real.pi / Real.sqrt (12 * E₁)
  let logZ : ℝ := ∑ i ∈ Finset.range M, Real.log (1 + Real.exp (-(lam * ((i : ℝ) + 1 / 2))))
  let μ : ℝ := ∑ i ∈ Finset.range M, ((i : ℝ) + 1 / 2) / (1 + Real.exp (lam * ((i : ℝ) + 1 / 2)))
  obtain ⟨⟨hE₁_pos, hE₁_le⟩, ⟨hlam_pos, hlam_lo, hlam_hi, hlam1⟩, hlogZ_lo, ⟨hμ_lo, hμ_hi⟩⟩ :=
    log_strictPartDim_mean_and_Z M hs100 hs8
  change 0 < E₁ at hE₁_pos
  change E₁ ≤ E at hE₁_le
  change 0 < lam at hlam_pos
  change 1 / (2 * s ^ 4) ≤ lam at hlam_lo
  change lam ≤ 2 / s ^ 4 at hlam_hi
  change lam ≤ 1 at hlam1
  change Real.pi ^ 2 / (12 * lam) - 5 ≤ logZ at hlogZ_lo
  change E₁ - s ^ 7 / 2 ≤ μ at hμ_lo
  change μ ≤ E₁ + s ^ 7 / 2 at hμ_hi
  -- Now run Bernoulli sampling on `Fin M → Bool` with `p_i = 1 / (1 + exp(lam * (i + 1/2)))` and `w_i = i + 1/2`!
  let p : Fin M → ℝ := fun i => 1 / (1 + Real.exp (lam * ((i.1 : ℝ) + 1 / 2)))
  let w : Fin M → ℝ := fun i => (i.1 : ℝ) + 1 / 2
  have hp0 : ∀ i, 0 ≤ p i := fun i => by simp only [p]; positivity
  have hp1 : ∀ i, p i ≤ 1 := fun i => by
    simp only [p]; rw [div_le_one (by positivity)]; linarith [Real.exp_pos (lam * ((i.1 : ℝ) + 1 / 2))]
  let t : ℝ := s ^ 7 / 2
  have ht_pos : 0 < t := by positivity
  obtain ⟨_, _, hcheb⟩ := bernoulli_chebyshev M p w hp0 hp1 ht_pos
  have hμ_eq : (∑ i : Fin M, p i * w i) = μ := by
    rw [Fin.sum_univ_eq_sum_range (fun i => (1 / (1 + Real.exp (lam * ((i : ℝ) + 1 / 2)))) * ((i : ℝ) + 1 / 2))]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hV_le : (∑ i : Fin M, p i * (1 - p i) * w i ^ 2) ≤ 25 / lam ^ 3 := by
    have hrew : (∑ i : Fin M, p i * (1 - p i) * w i ^ 2) =
        ∑ i ∈ Finset.range M, ((i : ℝ) + 1 / 2) ^ 2 *
          (1 / (1 + Real.exp (lam * ((i : ℝ) + 1 / 2)))) *
          (1 - 1 / (1 + Real.exp (lam * ((i : ℝ) + 1 / 2)))) := by
      rw [Fin.sum_univ_eq_sum_range (fun i =>
        (1 / (1 + Real.exp (lam * ((i : ℝ) + 1 / 2)))) *
          (1 - 1 / (1 + Real.exp (lam * ((i : ℝ) + 1 / 2)))) * ((i : ℝ) + 1 / 2) ^ 2)]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hrew]
    exact bernoulli_var_le_25 hlam_pos hlam1 M
  have hVt2 : (∑ i : Fin M, p i * (1 - p i) * w i ^ 2) / t ^ 2 ≤ 1 / 2 := by
    have hlam3 : 1 / (8 * s ^ 12) ≤ lam ^ 3 := by
      have := pow_le_pow_left₀ (by positivity) hlam_lo 3
      calc 1 / (8 * s ^ 12) = (1 / (2 * s ^ 4)) ^ 3 := by ring
        _ ≤ lam ^ 3 := this
    have h25 : 25 / lam ^ 3 ≤ 200 * s ^ 12 := by
      rw [div_le_iff₀ (pow_pos hlam_pos 3)]
      have := mul_le_mul_of_nonneg_left hlam3 (by positivity : 0 ≤ 200 * s ^ 12)
      have hsimp : 200 * s ^ 12 * (1 / (8 * s ^ 12)) = 25 := by
        field_simp [ne_of_gt (pow_pos hs_pos 12)]; ring
      linarith
    have ht2 : t ^ 2 = s ^ 14 / 4 := by simp only [t]; ring
    rw [div_le_iff₀ (sq_pos_of_pos ht_pos), ht2]
    have h200 : 200 * s ^ 12 ≤ (1 / 2) * (s ^ 14 / 4) := by
      have hs2 : 1600 ≤ s ^ 2 := by nlinarith only [hs100]
      nlinarith only [hs2, pow_pos hs_pos 12, show s ^ 14 = s ^ 12 * s ^ 2 by ring]
    linarith only [hV_le, h25, h200]
  have hgood_mass : (1 / 2 : ℝ) ≤
      ∑ b ∈ Finset.univ.filter (fun b : Fin M → Bool =>
        |∑ i : Fin M, (if b i then w i else 0) - μ| ≤ t),
        ∏ i : Fin M, if b i then p i else 1 - p i := by
    rw [hμ_eq] at hcheb; linarith
  -- Every good `b` defines a subset `I(b) ⊆ Finset.range M` with doubled energy `m(b) ∈ [0, M]`
  -- and probability `∏ p_i / Z ≤ exp(-lam * (E - 2 s^7) - logZ(lam))`!
  let Z : ℝ := ∏ i ∈ Finset.range M, (1 + Real.exp (-(lam * ((i : ℝ) + 1 / 2))))
  have hZ_pos : 0 < Z := Finset.prod_pos fun i _ => by positivity
  have hlogZ : Real.log Z = logZ := by
    simp only [Z, logZ, Real.log_prod (fun i _ => by positivity : ∀ i ∈ Finset.range M,
      (1 + Real.exp (-(lam * ((i : ℝ) + 1 / 2)))) ≠ 0)]
  have hprob_eq : ∀ b : Fin M → Bool,
      (∏ i : Fin M, if b i then p i else 1 - p i) =
        Real.exp (-(lam * (∑ i : Fin M, if b i then w i else 0))) / Z := by
    intro b
    have hfac : ∀ i : Fin M,
        (if b i then p i else 1 - p i) =
          (if b i then Real.exp (-(lam * w i)) else 1) / (1 + Real.exp (-(lam * w i))) := by
      intro i
      have hexp : 0 < Real.exp (lam * w i) := Real.exp_pos _
      simp only [p, w, Real.exp_neg]
      split_ifs <;> field_simp [ne_of_gt hexp] <;> ring
    simp_rw [hfac, Finset.prod_div_distrib]
    congr 1
    · rw [Finset.mul_sum, ← Finset.sum_neg_distrib, Real.exp_sum]
      refine Finset.prod_congr rfl fun i _ => ?_
      split_ifs <;> simp
    · exact Fin.prod_univ_eq_prod_range (fun i => 1 + Real.exp (-(lam * ((i : ℝ) + 1 / 2)))) M
  -- Every good `b` has `X(b) ∈ [E - 2 s^7, E]`!
  let Good : Finset (Fin M → Bool) :=
    Finset.univ.filter (fun b : Fin M → Bool => |∑ i : Fin M, (if b i then w i else 0) - μ| ≤ t)
  have hgood_range : ∀ b ∈ Good,
      E - 2 * s ^ 7 ≤ (∑ i : Fin M, if b i then w i else 0) ∧
      (∑ i : Fin M, if b i then w i else 0) ≤ E := by
    intro b hb
    have h1 := (abs_le.mp (Finset.mem_filter.mp hb).2)
    simp only [t, E₁] at h1 hμ_lo hμ_hi
    constructor <;> linarith only [h1.1, h1.2, hμ_lo, hμ_hi]
  let atomBound : ℝ := Real.exp (-(lam * (E - 2 * s ^ 7)) - logZ)
  have hatom_le : ∀ b ∈ Good,
      (∏ i : Fin M, if b i then p i else 1 - p i) ≤ atomBound := by
    intro b hb
    rw [hprob_eq b]
    have hX := (hgood_range b hb).1
    have hZ_eq : Z = Real.exp logZ := by rw [← hlogZ, Real.exp_log hZ_pos]
    rw [hZ_eq, ← Real.exp_sub]
    exact Real.exp_le_exp.mpr (by nlinarith only [hX, hlam_pos])
  have hcard_good : (1 / 2 : ℝ) ≤ (Good.card : ℝ) * atomBound := by
    calc (1 / 2 : ℝ) ≤ ∑ b ∈ Good, ∏ i : Fin M, if b i then p i else 1 - p i := hgood_mass
      _ ≤ ∑ _b ∈ Good, atomBound := Finset.sum_le_sum fun b hb => hatom_le b hb
      _ = (Good.card : ℝ) * atomBound := by rw [Finset.sum_const, nsmul_eq_mul]
  -- Map `Good` injectively into `Σ m : Fin (M + 1), StrictPart m`!
  let toPart (b : Fin M → Bool) : Finset ℕ := (Finset.univ.filter fun i : Fin M => b i).image Fin.val
  have hsum_part : ∀ b : Fin M → Bool,
      ((∑ j ∈ toPart b, (2 * j + 1) : ℕ) : ℝ) = 2 * (∑ i : Fin M, if b i then w i else 0) := by
    intro b
    simp only [toPart]
    rw [Finset.sum_image (fun x _ y _ h => Fin.ext h)]
    push_cast
    rw [← Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [w]; ring
  have htoPart_le : ∀ b ∈ Good, (∑ j ∈ toPart b, (2 * j + 1)) ≤ M := by
    intro b hb
    have h1 := (hgood_range b hb).2
    have h2 : ((∑ j ∈ toPart b, (2 * j + 1) : ℕ) : ℝ) ≤ (M : ℝ) := by
      rw [hsum_part b]; simp only [E] at h1; linarith
    exact_mod_cast h2
  have hcard_le_sum : Good.card ≤ ∑ m : Fin (M + 1), strictPartDim m.1 :=
    card_subset_le_sum_strictPartDim M Good htoPart_le
  -- Pigeonhole over `m : Fin (M + 1)`: some `m ≤ M` has `(M + 1) * strictPartDim m ≥ Good.card`!
  have hex_m : ∃ m : Fin (M + 1), Good.card ≤ (M + 1) * strictPartDim m.1 := by
    by_contra hall
    push Not at hall
    have hsum_lt : (∑ m : Fin (M + 1), (M + 1) * strictPartDim m.1) < (M + 1) * Good.card := by
      calc (∑ m : Fin (M + 1), (M + 1) * strictPartDim m.1)
          < ∑ _m : Fin (M + 1), Good.card :=
            Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun m _ => hall m
        _ = (M + 1) * Good.card := by simp
    rw [← Finset.mul_sum] at hsum_lt
    have : (M + 1) * Good.card ≤ (M + 1) * ∑ m : Fin (M + 1), strictPartDim m.1 :=
      Nat.mul_le_mul_left (M + 1) hcard_le_sum
    omega
  obtain ⟨m, hm⟩ := hex_m
  refine ⟨m.1, Nat.le_of_lt_succ m.2, ?_⟩
  have hatom_pos : 0 < atomBound := Real.exp_pos _
  have hdim_lower : (1 / (2 * ((M : ℝ) + 1))) * atomBound⁻¹ ≤ (strictPartDim m.1 : ℝ) := by
    have hM1_pos : (0 : ℝ) < (M : ℝ) + 1 := by positivity
    have h1 : (Good.card : ℝ) ≤ ((M : ℝ) + 1) * (strictPartDim m.1 : ℝ) := by exact_mod_cast hm
    have h2 : (1 / 2 : ℝ) * atomBound⁻¹ ≤ (Good.card : ℝ) := by
      have := mul_le_mul_of_nonneg_right hcard_good (le_of_lt (inv_pos.mpr hatom_pos))
      rwa [mul_assoc, mul_inv_cancel₀ (ne_of_gt hatom_pos), mul_one] at this
    calc (1 / (2 * ((M : ℝ) + 1))) * atomBound⁻¹
        = ((1 / 2 : ℝ) * atomBound⁻¹) / ((M : ℝ) + 1) := by field_simp [ne_of_gt hM1_pos]
      _ ≤ (Good.card : ℝ) / ((M : ℝ) + 1) := div_le_div_of_nonneg_right h2 (le_of_lt hM1_pos)
      _ ≤ (strictPartDim m.1 : ℝ) := (div_le_iff₀ hM1_pos).mpr (by linarith only [h1])
  have hdim_pos : (0 : ℝ) < (strictPartDim m.1 : ℝ) :=
    lt_of_lt_of_le (by positivity) hdim_lower
  have hlog_ge := Real.log_le_log (by positivity) hdim_lower
  rw [Real.log_mul (by positivity) (ne_of_gt (inv_pos.mpr hatom_pos)), Real.log_inv,
    show Real.log atomBound = -(lam * (E - 2 * s ^ 7)) - logZ from Real.log_exp _,
    Real.log_div one_ne_zero (by positivity), Real.log_one, zero_sub] at hlog_ge
  -- Lower bound `lam * (E - 2 s^7) + logZ - log(2(M+1))` against `(c_0 - ε) √E`!
  have hmain_id : lam * E₁ + Real.pi ^ 2 / (12 * lam) = lambdaConst * Real.sqrt E₁ := by
    have h1 : lam * E₁ = Real.pi / (2 * Real.sqrt 3) * Real.sqrt E₁ := by
      refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
      simp only [lam, mul_pow, div_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 12 * E₁),
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      rw [Real.sq_sqrt (le_of_lt hE₁_pos)]
      field_simp [ne_of_gt hE₁_pos]; ring
    have h2 : Real.pi ^ 2 / (12 * lam) = Real.pi / (2 * Real.sqrt 3) * Real.sqrt E₁ := by
      refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
      simp only [lam, mul_pow, div_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 12 * E₁),
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      rw [Real.sq_sqrt (le_of_lt hE₁_pos)]
      field_simp [ne_of_gt Real.pi_pos, ne_of_gt hE₁_pos]; ring
    rw [h1, h2]; unfold lambdaConst; ring
  have hsqrt_gap : Real.sqrt E - Real.sqrt E₁ ≤ s ^ 3 := by
    have hdiff : E - E₁ = s ^ 7 := by simp only [E₁]; ring
    have hprod : (Real.sqrt E - Real.sqrt E₁) * (Real.sqrt E + Real.sqrt E₁) = s ^ 7 := by
      rw [mul_comm, ← sq_sub_sq, Real.sq_sqrt (le_of_lt hE_pos), Real.sq_sqrt (le_of_lt hE₁_pos), hdiff]
    have hden : s ^ 4 ≤ Real.sqrt E + Real.sqrt E₁ := by
      rw [← hs4]; linarith only [Real.sqrt_nonneg E₁]
    have hpos_den : 0 < Real.sqrt E + Real.sqrt E₁ := lt_of_lt_of_le (pow_pos hs_pos 4) hden
    have hEq : Real.sqrt E - Real.sqrt E₁ = s ^ 7 / (Real.sqrt E + Real.sqrt E₁) :=
      eq_div_of_mul_eq (ne_of_gt hpos_den) hprod
    rw [hEq, div_le_iff₀ hpos_den]
    calc s ^ 7 = s ^ 3 * s ^ 4 := by ring
      _ ≤ s ^ 3 * (Real.sqrt E + Real.sqrt E₁) := mul_le_mul_of_nonneg_left hden (by positivity)
  have hlam_s7 : lam * s ^ 7 ≤ 2 * s ^ 3 := by
    have hm := mul_le_mul_of_nonneg_right hlam_hi (by positivity : 0 ≤ s ^ 7)
    have hsimp : 2 / s ^ 4 * s ^ 7 = 2 * s ^ 3 := by field_simp [ne_of_gt (pow_pos hs_pos 4)]
    linarith only [hm, hsimp]
  have hlogM : Real.log (2 * ((M : ℝ) + 1)) ≤ 9 * s := by
    have hM2 : 2 * ((M : ℝ) + 1) ≤ s ^ 9 := by
      have hM_eq : (M : ℝ) = 2 * s ^ 8 := by simp only [E] at *; linarith only [hs8]
      have hs8_ge : 1 ≤ s ^ 8 := one_le_pow₀ (by linarith only [hs100] : (1 : ℝ) ≤ s)
      nlinarith only [hs100, hM_eq, hs8_ge, show s ^ 9 = s ^ 8 * s by ring]
    have h1 : Real.log (2 * ((M : ℝ) + 1)) ≤ Real.log (s ^ 9) :=
      Real.log_le_log (by positivity) hM2
    rw [Real.log_pow] at h1
    norm_num at h1
    have hlogs : Real.log s ≤ s := by linarith only [Real.log_le_sub_one_of_pos hs_pos]
    linarith only [h1, hlogs]
  have hc0_le : lambdaConst ≤ 3 := lambdaConst_le_three
  have htotal_err : lambdaConst * (Real.sqrt E - Real.sqrt E₁) + lam * s ^ 7 + 5 + 9 * s ≤
      ε * Real.sqrt E := by
    have h1 : lambdaConst * (Real.sqrt E - Real.sqrt E₁) ≤ 3 * s ^ 3 :=
      mul_le_mul hc0_le hsqrt_gap (sub_nonneg.mpr (Real.sqrt_le_sqrt hE₁_le)) (by norm_num)
    have h2 : 3 * s ^ 3 + 2 * s ^ 3 + 5 + 9 * s ≤ 10 * s ^ 3 := by
      have hs2 : 100 ≤ s ^ 2 := by nlinarith only [hs100]
      nlinarith only [hs100, hs2, show s ^ 3 = s ^ 2 * s by ring]
    have h3 : 10 * s ^ 3 ≤ ε * s ^ 4 := by
      have hεs : 100 < ε * s := by
        have := (div_lt_iff₀ hε).mp hs_eps; linarith only [this]
      nlinarith only [hεs, pow_pos hs_pos 3, show s ^ 4 = s ^ 3 * s by ring]
    rw [hs4] at h3
    linarith only [h1, hlam_s7, h2, h3]
  have hrew_E : lam * (E - 2 * s ^ 7) = lam * E₁ - lam * s ^ 7 := by simp only [E₁]; ring
  linarith only [hlog_ge, hlogZ_lo, hmain_id, hlogM, htotal_err, hrew_E]

end SimpleOmega94.LambdaDim

open SimpleOmega94 SimpleOmega94.LambdaDim in
theorem solution :
    (∀ m : ℕ, Real.log (strictPartDim m : ℝ) ≤ lambdaConst * Real.sqrt ((m : ℝ) / 2)) ∧
    (∀ r m : ℕ, Real.log (strictPartPowDim r m : ℝ) ≤
      lambdaConst * Real.sqrt ((r : ℝ) * ((m : ℝ) / 2))) ∧
    (∀ ε : ℝ, 0 < ε → ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
      ∃ m : ℕ, m ≤ M ∧
        (lambdaConst - ε) * Real.sqrt ((M : ℝ) / 2) ≤ Real.log (strictPartDim m : ℝ)) :=
  ⟨log_strictPartDim_le, log_strictPartPowDim_le, log_strictPartDim_ge_asymptotic⟩
