-- Prove2me | solution 1 for ErlangA.Staffing.riordan_identity
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:56:43.80078+00:00
-- url     : https://prove2.me/submissions/5613d97f-1ca3-4b09-a8a2-b5d069acf8ea

import Mathlib
import Definitions.hex_44.hex_02.Def_KellyStochasticNetworks_Erlang
import Definitions.hex_21.hex_94.Def_DimCallCenters_Rationalized_delayFn
import Definitions.hex_48.hex_7a.Def_ErlangA_Staffing_Model
open Filter Topology DimCallCenters.Rationalized

open Filter Topology ErlangA.Abandonment

private lemma dep_pos {N : ℕ} (hN : 1 ≤ N) {μ θ : ℝ} (hm : 0 < μ) (ht : 0 < θ) (k : ℕ) :
    0 < deathRate N μ θ (k+1) := by
  have h : 0 < min (k+1) N := lt_min (by omega) (by omega)
  unfold deathRate
  positivity

private lemma wt_tail {N k : ℕ} {l μ θ : ℝ} (hk : N ≤ k) :
    weight N l μ θ k = (∏ j ∈ Finset.Icc (N+1) k, l / ((N : ℝ)*μ + ((j-N : ℕ) : ℝ)*θ)) *
      ((l/μ)^N / (N.factorial : ℝ)) := by
  rcases hk.eq_or_lt with h | h
  · subst k
    simp [weight, Finset.Icc_eq_empty_of_lt (Nat.lt_succ_self N)]
  · simp [weight, not_le.mpr h]

private lemma wt_step {N : ℕ} {l μ θ : ℝ} (hm : 0 < μ) (k : ℕ) :
    weight N l μ θ (k+1) = (l / deathRate N μ θ (k+1)) * weight N l μ θ k := by
  by_cases hk : k+1 ≤ N
  · have hk' : k ≤ N := by omega
    simp only [weight, if_pos hk, if_pos hk', deathRate, min_eq_left hk,
      Nat.sub_eq_zero_of_le hk, Nat.cast_zero, zero_mul, add_zero, Nat.factorial_succ,
      Nat.cast_mul, Nat.cast_succ, pow_succ]
    have hf : (k.factorial : ℝ) ≠ 0 := by positivity
    have hkpos : (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hm.ne', hf, hkpos] <;> ring
  · have h : N ≤ k := by omega
    rw [wt_tail (by omega : N ≤ k+1), wt_tail h, Finset.prod_Icc_succ_top (by omega : N+1 ≤ k+1)]
    simp only [deathRate, min_eq_right (by omega : N ≤ k+1)]
    ring

private lemma wt_pos {N : ℕ} (hN : 1 ≤ N) {l μ θ : ℝ}
    (hl : 0 < l) (hm : 0 < μ) (ht : 0 < θ) (k : ℕ) : 0 < weight N l μ θ k := by
  induction k with
  | zero => simp [weight]
  | succ k ih =>
    rw [wt_step hm k]
    exact mul_pos (div_pos hl (dep_pos hN hm ht k)) ih

private lemma wt_sum {N : ℕ} (hN : 1 ≤ N) {l μ θ : ℝ} (hl : 0 < l) (hm : 0 < μ) (ht : 0 < θ) :
    Summable (weight N l μ θ) := by
  obtain ⟨m, hm'⟩ := exists_nat_gt (2*l/θ)
  apply summable_of_ratio_norm_eventually_le (r := (1/2 : ℝ)) (by norm_num)
  apply eventually_atTop.2
  refine ⟨N+m, ?_⟩
  intro k hk
  have hcast : (m : ℝ) ≤ ((k+1-N : ℕ) : ℝ) := by exact_mod_cast (show m ≤ k+1-N by omega)
  have hbound : 2*l ≤ deathRate N μ θ (k+1) := by
    have hmθ := (div_lt_iff₀ ht).mp hm'
    unfold deathRate
    nlinarith [mul_nonneg (Nat.cast_nonneg (min (k+1) N) : (0:ℝ) ≤ _) hm.le,
      mul_le_mul_of_nonneg_right hcast ht.le]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (wt_pos hN hl hm ht (k+1)),
    abs_of_pos (wt_pos hN hl hm ht k), wt_step hm k]
  apply mul_le_mul_of_nonneg_right _ (wt_pos hN hl hm ht k).le
  apply (div_le_iff₀ (dep_pos hN hm ht k)).2
  linarith

open ErlangA.Staffing

private lemma finiteQueueIdentities (N : ℕ) (lam μ θ : ℝ) (hN : 1 ≤ N) (hl : 0 < lam) (hm : 0 < μ) (ht : 0 < θ) :
    let W := probWait N lam μ θ
    let B := probBlock N lam μ
    let y := stationaryDist N lam μ θ N
    0 < W ∧ W < 1 ∧ 0 < B ∧ 0 < y ∧ B * (1-W) = y * (1-B) ∧
      probAbandon N lam μ θ = W - ((N : ℝ)*μ/lam) * (W-y) := by
  let π := stationaryDist N lam μ θ
  let w := weight N lam μ θ
  let Z := ∑' k, w k
  let a (k : ℕ) := (lam/μ)^k / (k.factorial : ℝ)
  let C := ∑ k ∈ Finset.range N, a k
  let W := probWait N lam μ θ
  have hw : Summable w := wt_sum hN hl hm ht
  have hwpos (k : ℕ) : 0 < w k := wt_pos hN hl hm ht k
  have hZ : 0 < Z := hw.tsum_pos (fun k => (hwpos k).le) 0 (hwpos 0)
  have hp (k : ℕ) : 0 < π k := div_pos (hwpos k) hZ
  have hs : HasSum π 1 := by
    have h : HasSum π (Z/Z) := hw.hasSum.div_const Z
    rwa [div_self hZ.ne'] at h
  let tail (n : ℕ) := π (N+n)
  have htail : Summable tail := by
    simpa only [tail, Nat.add_comm] using (summable_nat_add_iff (f := π) N).2 hs.summable
  have htailW : HasSum tail W := by
    change HasSum tail (∑' n, tail n)
    exact htail.hasSum
  have hW : 0 < W := htail.tsum_pos (fun n => (hp _).le) 0 (hp _)
  have hC : 0 < C := by
    apply Finset.sum_pos (fun j _ => ?_) ⟨0, Finset.mem_range.mpr (by omega)⟩
    dsimp [a]; positivity
  have ha : 0 < a N := by dsimp [a]; positivity
  have low (k : ℕ) (hk : k ≤ N) : π k = a k / Z := by simp [π, stationaryDist, weight, hk, a, Z, w]
  have hprefix : ∑ j ∈ Finset.range N, π j = C / Z := by
    rw [show C / Z = ∑ j ∈ Finset.range N, a j/Z by simp only [C, Finset.sum_div]]
    exact Finset.sum_congr rfl fun j hj => low j (Nat.le_of_lt (Finset.mem_range.mp hj))
  have hwhole := (hasSum_nat_add_iff (f := π) N).mp (show HasSum (fun n => π (n+N)) W by simpa only [tail, Nat.add_comm] using htailW)
  have hnorm := hs.unique hwhole
  rw [hprefix] at hnorm
  have hrem : 1-W = C/Z := by linarith
  have hB : probBlock N lam μ = a N / (C+a N) := by simp [probBlock, KellyStochasticNetworks.erlang, Finset.sum_range_succ, a, C]
  have hy : π N = a N / Z := low N le_rfl
  have hBpos := div_pos ha (add_pos hC ha)
  have hpositive : 0 < probBlock N lam μ := by rw [hB]; exact hBpos
  refine ⟨hW, by linarith [div_pos hC hZ], hpositive, hp N, ?_, ?_⟩
  · change probBlock N lam μ * (1-W) = π N * (1-probBlock N lam μ)
    rw [hrem, hB, hy]
    field_simp [(add_pos hC ha).ne', hZ.ne'] <;> ring
  · have hshift : HasSum (fun n => tail (n+1)) (W-π N) := by
      apply (hasSum_nat_add_iff (f := tail) 1).2
      simpa [tail] using htailW
    have comb := htailW.sub (hshift.mul_left ((N:ℝ)*μ/lam))
    change (∑' n : ℕ, π (N+n) * (((n:ℝ)+1)*θ / ((N:ℝ)*μ + ((n:ℝ)+1)*θ))) = W - ((N:ℝ)*μ/lam) * (W-π N)
    rw [← comb.tsum_eq]
    apply tsum_congr
    intro n
    have hr : deathRate N μ θ (N+n+1) = (N:ℝ)*μ + ((n:ℝ)+1)*θ := by
      simp [deathRate, min_eq_right (by omega : N ≤ N+n+1), show N+n+1-N = n+1 by omega]
    have step : π (N+n+1) = (lam / ((N:ℝ)*μ + ((n:ℝ)+1)*θ)) * π (N+n) := by
      change weight N lam μ θ (N+n+1) / Z = lam / ((N:ℝ)*μ + ((n:ℝ)+1)*θ) * (weight N lam μ θ (N+n) / Z)
      rw [wt_step hm (N+n), hr]; ring
    change _ = π (N+n) - ((N:ℝ)*μ/lam) * π (N+(n+1))
    rw [← Nat.add_assoc, step]
    have hd : 0 < (N:ℝ)*μ + ((n:ℝ)+1)*θ := by positivity
    field_simp [hl.ne', hd.ne'] <;> ring

open MeasureTheory ErlangA.Staffing in
private lemma gamma_step {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    a * lowerGamma a x = x ^ a * Real.exp (-x) + lowerGamma (a + 1) x := by
  have hcont : Continuous (fun t : ℝ => t ^ a * Real.exp (-t)) :=
    (Real.continuous_rpow_const ha.le).mul continuous_neg.rexp
  have hlo : IntervalIntegrable
      (fun t : ℝ => t ^ (a - 1) * Real.exp (-t)) volume 0 x :=
    (intervalIntegral.intervalIntegrable_rpow' (r := a - 1) (by linarith)).mul_continuousOn
      continuous_neg.rexp.continuousOn
  have hhi := hcont.intervalIntegrable (μ := volume) 0 x
  have hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) x,
      HasDerivAt (fun u : ℝ => u ^ a * Real.exp (-u))
        (a * (t ^ (a - 1) * Real.exp (-t)) - t ^ a * Real.exp (-t)) t := by
    intro t ht
    have hp := Real.hasDerivAt_rpow_const (p := a) (Or.inl ht.1.ne')
    have he : HasDerivAt (fun u : ℝ => Real.exp (-u)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_neg t).exp
    simpa only [Pi.mul_def, sub_eq_add_neg, mul_neg, mul_assoc] using hp.mul he
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.le
    hcont.continuousOn hderiv ((hlo.const_mul a).sub hhi)
  apply sub_eq_iff_eq_add.mp
  simpa only [lowerGamma, add_sub_cancel_right,
    intervalIntegral.integral_sub (hlo.const_mul a) hhi,
    intervalIntegral.integral_const_mul, Real.zero_rpow ha.ne', zero_mul, sub_zero] using h

namespace ErlangA.Staffing

private lemma lowerGamma_bounds {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    0 ≤ lowerGamma a x ∧ lowerGamma a x ≤ x ^ a / a := by
  have hr : -1 < a - 1 := by linarith
  have hpow := intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := x) hr
  unfold lowerGamma
  constructor
  · apply intervalIntegral.integral_nonneg hx.le
    intro t ht
    exact mul_nonneg (Real.rpow_nonneg ht.1 _) (Real.exp_pos _).le
  · calc
      (∫ t in (0 : ℝ)..x, t ^ (a - 1) * Real.exp (-t))
          ≤ ∫ t in (0 : ℝ)..x, t ^ (a - 1) := by
            apply intervalIntegral.integral_mono_on hx.le
              (hpow.mul_continuousOn continuousOn_id.neg.rexp) hpow
            intro t ht
            exact mul_le_of_le_one_right (Real.rpow_nonneg ht.1 _)
              (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht.1))
      _ = x ^ a / a := by
        rw [integral_rpow (Or.inl hr), sub_add_cancel, Real.zero_rpow ha.ne', sub_zero]

end ErlangA.Staffing

private lemma gamma_tail_sum {a x : ℝ} (ha : 0 < a) (hx : 0 < x)
    (q : ℕ → ℝ) (hq : Summable q) (hpos : ∀ n, 0 ≤ q n)
    (hrec : ∀ n : ℕ, q (n+1) = q n * (x / (a + n + 1))) :
    q 0 * (a * lowerGamma a x / x ^ a) = (∑' n, q n) * Real.exp (-x) := by
  let F (b : ℝ) := b * lowerGamma b x / x ^ b
  have bound {b : ℝ} (hb : 0 < b) : 0 ≤ F b ∧ F b ≤ 1 := by
    obtain ⟨h₁,h₂⟩ := lowerGamma_bounds hb hx
    have hp := Real.rpow_pos_of_pos hx b
    refine ⟨div_nonneg (mul_nonneg hb.le h₁) hp.le, (div_le_one hp).2 ?_⟩
    simpa only [mul_comm b] using (le_div_iff₀ hb).mp h₂
  have step {b : ℝ} (hb : 0 < b) : F b = Real.exp (-x) + x/(b+1) * F (b+1) := by
    have hp := Real.rpow_pos_of_pos hx b
    have hb' : 0 < b+1 := by linarith
    dsimp only [F]
    rw [gamma_step hb hx, Real.rpow_add_one hx.ne' b]
    field_simp [hp.ne', hb'.ne', hx.ne'] <;> ring
  let R (n : ℕ) := q n * F (a + n)
  have hR (n : ℕ) : R n = q n * Real.exp (-x) + R (n+1) := by
    have hb : 0 < a + (n:ℝ) := by positivity
    simp only [R, Nat.cast_succ, ← add_assoc, hrec n]
    rw [step hb]
    ring
  have hpartial (n : ℕ) : (∑ k ∈ Finset.range n, q k) * Real.exp (-x) + R n = R 0 := by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, add_mul]; linarith only [ih, hR n]
  have hlim : Tendsto R atTop (𝓝 0) := by
    apply squeeze_zero (g := q) _ _ hq.tendsto_atTop_zero
    · intro n
      exact mul_nonneg (hpos n) (bound (b := a + n) (by positivity)).1
    · intro n
      exact mul_le_of_le_one_right (hpos n) (bound (b := a + n) (by positivity)).2
  have H := (hq.hasSum.tendsto_sum_nat.mul_const (Real.exp (-x))).add hlim
  change Tendsto (fun n => (∑ k ∈ Finset.range n, q k) * Real.exp (-x) + R n) atTop
    (𝓝 ((∑' n, q n) * Real.exp (-x) + 0)) at H
  simp only [hpartial, add_zero] at H
  simpa only [R, Nat.cast_zero, add_zero, F] using tendsto_nhds_unique tendsto_const_nhds H

theorem solution (N : ℕ) (lam μ θ : ℝ) (hN : 1 ≤ N) (hlam : 0 < lam) (hμ : 0 < μ)
    (hθ : 0 < θ) :
    ErlangA.Abandonment.probAbandon N lam μ θ =
      (1 - 1 / (lam / ((N : ℝ) * μ)) +
        (lam / θ) ^ ((N : ℝ) * μ / θ - 1) * Real.exp (-(lam / θ)) /
          lowerGamma ((N : ℝ) * μ / θ) (lam / θ)) * probWait N lam μ θ := by
  let s := (N:ℝ) * μ
  let a := s / θ
  let x := lam / θ
  let W := probWait N lam μ θ
  let q (n : ℕ) := stationaryDist N lam μ θ (N+n)
  let Z := ∑' k, weight N lam μ θ k
  have hs : 0 < s := mul_pos (by exact_mod_cast (show 0 < N by omega)) hμ
  have ha : 0 < a := div_pos hs hθ
  have hx : 0 < x := div_pos hlam hθ
  have hw := wt_sum hN hlam hμ hθ
  have hz : 0 < Z := hw.tsum_pos (fun k => (wt_pos hN hlam hμ hθ k).le) 0 (wt_pos hN hlam hμ hθ 0)
  have hq : Summable q := by
    simpa only [q, stationaryDist, Nat.add_comm] using
      (summable_nat_add_iff (f := fun k => weight N lam μ θ k / Z) N).2 (hw.div_const Z)
  have q_step (n : ℕ) : q (n+1) = q n * (x/(a+n+1)) := by
    have hr : deathRate N μ θ (N+n+1) = s + ((n:ℝ)+1)*θ := by
      simp [s, deathRate, min_eq_right (by omega : N ≤ N+n+1), show N+n+1-N = n+1 by omega]
    have hd : 0 < s + ((n:ℝ)+1)*θ := by positivity
    have hd' : 0 < a + (n:ℝ) + 1 := by positivity
    have eq : lam / (s + ((n:ℝ)+1)*θ) = x / (a + n + 1) := by
      apply (div_eq_div_iff hd.ne' hd'.ne').2
      dsimp only [a, x]
      field_simp [hθ.ne'] <;> ring
    change weight N lam μ θ (N+(n+1)) / Z = weight N lam μ θ (N+n) / Z * _
    rw [← Nat.add_assoc, wt_step hμ (N+n), hr, eq]
    ring
  have hnorm := gamma_tail_sum ha hx q hq (fun n => (div_pos (wt_pos hN hlam hμ hθ _) hz).le) q_step
  change q 0 * (a * lowerGamma a x / x ^ a) = W * Real.exp (-x) at hnorm
  obtain ⟨hW, _, _, _, _, hAb⟩ := finiteQueueIdentities N lam μ θ hN hlam hμ hθ
  change probAbandon N lam μ θ = W - s/lam*(W - stationaryDist N lam μ θ N) at hAb
  have h0 : q 0 = stationaryDist N lam μ θ N := by simp [q]
  rw [← h0] at hAb
  have hp := Real.rpow_pos_of_pos hx a
  have hg : lowerGamma a x ≠ 0 := by
    intro h
    rw [h, mul_zero, zero_div, mul_zero] at hnorm
    exact (mul_pos hW (Real.exp_pos _)).ne' hnorm.symm
  have hh : q 0 * a * lowerGamma a x = W * Real.exp (-x) * x ^ a := by
    rw [← mul_div_assoc, div_eq_iff hp.ne'] at hnorm
    simpa only [mul_assoc] using hnorm
  have hsx : s / lam = a / x := by
    dsimp only [a, x]; field_simp [hθ.ne', hlam.ne'] <;> ring
  have corr : x ^ (a-1) * Real.exp (-x) / lowerGamma a x * W = s/lam * q 0 := by
    rw [Real.rpow_sub_one hx.ne', hsx]
    field_simp [hx.ne', hg] <;> linarith only [hh]
  change probAbandon N lam μ θ = (1 - 1/(lam/s) + x^(a-1)*Real.exp (-x)/lowerGamma a x)*W
  rw [add_mul, corr, hAb, one_div_div]
  ring

