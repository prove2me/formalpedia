-- Prove2me | solution 1 for CorreaThreshold.Nonadaptive.lemma_3
-- status  : ACCEPTED   (prove)
-- author  : @Helton
-- created : 2026-11-29T12:13:28.73413+00:00
-- url     : https://prove2.me/submissions/2e519fda-0d6e-4e1d-bf0f-755ca20a6708

import Definitions.hex_2e.hex_9e.Def_CorreaThreshold_Nonadaptive_Bernoulli

open CorreaThreshold.Nonadaptive Real Set Finset

noncomputable section

private def δ : ℝ := (exp 1 - 2) / 2

private theorem delta_bounds : (359 / 1000 : ℝ) < δ ∧ δ < 36 / 100 := by
  unfold δ
  constructor <;> linarith [exp_one_gt_d9, exp_one_lt_d9]

private def g (n : ℕ) (x : ℝ) : ℝ :=
  (∑ i ∈ range (n + 1), (1 - x) ^ i) / ((n : ℝ) + 1)

private def F (n : ℕ) (x : ℝ) : ℝ :=
  (1 - δ * x) * g n x - (exp 1 - 1) / 2 * (1 - δ * x) +
    (exp 1 - 1) * δ / exp 1 * n * x

private theorem geom_identity (n : ℕ) (x : ℝ) :
    g n x * x = (1 - (1 - x) ^ (n + 1)) / ((n : ℝ) + 1) := by
  unfold g
  rw [div_mul_eq_mul_div]
  congr 1
  simpa only [sub_sub_cancel] using geom_sum_mul_neg (1 - x) (n + 1)

private theorem convex_F (n : ℕ) : ConvexOn ℝ (Icc 0 1) (F n) := by
  have hpow (i : ℕ) : ConvexOn ℝ (Icc 0 1) (fun x : ℝ => (1 - x) ^ i) := by
    refine ⟨convex_Icc _ _, ?_⟩
    intro x hx y hy a b ha hb hab
    have h := (convexOn_pow (𝕜 := ℝ) i).2 (show 1 - x ∈ Ici (0 : ℝ) by
      exact sub_nonneg.mpr hx.2) (show 1 - y ∈ Ici (0 : ℝ) by
      exact sub_nonneg.mpr hy.2) ha hb hab
    simp only [smul_eq_mul] at h ⊢
    convert h using 2
    linarith
  have hsum (k : ℕ) : ConvexOn ℝ (Icc 0 1) (fun x : ℝ => ∑ i ∈ range k,
      ((1 - δ) * (1 - x) ^ i + δ * (1 - x) ^ (i + 1))) := by
    induction k with
    | zero => simpa using (convexOn_const (c := (0 : ℝ)) (convex_Icc (0 : ℝ) 1))
    | succ k ih =>
      simp only [sum_range_succ]
      exact ih.add (((hpow k).smul (show 0 ≤ 1 - δ by linarith [delta_bounds.2])).add
        ((hpow (k + 1)).smul (show 0 ≤ δ by linarith [delta_bounds.1])))
  have hrewrite : F n = fun x : ℝ =>
      ((↑n + 1 : ℝ)⁻¹) * (∑ i ∈ range (n + 1),
        ((1 - δ) * (1 - x) ^ i + δ * (1 - x) ^ (i + 1))) +
      (((exp 1 - 1) / 2 * δ + (exp 1 - 1) * δ / exp 1 * n) * x - (exp 1 - 1) / 2) := by
    funext x
    unfold F g
    simp only [pow_succ, div_eq_mul_inv]
    rw [show (∑ i ∈ range (n + 1), ((1 - δ) * (1 - x) ^ i +
        δ * ((1 - x) ^ i * (1 - x)))) =
        (1 - δ * x) * (∑ i ∈ range (n + 1), (1 - x) ^ i) by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _ => by ring)]
    ring
  rw [hrewrite]
  have hlin : ConvexOn ℝ (Icc 0 1) (fun x : ℝ =>
      ((exp 1 - 1) / 2 * δ + (exp 1 - 1) * δ / exp 1 * n) * x - (exp 1 - 1) / 2) := by
    refine ⟨convex_Icc _ _, ?_⟩
    intro x hx y hy a b ha hb hab
    simp only [smul_eq_mul]
    nlinarith [congrArg (fun u : ℝ => u * ((exp 1 - 1) / 2)) hab]
  exact ((hsum (n + 1)).smul (show 0 ≤ ((↑n + 1 : ℝ)⁻¹) by positivity)).add hlin

private theorem log_bound {b : ℝ} (hb : 0 ≤ b) (hb1 : b < 1) :
    Real.log (1 - b) ≤ -b / (1 - b / 2) := by
  let f := fun x : ℝ => -x / (1 - x / 2) - Real.log (1 - x)
  have hd (x : ℝ) (hx : x ∈ Icc 0 b) :
      HasDerivAt f (x ^ 2 / ((2 - x) ^ 2 * (1 - x))) x := by
    have h1 : (1 - x) ≠ 0 := by linarith [hx.2]
    have h2 : (1 - x / 2) ≠ 0 := by linarith [hx.2]
    have hx' := hasDerivAt_id x
    have hh : HasDerivAt f _ x :=
      (hx'.neg.div ((hasDerivAt_const x (1 : ℝ)).sub (hx'.div_const 2)) h2).sub
      (((hasDerivAt_const x (1 : ℝ)).sub hx').log h1)
    convert hh using 1
    simp only [Pi.sub_apply, Pi.neg_apply, id_eq, zero_sub, neg_neg]
    have h3 : (2 - x) ≠ 0 := by linarith [hx.2]
    field_simp [h1, h2, h3] <;> ring
  have hm : MonotoneOn f (Icc 0 b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact fun x hx => (hd x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hh : x ∈ Icc 0 b := interior_subset hx
      rw [(hd x hh).deriv]
      have hx1 : x < 1 := hh.2.trans_lt hb1
      positivity
  have h := hm (left_mem_Icc.mpr hb) (right_mem_Icc.mpr hb) hb
  simpa [f] using h

private theorem geom_derivative (n : ℕ) {b : ℝ} (hb : 0 < b) :
    HasDerivAt (g n) (((((n : ℝ) + 1) * b + (1 - b)) * (1 - b) ^ n - 1) /
      (((n : ℝ) + 1) * b ^ 2)) b := by
  have hlin := (hasDerivAt_const b (1 : ℝ)).sub (hasDerivAt_id b)
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  let f := fun x : ℝ => (1 - (1 - x) ^ (n + 1)) / ((n : ℝ) + 1) / x
  have hd : HasDerivAt f _ b :=
    (((hasDerivAt_const b (1 : ℝ)).sub (hlin.pow (n + 1))).div_const ((n : ℝ) + 1)).div
      (hasDerivAt_id b) hb.ne'
  have hd' : HasDerivAt f
      (((((n : ℝ) + 1) * b + (1 - b)) * (1 - b) ^ n - 1) /
        (((n : ℝ) + 1) * b ^ 2)) b := by
    convert hd using 1
    simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, Pi.sub_apply, Pi.pow_apply,
      id_eq, zero_sub] <;>
      rw [pow_succ] <;> field_simp <;> ring
  apply hd'.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hb] with x hx
  exact (eq_div_iff hx.ne').2 (geom_identity n x)

private theorem F_derivative (n : ℕ) {b d : ℝ} (hd : HasDerivAt (g n) d b) :
    HasDerivAt (F n)
      ((1 - δ * b) * d - δ * g n b + (exp 1 - 1) * δ / 2 +
        (exp 1 - 1) * δ / exp 1 * n) b := by
  have hl := (hasDerivAt_const b (1 : ℝ)).sub ((hasDerivAt_id b).const_mul δ)
  have hf : HasDerivAt (F n) _ b :=
    ((hl.mul hd).sub (hl.const_mul ((exp 1 - 1) / 2))).add
      ((hasDerivAt_id b).const_mul ((exp 1 - 1) * δ / exp 1 * n))
  convert hf using 1
  simp only [Pi.sub_apply, id_eq, zero_sub]
  ring

private theorem endpoint_minimum (n : ℕ) (x b d : ℝ)
    (hx : 0 ≤ x) (hxb : x ≤ b) (hb : b ≤ 1) (hf : HasDerivAt (F n) d b)
    (hd : d ≤ 0) : F n b ≤ F n x := by
  rcases hxb.eq_or_lt with rfl | hlt
  · rfl
  have hs := (convex_F n).slope_le_of_hasDerivAt
    (show x ∈ Icc (0 : ℝ) 1 from ⟨hx, hxb.trans hb⟩)
    (show b ∈ Icc (0 : ℝ) 1 from ⟨hx.trans hxb, hb⟩) hlt hf
  have h := (div_le_iff₀ (sub_pos.mpr hlt)).mp
    (show (F n b - F n x) / (b - x) ≤ 0 by simpa [slope_def_field] using hs.trans hd)
  linarith only [h]

private theorem endpoint_value (n : ℕ) (b : ℝ) (hb : (n : ℝ) * b = 1 - δ * b) :
    F n b = (1 - δ * b) * (g n b - (exp 1 - 1) / exp 1) := by
  have hconst : (exp 1 - 1) / 2 - (exp 1 - 1) * δ / exp 1 =
      (exp 1 - 1) / exp 1 := by
    unfold δ
    field_simp <;> ring
  calc
    _ = (1 - δ * b) * (g n b - ((exp 1 - 1) / 2 - (exp 1 - 1) * δ / exp 1)) := by
      unfold F
      rw [← hb]
      ring
    _ = _ := by rw [hconst]

private theorem large_case (n : ℕ) (hn : 4 ≤ n) {b : ℝ}
    (hb : b = 1 / ((n : ℝ) + δ)) :
    F n b ≥ 0 ∧ ∃ d ≤ 0, HasDerivAt (F n) d b := by
  have hd0 : 0 < δ := by linarith [delta_bounds.1]
  have hd1 : δ < 1 / 2 := by linarith [delta_bounds.2]
  have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hnδ : 0 < (n : ℝ) + δ := by positivity
  have hb0 : 0 < b := by rw [hb]; positivity
  have hb4 : b ≤ 1 / 4 := by rw [hb]; gcongr; linarith
  have hb1 : b < 1 := by linarith
  have E0 : 0 < exp 1 := exp_pos 1
  have E1 : 0 < exp 1 - 1 := by linarith [exp_one_gt_two]
  have hbmul : b * ((n : ℝ) + δ) = 1 := by rw [hb]; field_simp
  have hninv : (n : ℝ) = 1 / b - δ := by
    have h := (eq_div_iff hb0.ne').2 (show ((n : ℝ) + δ) * b = 1 by linarith)
    linarith
  have hnb : (n : ℝ) * b = 1 - δ * b := by nlinarith [hbmul]
  have hnb' : ((n : ℝ) + 1) * b = 1 + (1 - δ) * b := by linarith
  have hbase : 0 < 1 - b := by linarith
  have hbE : (1 - b) ^ (1 / b - 1 / 2 : ℝ) ≤ 1 / exp 1 := by
    rw [Real.rpow_def_of_pos hbase, show 1 / exp 1 = exp (-1) by rw [Real.exp_neg, one_div]]
    apply Real.exp_le_exp.mpr
    have hp : 0 ≤ 1 / b - 1 / 2 := by
      apply sub_nonneg.mpr
      exact (le_div_iff₀ hb0).2 (by linarith)
    calc
      Real.log (1 - b) * (1 / b - 1 / 2) ≤
          (-b / (1 - b / 2)) * (1 / b - 1 / 2) :=
        mul_le_mul_of_nonneg_right (log_bound hb0.le hb1) hp
      _ = -1 := by
        have h1 : 2 - b ≠ 0 := by linarith
        field_simp [hb0.ne', h1] <;> ring
  have hpn : (1 - b) ^ n ≤ 1 / exp 1 := by
    rw [← Real.rpow_natCast]
    exact (Real.rpow_le_rpow_of_exponent_ge hbase (by linarith) (by linarith [hninv])).trans hbE
  let c : ℝ := 1 / 2 - δ
  have hc : 0 ≤ c := by dsimp [c]; linarith
  have hc1 : c ≤ 1 := by dsimp [c]; linarith
  have htangent : (1 - b) ^ c ≤ 1 - c * b := by
    convert rpow_one_add_le_one_add_mul_self (show -1 ≤ -b by linarith) hc hc1 using 1 <;> ring_nf
  have hccomp : (exp 1 - 1) * (1 - δ) ≤ 1 + 3 * c / 4 := by
    have h₀ : (exp 1 - 1) * (1 - δ) ≤ (17183 / 10000 : ℝ) * (641 / 1000) := by
      apply mul_le_mul (by linarith [exp_one_lt_d9]) (by linarith [delta_bounds.1]) (by linarith) (by norm_num)
    dsimp [c]
    linarith [delta_bounds.2]
  have hpnext : (1 - b) ^ (n + 1) ≤ (1 - (exp 1 - 1) * (1 - δ) * b) / exp 1 := by
    have hadd : (n : ℝ) + 1 = (1 / b - 1 / 2) + 1 + c := by dsimp [c]; linarith [hninv]
    rw [← Real.rpow_natCast, Nat.cast_add, Nat.cast_one, hadd,
      Real.rpow_add hbase, Real.rpow_add hbase, Real.rpow_one]
    have hh : (1 - b) * (1 - c * b) ≤ 1 - (exp 1 - 1) * (1 - δ) * b := by
      nlinarith [mul_le_mul_of_nonneg_left hccomp hb0.le,
        mul_le_mul_of_nonneg_left hb4 (mul_nonneg hc hb0.le)]
    calc
      _ ≤ (1 / exp 1) * (1 - b) * (1 - c * b) := by
        gcongr
      _ = ((1 - b) * (1 - c * b)) / exp 1 := by ring
      _ ≤ _ := div_le_div_of_nonneg_right hh E0.le
  have hg : (exp 1 - 1) / exp 1 ≤ g n b := by
    have hg' := geom_identity n b
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have H := (le_div_iff₀ E0).1 hpnext
    have hg'' := (eq_div_iff hn1.ne').1 hg'
    rw [le_div_iff₀ E0] at hpnext
    apply (div_le_iff₀ E0).2
    refine le_of_mul_le_mul_right ?_ (mul_pos hb0 hn1)
    nlinarith only [hpnext, congrArg (fun t : ℝ => t * exp 1) hg'',
      congrArg (fun t : ℝ => (exp 1 - 1) * t) hnb']
  have hf0 : 0 ≤ F n b := by
    rw [endpoint_value n b hnb, ← hnb]
    exact mul_nonneg (by positivity) (sub_nonneg.mpr hg)
  let D := (((n : ℝ) + 1) * b + (1 - b)) * (1 - b) ^ n - 1
  let T := ((n : ℝ) + 1) * b ^ 2
  have hT : 0 < T := by dsimp [T]; positivity
  have hD : D ≤ -(δ * (2 + b)) / exp 1 := by
    dsimp [D]
    have heq : ((n : ℝ) + 1) * b + (1 - b) = 2 - δ * b := by linarith
    rw [heq]
    have H : 0 ≤ 2 - δ * b := by
      nlinarith only [hnb, mul_nonneg hn0.le hb0.le]
    calc
      (2 - δ * b) * (1 - b) ^ n - 1 ≤ (2 - δ * b) * (1 / exp 1) - 1 :=
        sub_le_sub_right (mul_le_mul_of_nonneg_left hpn H) _
      _ = -(δ * (2 + b)) / exp 1 := by
        field_simp [E0.ne']
        unfold δ
        ring
  have hnumeric : (exp 1 - 1) * (((n : ℝ) + 1) * b) ≤ (1 - δ * b) * (2 + b) := by
    rw [hnb']
    have hupper : (exp 1 - 1) * (1 + (1 - δ) * b) ≤
        (172 / 100 : ℝ) * (1 + (65 / 100 : ℝ) * b) := by
      apply mul_le_mul (by linarith [exp_one_lt_d9]) _ _ (by norm_num)
      · have hh : 1 - δ ≤ (65 / 100 : ℝ) := by linarith [delta_bounds.1]
        linarith [mul_le_mul_of_nonneg_right hh hb0.le]
      · exact add_nonneg zero_le_one (mul_nonneg (by linarith) hb0.le)
    have hlower : (1 - (36 / 100 : ℝ) * b) * (2 + b) ≤ (1 - δ * b) * (2 + b) := by
      gcongr
      exact delta_bounds.2.le
    have hbb : b ^ 2 ≤ b / 4 := by nlinarith [mul_le_mul_of_nonneg_left hb4 hb0.le]
    exact hupper.trans (by nlinarith) |>.trans hlower
  have hadd' : (exp 1 - 1) * δ / 2 - δ * g n b ≤ (exp 1 - 1) * δ / exp 1 * δ := by
    have HH := mul_le_mul_of_nonneg_left hg hd0.le
    have Heq : (exp 1 - 1) * δ / 2 - δ * ((exp 1 - 1) / exp 1) =
        (exp 1 - 1) * δ / exp 1 * δ := by
      unfold δ
      field_simp [E0.ne'] <;> ring
    linarith
  have hmain : (1 - δ * b) * (D / T) ≤ -(exp 1 - 1) * δ / exp 1 * ((n : ℝ) + δ) := by
    have hpos : 0 ≤ 1 - δ * b := by rw [← hnb]; positivity
    calc
      _ ≤ (1 - δ * b) * ((-(δ * (2 + b)) / exp 1) / T) := by gcongr
      _ = ((1 - δ * b) * (2 + b)) * (-(δ / exp 1 / T)) := by ring
      _ ≤ ((exp 1 - 1) * (((n : ℝ) + 1) * b)) * (-(δ / exp 1 / T)) :=
        mul_le_mul_of_nonpos_right hnumeric (neg_nonpos.mpr (by positivity))
      _ = _ := by
        have hb' : ((n : ℝ) + δ) = 1 / b := (eq_div_iff hb0.ne').2 (by linarith [hbmul])
        rw [hb']
        dsimp [T]
        have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        field_simp [E0.ne', hb0.ne', hn1.ne'] <;> ring
  refine ⟨hf0, _, ?_, F_derivative n (geom_derivative n hb0)⟩
  change (1 - δ * b) * (D / T) - δ * g n b + (exp 1 - 1) * δ / 2 +
    (exp 1 - 1) * δ / exp 1 * n ≤ 0
  calc
    _ = (1 - δ * b) * (D / T) + ((exp 1 - 1) * δ / 2 - δ * g n b) +
        (exp 1 - 1) * δ / exp 1 * n := by ring
    _ ≤ -(exp 1 - 1) * δ / exp 1 * ((n : ℝ) + δ) +
        (exp 1 - 1) * δ / exp 1 * δ + (exp 1 - 1) * δ / exp 1 * n :=
      add_le_add_left (add_le_add hmain hadd') _
    _ = 0 := by ring

private theorem small_case (n : ℕ) (hn : 1 ≤ n) (hn' : n < 4) :
    ∃ b : ℝ, 1 / ((n : ℝ) + δ) ≤ b ∧ b ≤ 1 ∧
      0 ≤ F n b ∧ ∃ d ≤ 0, HasDerivAt (F n) d b := by
  have E0 := exp_one_gt_two
  have E1 := exp_one_gt_d9
  have E2 := exp_one_lt_d9
  interval_cases n
  · let b := 2 / exp 1
    have hb : 0 < b := by dsimp [b]; positivity
    have heb : (1 : ℝ) * b = 1 - δ * b := by dsimp [b, δ]; field_simp; ring
    have h1 : g 1 b = (exp 1 - 1) / exp 1 := by
      dsimp [g, b]
      norm_num [sum_range_succ]
      field_simp
      ring
    refine ⟨b, ?_, ?_, ?_, ?_⟩
    · dsimp [b, δ]
      norm_num
      apply le_of_eq
      congr 1
      ring
    · exact (div_le_iff₀ (by positivity : 0 < exp 1)).2 (by linarith)
    · rw [endpoint_value 1 b (by simpa using heb), h1, sub_self, mul_zero]
    · have hg : HasDerivAt (g 1) (-1 / 2) b := by
        have heq : g 1 = fun t => 1 - t / 2 := by
          funext t
          norm_num [g, sum_range_succ] <;> ring
        rw [heq]
        have hh : HasDerivAt (fun t : ℝ => 1 - t / 2) (0 - 1 / 2) b :=
          (hasDerivAt_const b (1 : ℝ)).sub ((hasDerivAt_id b).div_const 2)
        convert hh using 1 <;> ring
      refine ⟨_, ?_, F_derivative 1 hg⟩
      rw [h1]
      rw [show 1 - δ * b = b by linarith only [heb]]
      norm_num only [Nat.cast_one, mul_one]
      have hbl : (7 / 10 : ℝ) ≤ b := (le_div_iff₀ (exp_pos 1)).2 (by linarith)
      have hh : (exp 1 - 1) * δ ≤ (172 / 100 : ℝ) * (36 / 100) :=
        mul_le_mul (by linarith) delta_bounds.2.le (by linarith [delta_bounds.1]) (by norm_num)
      calc
        _ = ((exp 1 - 1) * δ - b) / 2 := by ring
        _ ≤ 0 := by linarith only [hbl, hh]
  · let b : ℝ := 424 / 1000
    have hb : 0 < b := by norm_num [b]
    refine ⟨b, ?_, by norm_num [b], ?_, ?_⟩
    · apply (div_le_iff₀ (show 0 < (2 : ℝ) + δ by linarith [delta_bounds.1])).2
      norm_num [b, δ]
      linarith
    · apply (mul_nonneg_iff_of_pos_right (exp_pos 1)).1
      dsimp [F, g, b, δ]
      norm_num [sum_range_succ]
      field_simp
      nlinarith [mul_nonneg (show 0 ≤ exp 1 - 2718 / 1000 by linarith)
        (show 0 ≤ 2719 / 1000 - exp 1 by linarith)]
    · refine ⟨_, ?_, F_derivative 2 (geom_derivative 2 hb)⟩
      refine le_of_mul_le_mul_right ?_ (exp_pos 1)
      simp only [zero_mul]
      dsimp [g, b, δ]
      norm_num [sum_range_succ]
      field_simp
      nlinarith [mul_nonneg (show 0 ≤ exp 1 - 2718 / 1000 by linarith)
        (show 0 ≤ 2719 / 1000 - exp 1 by linarith)]
  · let b : ℝ := 298 / 1000
    have hb : 0 < b := by norm_num [b]
    refine ⟨b, ?_, by norm_num [b], ?_, ?_⟩
    · apply (div_le_iff₀ (show 0 < (3 : ℝ) + δ by linarith [delta_bounds.1])).2
      norm_num [b, δ]
      linarith
    · apply (mul_nonneg_iff_of_pos_right (exp_pos 1)).1
      dsimp [F, g, b, δ]
      norm_num [sum_range_succ]
      field_simp
      nlinarith [mul_nonneg (show 0 ≤ exp 1 - 2718 / 1000 by linarith)
        (show 0 ≤ 2719 / 1000 - exp 1 by linarith)]
    · refine ⟨_, ?_, F_derivative 3 (geom_derivative 3 hb)⟩
      refine le_of_mul_le_mul_right ?_ (exp_pos 1)
      simp only [zero_mul]
      dsimp [g, b, δ]
      norm_num [sum_range_succ]
      field_simp
      nlinarith [mul_nonneg (show 0 ≤ exp 1 - 2718 / 1000 by linarith)
        (show 0 ≤ 2719 / 1000 - exp 1 by linarith)]

theorem solution :
    ∀ n : ℕ, 1 ≤ n → ∀ x ∈ Set.Icc (0 : ℝ)
      (1 / ((n : ℝ) - 1 + Real.exp 1 / 2)), 0 ≤ h n x := by
  intro n hn x hx
  have hd0 : 0 < δ := by linarith [delta_bounds.1]
  have hd1 : δ < 1 := by linarith [delta_bounds.2]
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hb : x ≤ 1 / ((n : ℝ) + δ) := by
    have harg : (n : ℝ) + δ = (n : ℝ) - 1 + exp 1 / 2 := by unfold δ; ring
    rw [harg]
    exact hx.2
  have hb1 : 1 / ((n : ℝ) + δ) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
  have hx1 := hb.trans hb1
  have hf : 0 ≤ F n x := by
    by_cases hlarge : 4 ≤ n
    · obtain ⟨h0, d, hd, hD⟩ := large_case n hlarge rfl
      exact h0.trans (endpoint_minimum n x _ d hx.1 hb hb1 hD hd)
    · obtain ⟨b, hxb, h1, h0, d, hd, hD⟩ := small_case n hn (by omega)
      exact h0.trans (endpoint_minimum n x b d hx.1 (hb.trans hxb) h1 hD hd)
  have hden : 0 < 1 - δ * x := by
    linarith [mul_le_mul_of_nonneg_left hx1 hd0.le]
  have heq : h n x = x * F n x / (1 - δ * x) := by
    have hg := geom_identity n x
    have hE : (0 : ℝ) < exp 1 := exp_pos 1
    have h2 : (2 - (exp 1 - 2) * x) = 2 * (1 - δ * x) := by unfold δ; ring
    unfold h F
    rw [h2, ← sub_div, ← hg]
    have hd : exp 1 - 2 = 2 * δ := by unfold δ; ring
    rw [hd]
    generalize hz : 1 - δ * x = z at hden ⊢
    field_simp [hden.ne', hE.ne'] <;> ring
  rw [heq]
  exact div_nonneg (mul_nonneg hx.1 hf) hden.le
