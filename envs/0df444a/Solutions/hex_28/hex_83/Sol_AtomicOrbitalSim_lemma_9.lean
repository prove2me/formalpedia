-- Prove2me | solution 1 for AtomicOrbitalSim.lemma_9
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:30:45.627052+00:00
-- url     : https://prove2.me/submissions/f0e4a4d1-2165-4b8f-97e4-80b8b6e1f593

import Mathlib
import Definitions.hex_c1.hex_6f.Def_AtomicOrbitalSim_Basic

set_option autoImplicit false

open AtomicOrbitalSim MeasureTheory

/-- Packing: disjoint balls of radius `δ/2` around the points within distance `s` of `r I`. -/
private lemma pack_card {d n : ℕ} (r : Fin n → EuclideanSpace ℝ (Fin d)) (δ : ℝ) (hδ : 0 < δ)
    (hsep : IsSeparated r δ) (I : Fin n) (s : ℝ) (hs : 0 ≤ s) :
    ((Finset.univ.filter (fun J => ‖r I - r J‖ ≤ s)).card : ℝ) * (δ / 2) ^ d ≤ (s + δ / 2) ^ d := by
  set T := Finset.univ.filter (fun J => ‖r I - r J‖ ≤ s) with hT
  have hδ2 : (0:ℝ) < δ / 2 := by positivity
  have hdisj : (T : Set (Fin n)).PairwiseDisjoint (fun J => Metric.ball (r J) (δ / 2)) := by
    intro J _ K _ hJK
    simp only [Function.onFun]
    rw [Set.disjoint_left]
    intro x hxJ hxK
    have h1 := hsep J K hJK
    rw [Metric.mem_ball] at hxJ hxK
    have h2 : dist (r J) (r K) ≤ dist x (r J) + dist x (r K) := dist_triangle_left _ _ _
    rw [dist_eq_norm] at h2
    linarith
  have hsub : (⋃ J ∈ T, Metric.ball (r J) (δ / 2)) ⊆ Metric.ball (r I) (s + δ / 2) := by
    intro x hx
    simp only [Set.mem_iUnion] at hx
    obtain ⟨J, hJ, hxJ⟩ := hx
    rw [Metric.mem_ball] at hxJ ⊢
    have hJ' : ‖r I - r J‖ ≤ s := (Finset.mem_filter.mp hJ).2
    have h3 : dist (r J) (r I) = ‖r I - r J‖ := by rw [dist_eq_norm, norm_sub_rev]
    calc dist x (r I) ≤ dist x (r J) + dist (r J) (r I) := dist_triangle _ _ _
      _ < s + δ / 2 := by linarith
  have hvol := measure_mono (μ := (volume : Measure (EuclideanSpace ℝ (Fin d)))) hsub
  rw [measure_biUnion_finset hdisj (fun J _ => measurableSet_ball)] at hvol
  simp only [Measure.addHaar_ball_of_pos volume _ hδ2, finrank_euclideanSpace_fin] at hvol
  rw [Measure.addHaar_ball_of_pos volume _ (by positivity : (0:ℝ) < s + δ / 2),
    finrank_euclideanSpace_fin, Finset.sum_const, nsmul_eq_mul] at hvol
  set V := (volume : Measure (EuclideanSpace ℝ (Fin d))) (Metric.ball 0 1)
  have hV0 : V ≠ 0 := (Metric.measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin d)) one_pos).ne'
  have hVt : V ≠ ⊤ := measure_ball_lt_top.ne
  rw [← mul_assoc] at hvol
  have h4 := (ENNReal.mul_le_mul_iff_left hV0 hVt).mp hvol
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)] at h4
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h4

private lemma count_bound {d n : ℕ} (r : Fin n → EuclideanSpace ℝ (Fin d)) (δ : ℝ) (hδ : 0 < δ)
    (hsep : IsSeparated r δ) (I : Fin n) (A : Finset (Fin n)) (s : ℝ) (hs : δ ≤ s) :
    ((A.filter (fun J => ‖r I - r J‖ < s)).card : ℝ) ≤ (3 * s / δ) ^ d := by
  have hsub : A.filter (fun J => ‖r I - r J‖ < s) ⊆
      Finset.univ.filter (fun J => ‖r I - r J‖ ≤ s) := by
    intro J hJ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hJ ⊢
    exact hJ.2.le
  have h1 : ((A.filter (fun J => ‖r I - r J‖ < s)).card : ℝ) ≤
      ((Finset.univ.filter (fun J => ‖r I - r J‖ ≤ s)).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  have h2 := pack_card r δ hδ hsep I s (by linarith)
  have hδ2 : (0:ℝ) < (δ / 2) ^ d := by positivity
  have h3 : (s + δ / 2) ^ d ≤ (3 * s / δ) ^ d * (δ / 2) ^ d := by
    rw [← mul_pow]
    apply pow_le_pow_left₀ (by linarith)
    have e : 3 * s / δ * (δ / 2) = 3 * s / 2 := by field_simp
    rw [e]
    linarith
  have h4 : ((A.filter (fun J => ‖r I - r J‖ < s)).card : ℝ) * (δ / 2) ^ d ≤
      (3 * s / δ) ^ d * (δ / 2) ^ d := by
    calc _ ≤ ((Finset.univ.filter (fun J => ‖r I - r J‖ ≤ s)).card : ℝ) * (δ / 2) ^ d :=
          mul_le_mul_of_nonneg_right h1 hδ2.le
      _ ≤ _ := h2.trans h3
  exact le_of_mul_le_mul_right h4 hδ2

private lemma exp_eq_integral (ζ : ℝ) (hζ : 0 < ζ) (c : ℝ) :
    Real.exp (-ζ * c) = ∫ s in Set.Ioi c, ζ * Real.exp (-ζ * s) := by
  rw [integral_const_mul, integral_exp_mul_Ioi (by linarith : -ζ < 0)]
  field_simp

private lemma gamma_int (a : ℝ) (ha : 0 < a) (d : ℕ) :
    ∫ s in Set.Ioi (0:ℝ), s ^ d * Real.exp (-(a * s)) = (1 / a) ^ (d + 1) * (Nat.factorial d : ℝ) := by
  have h1 : ∫ s in Set.Ioi (0:ℝ), s ^ d * Real.exp (-(a * s)) =
      ∫ s in Set.Ioi (0:ℝ), s ^ (((d : ℝ) + 1) - 1) * Real.exp (-(a * s)) := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun y _ => ?_)
    simp only [add_sub_cancel_right, Real.rpow_natCast]
  rw [h1, Real.integral_rpow_mul_exp_neg_mul_Ioi (by positivity) ha, Real.Gamma_nat_eq_factorial,
    show ((d : ℝ) + 1) = ((d + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]

private lemma part12 {d n : ℕ} (δ : ℝ) (hδ : 0 < δ) (r : Fin n → EuclideanSpace ℝ (Fin d))
    (hsep : IsSeparated r δ) (ζ : ℝ) (hζ : 0 < ζ) (r' : ℝ) (hr' : 0 ≤ r') (I : Fin n) :
    ∑ J ∈ Finset.univ.filter (fun J => J ≠ I ∧ r' ≤ ‖r I - r J‖), Real.exp (-ζ * ‖r I - r J‖) ≤
      2 * (Nat.factorial d : ℝ) * (6 / (δ * ζ)) ^ d * Real.exp (-ζ * r' / 2) := by
  set A := Finset.univ.filter (fun J => J ≠ I ∧ r' ≤ ‖r I - r J‖) with hA
  set g : ℝ → ℝ := fun s => ζ * Real.exp (-ζ * s) with hg
  have hg_int : IntegrableOn g (Set.Ioi 0) :=
    (integrableOn_exp_mul_Ioi (by linarith : -ζ < 0) 0).const_mul ζ
  have hterm : ∀ J ∈ A, Real.exp (-ζ * ‖r I - r J‖) =
      ∫ s in Set.Ioi 0, (Set.Ioi ‖r I - r J‖).indicator g s := by
    intro J _
    rw [setIntegral_indicator measurableSet_Ioi,
      Set.inter_eq_right.mpr (Set.Ioi_subset_Ioi (norm_nonneg _))]
    exact exp_eq_integral ζ hζ _
  rw [Finset.sum_congr rfl hterm, ← integral_finsetSum _ (fun J _ => hg_int.indicator measurableSet_Ioi)]
  set C : ℝ := ζ * Real.exp (-ζ * r' / 2) * (3 / δ) ^ d with hC
  have hgam := gamma_int (ζ / 2) (by positivity) d
  have hbound_int : IntegrableOn (fun s : ℝ => C * (s ^ d * Real.exp (-(ζ / 2 * s)))) (Set.Ioi 0) := by
    apply Integrable.const_mul
    apply Integrable.of_integral_ne_zero
    rw [hgam]
    positivity
  calc ∫ s in Set.Ioi 0, ∑ J ∈ A, (Set.Ioi ‖r I - r J‖).indicator g s
      ≤ ∫ s in Set.Ioi 0, C * (s ^ d * Real.exp (-(ζ / 2 * s))) := by
        apply setIntegral_mono_on
        · exact integrable_finsetSum _ (fun J _ => hg_int.indicator measurableSet_Ioi)
        · exact hbound_int
        · exact measurableSet_Ioi
        · intro s hs
          have hs0 : 0 < s := hs
          have hsum : ∑ J ∈ A, (Set.Ioi ‖r I - r J‖).indicator g s =
              ((A.filter (fun J => ‖r I - r J‖ < s)).card : ℝ) * g s := by
            simp only [Set.indicator_apply, Set.mem_Ioi]
            rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
          rw [hsum]
          by_cases hne : (A.filter (fun J => ‖r I - r J‖ < s)).Nonempty
          · obtain ⟨J₀, hJ₀⟩ := hne
            simp only [Finset.mem_filter, hA, Finset.mem_univ, true_and] at hJ₀
            have hδs : δ ≤ s := (hsep I J₀ (Ne.symm hJ₀.1.1)).trans hJ₀.2.le
            have hr's : r' < s := lt_of_le_of_lt hJ₀.1.2 hJ₀.2
            have hcnt := count_bound r δ hδ hsep I A s hδs
            have hgs : g s ≤ ζ * Real.exp (-ζ * r' / 2) * Real.exp (-(ζ / 2 * s)) := by
              simp only [hg]
              rw [mul_assoc, ← Real.exp_add]
              apply mul_le_mul_of_nonneg_left _ hζ.le
              apply Real.exp_le_exp.mpr
              nlinarith
            have hg0 : 0 ≤ g s := by simp only [hg]; positivity
            calc ((A.filter (fun J => ‖r I - r J‖ < s)).card : ℝ) * g s
                ≤ (3 * s / δ) ^ d * (ζ * Real.exp (-ζ * r' / 2) * Real.exp (-(ζ / 2 * s))) :=
                  mul_le_mul hcnt hgs hg0 (by positivity)
              _ = C * (s ^ d * Real.exp (-(ζ / 2 * s))) := by
                  rw [hC, show 3 * s / δ = (3 / δ) * s by ring, mul_pow]
                  ring
          · rw [Finset.not_nonempty_iff_eq_empty] at hne
            rw [hne, Finset.card_empty, Nat.cast_zero, zero_mul]
            positivity
    _ = 2 * (Nat.factorial d : ℝ) * (6 / (δ * ζ)) ^ d * Real.exp (-ζ * r' / 2) := by
        rw [integral_const_mul, hgam, hC]
        have hζ' : ζ ≠ 0 := hζ.ne'
        have hδ' : δ ≠ 0 := hδ.ne'
        rw [pow_succ, div_pow, div_pow, div_pow, div_pow, one_pow, mul_pow]
        have h6 : (6:ℝ) ^ d = 2 ^ d * 3 ^ d := by rw [← mul_pow]; norm_num
        rw [h6]
        field_simp



/-- Multiscale bound: for `t ≥ δ`, `1/t ≤ Σ_{k<K} 1[t < 2^{k+1}δ]/(2^kδ) + 1/(2^Kδ)`. -/
private lemma inv_le_scales (δ : ℝ) (hδ : 0 < δ) (t : ℝ) (ht : δ ≤ t) (K : ℕ) :
    1 / t ≤ ∑ k ∈ Finset.range K, (if t < 2 ^ (k + 1) * δ then 1 / (2 ^ k * δ) else 0) +
      1 / (2 ^ K * δ) := by
  have ht0 : 0 < t := lt_of_lt_of_le hδ ht
  induction K with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, pow_zero, one_mul, zero_add]
    exact one_div_le_one_div_of_le hδ ht
  | succ K ih =>
    rw [Finset.sum_range_succ]
    have hnn : 0 ≤ ∑ k ∈ Finset.range K,
        (if t < 2 ^ (k + 1) * δ then 1 / (2 ^ k * δ) else (0:ℝ)) := by
      apply Finset.sum_nonneg
      intro k _
      split_ifs <;> positivity
    by_cases h : t < 2 ^ (K + 1) * δ
    · rw [if_pos h]
      have : (0:ℝ) ≤ 1 / (2 ^ (K + 1) * δ) := by positivity
      linarith
    · rw [if_neg h]
      push_neg at h
      have h1 : 1 / t ≤ 1 / (2 ^ (K + 1) * δ) := one_div_le_one_div_of_le (by positivity) h
      linarith

/-- The inverse-distance sum, for any number `K` of scales. -/
private lemma inv_sum_scales {d n : ℕ} (hd : 1 ≤ d) (δ : ℝ) (hδ : 0 < δ)
    (r : Fin n → EuclideanSpace ℝ (Fin d)) (hsep : IsSeparated r δ) (I : Fin n) (K : ℕ) :
    ∑ J ∈ Finset.univ.filter (fun J => J ≠ I), 1 / ‖r I - r J‖ ≤
      (1 / δ) * ((6:ℝ) ^ d * ∑ k ∈ Finset.range K, ((2:ℝ) ^ (d - 1)) ^ k + n / 2 ^ K) := by
  set A := Finset.univ.filter (fun J => J ≠ I) with hA
  have hAδ : ∀ J ∈ A, δ ≤ ‖r I - r J‖ := by
    intro J hJ
    have hJI : J ≠ I := (Finset.mem_filter.mp hJ).2
    exact hsep I J (Ne.symm hJI)
  calc ∑ J ∈ A, 1 / ‖r I - r J‖
      ≤ ∑ J ∈ A, (∑ k ∈ Finset.range K,
          (if ‖r I - r J‖ < 2 ^ (k + 1) * δ then 1 / (2 ^ k * δ) else 0) + 1 / (2 ^ K * δ)) :=
        Finset.sum_le_sum (fun J hJ => inv_le_scales δ hδ _ (hAδ J hJ) K)
    _ = ∑ k ∈ Finset.range K, ((A.filter (fun J => ‖r I - r J‖ < 2 ^ (k + 1) * δ)).card : ℝ) *
          (1 / (2 ^ k * δ)) + (A.card : ℝ) * (1 / (2 ^ K * δ)) := by
        rw [Finset.sum_add_distrib, Finset.sum_comm, Finset.sum_const, nsmul_eq_mul]
        congr 1
        refine Finset.sum_congr rfl (fun k _ => ?_)
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ k ∈ Finset.range K, ((6:ℝ) * 2 ^ k) ^ d * (1 / (2 ^ k * δ)) +
          (n : ℝ) * (1 / (2 ^ K * δ)) := by
        gcongr with k hk
        · have h := count_bound r δ hδ hsep I A (2 ^ (k + 1) * δ)
            (by
              have : (1:ℝ) ≤ 2 ^ (k + 1) := one_le_pow₀ (by norm_num)
              nlinarith)
          have e : 3 * (2 ^ (k + 1) * δ) / δ = 6 * 2 ^ k := by
            field_simp
            ring
          rw [e] at h
          exact h
        · have : A.card ≤ n := by
            calc A.card ≤ Finset.univ.card := Finset.card_le_card (Finset.filter_subset _ _)
              _ = n := by simp
          exact_mod_cast this
    _ = (1 / δ) * ((6:ℝ) ^ d * ∑ k ∈ Finset.range K, ((2:ℝ) ^ (d - 1)) ^ k + n / 2 ^ K) := by
        rw [mul_add, Finset.mul_sum, Finset.mul_sum]
        congr 1
        · refine Finset.sum_congr rfl (fun k _ => ?_)
          have hd' : ((2:ℝ) ^ k) ^ d = 2 ^ k * ((2:ℝ) ^ (d - 1)) ^ k := by
            rw [← pow_mul, ← pow_mul, ← pow_add]
            congr 1
            obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
            simp only [Nat.add_sub_cancel]
            ring
          rw [mul_pow, hd']
          field_simp
        · field_simp

private lemma geom_le_aux (q : ℝ) (hq : 2 ≤ q) (K : ℕ) : ∑ k ∈ Finset.range K, q ^ k ≤ q ^ K := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have : 0 ≤ q ^ K := by positivity
    nlinarith

private lemma part13 (d : ℕ) (hd : 1 ≤ d) (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 1 ≤ n → ∀ r : Fin n → EuclideanSpace ℝ (Fin d),
      IsSeparated r δ → ∀ I : Fin n,
        ∑ J ∈ Finset.univ.filter (fun J => J ≠ I), 1 / ‖r I - r J‖ ≤ C * gd d n := by
  rcases Nat.lt_or_ge d 2 with hd1 | hd2
  · -- d = 1
    have hd1' : d = 1 := by omega
    subst hd1'
    refine ⟨13 / (δ * Real.log 2), by have := Real.log_pos (by norm_num : (1:ℝ) < 2); positivity, ?_⟩
    intro n hn r hsep I
    have hgd : gd 1 n = Real.log n := by simp [gd]
    rw [hgd]
    rcases Nat.lt_or_ge n 2 with hn1 | hn2
    · -- n = 1: the sum is empty
      have hn1' : n = 1 := by omega
      subst hn1'
      have hempty : Finset.univ.filter (fun J : Fin 1 => J ≠ I) = ∅ := by
        ext J
        simp [Fin.eq_zero J, Fin.eq_zero I]
      rw [hempty, Finset.sum_empty]
      simp
    · have hn0 : (0:ℝ) < n := by positivity
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hlogn : Real.log 2 ≤ Real.log n :=
        Real.log_le_log (by norm_num) (by exact_mod_cast hn2)
      set K := ⌈Real.logb 2 n⌉₊ with hK
      have hlb : 0 ≤ Real.logb 2 n := Real.logb_nonneg (by norm_num) (by exact_mod_cast hn)
      have hK1 : (n : ℝ) ≤ 2 ^ K := by
        have h1 : Real.logb 2 n ≤ K := Nat.le_ceil _
        have h2 : (2:ℝ) ^ (Real.logb 2 n) ≤ (2:ℝ) ^ (K : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) h1
        rwa [Real.rpow_logb (by norm_num) (by norm_num) hn0, Real.rpow_natCast] at h2
      have hK2 : (K : ℝ) < Real.logb 2 n + 1 := Nat.ceil_lt_add_one hlb
      have h := inv_sum_scales hd δ hδ r hsep I K
      simp only [Nat.sub_self, pow_zero, one_pow, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, mul_one, pow_one] at h
      have hfrac : (n : ℝ) / 2 ^ K ≤ 1 := by
        rw [div_le_one (by positivity)]
        exact hK1
      have hlogb : Real.logb 2 n = Real.log n / Real.log 2 := rfl
      have hbound : 6 * (K : ℝ) + n / 2 ^ K ≤ 13 / Real.log 2 * Real.log n := by
        have h1 : 6 * (K : ℝ) ≤ 6 * (Real.log n / Real.log 2 + 1) := by
          rw [← hlogb]
          linarith
        have h2 : (1 : ℝ) ≤ Real.log n / Real.log 2 := by
          rw [le_div_iff₀ hlog2]
          linarith
        have h3 : 13 / Real.log 2 * Real.log n = 13 * (Real.log n / Real.log 2) := by ring
        rw [h3]
        linarith
      calc ∑ J ∈ Finset.univ.filter (fun J => J ≠ I), 1 / ‖r I - r J‖
          ≤ 1 / δ * (6 * (K : ℝ) + n / 2 ^ K) := h
        _ ≤ 1 / δ * (13 / Real.log 2 * Real.log n) :=
            mul_le_mul_of_nonneg_left hbound (by positivity)
        _ = 13 / (δ * Real.log 2) * Real.log n := by
            field_simp
  · -- d ≥ 2
    refine ⟨((6:ℝ) ^ d * 2 ^ (d - 1) + 1) / δ, by positivity, ?_⟩
    intro n hn r hsep I
    have hdne : d ≠ 1 := by omega
    have hn0 : (0:ℝ) < n := by exact_mod_cast hn
    have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
    have hdpos : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
    set x : ℝ := (n : ℝ) ^ (1 / (d : ℝ)) with hx
    have hx1 : 1 ≤ x := Real.one_le_rpow hn1 (by positivity)
    have hx0 : 0 < x := by linarith
    have hxd : x ^ d = n := by
      rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le, one_div_mul_cancel hdpos.ne',
        Real.rpow_one]
    have hgd : gd d n = x ^ (d - 1) := by
      simp only [gd, hdne, if_false]
      rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le]
      congr 1
      rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
      field_simp
    rw [hgd]
    set K := ⌈Real.logb 2 x⌉₊ with hK
    have hlb : 0 ≤ Real.logb 2 x := Real.logb_nonneg (by norm_num) hx1
    have hK1 : x ≤ 2 ^ K := by
      have h1 : Real.logb 2 x ≤ K := Nat.le_ceil _
      have h2 : (2:ℝ) ^ (Real.logb 2 x) ≤ (2:ℝ) ^ (K : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) h1
      rwa [Real.rpow_logb (by norm_num) (by norm_num) hx0, Real.rpow_natCast] at h2
    have hK2 : (2:ℝ) ^ K < 2 * x := by
      have h1 : (K : ℝ) < Real.logb 2 x + 1 := Nat.ceil_lt_add_one hlb
      have h2 : (2:ℝ) ^ (K : ℝ) < (2:ℝ) ^ (Real.logb 2 x + 1) :=
        Real.rpow_lt_rpow_of_exponent_lt (by norm_num) h1
      rwa [Real.rpow_natCast, Real.rpow_add (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hx0,
        Real.rpow_one, mul_comm] at h2
    have h := inv_sum_scales hd δ hδ r hsep I K
    have hq : (2:ℝ) ≤ (2:ℝ) ^ (d - 1) := by
      have := pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) (show 1 ≤ d - 1 by omega)
      simpa using this
    have hgeom := geom_le_aux ((2:ℝ) ^ (d - 1)) hq K
    have hpowK : ((2:ℝ) ^ (d - 1)) ^ K ≤ 2 ^ (d - 1) * x ^ (d - 1) := by
      rw [← pow_mul, mul_comm, pow_mul, ← mul_pow]
      exact pow_le_pow_left₀ (by positivity) hK2.le _
    have hfrac : (n : ℝ) / 2 ^ K ≤ x ^ (d - 1) := by
      rw [div_le_iff₀ (by positivity), ← hxd]
      have e : x ^ d = x ^ (d - 1) * x := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ d)]
      rw [e]
      exact mul_le_mul_of_nonneg_left hK1 (by positivity)
    calc ∑ J ∈ Finset.univ.filter (fun J => J ≠ I), 1 / ‖r I - r J‖
        ≤ 1 / δ * ((6:ℝ) ^ d * ∑ k ∈ Finset.range K, ((2:ℝ) ^ (d - 1)) ^ k + n / 2 ^ K) := h
      _ ≤ 1 / δ * ((6:ℝ) ^ d * (2 ^ (d - 1) * x ^ (d - 1)) + x ^ (d - 1)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have : (6:ℝ) ^ d * ∑ k ∈ Finset.range K, ((2:ℝ) ^ (d - 1)) ^ k ≤
              (6:ℝ) ^ d * (2 ^ (d - 1) * x ^ (d - 1)) :=
            mul_le_mul_of_nonneg_left (hgeom.trans hpowK) (by positivity)
          linarith
      _ = ((6:ℝ) ^ d * 2 ^ (d - 1) + 1) / δ * x ^ (d - 1) := by
          field_simp

theorem solution (d : ℕ) (hd : 1 ≤ d) (δ : ℝ) (hδ : 0 < δ) :
    (∀ (n : ℕ) (r : Fin n → EuclideanSpace ℝ (Fin d)), IsSeparated r δ →
      ∀ ζ : ℝ, 0 < ζ → ∀ r' : ℝ, 0 ≤ r' → ∀ I : Fin n,
        ∑ J ∈ Finset.univ.filter (fun J => J ≠ I ∧ r' ≤ ‖r I - r J‖),
            Real.exp (-ζ * ‖r I - r J‖) ≤
          2 * (Nat.factorial d : ℝ) * (6 / (δ * ζ)) ^ d * Real.exp (-ζ * r' / 2)) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 1 ≤ n → ∀ r : Fin n → EuclideanSpace ℝ (Fin d),
      IsSeparated r δ → ∀ I : Fin n,
        ∑ J ∈ Finset.univ.filter (fun J => J ≠ I), 1 / ‖r I - r J‖ ≤ C * gd d n) := by
  refine ⟨?_, part13 d hd δ hδ⟩
  intro n r hsep ζ hζ r' hr' I
  exact part12 δ hδ r hsep ζ hζ r' hr' I
