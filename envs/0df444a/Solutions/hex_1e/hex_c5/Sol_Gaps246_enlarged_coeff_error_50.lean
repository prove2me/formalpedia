-- Prove2me | solution 1 for Gaps246.enlarged_coeff_error_50
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T05:53:30.371635+00:00
-- url     : https://prove2.me/submissions/d3ced4cb-4e59-4a6f-91cf-698ccd61d5db

import Mathlib
import Definitions.hex_bb.hex_01.Def_PG246_MassForm
import Definitions.hex_b6.hex_b1.Def_PG246_Simplex
/-
Adapted divisor count and logarithmic estimates from PrimeGapsLib
Copyright (c) 2026 Axiom Math. Released under Apache 2.0.
-/
open Finset Filter PrimeGaps PG246Weights Gaps246
open scoped Topology PrimeGaps.sieveModulus ArithmeticFunction.Moebius

private lemma prodpow {ι : Type*} (s : Finset ι) (f : ι → ℕ) (b : ℝ) :
    (∏ i ∈ s, (f i : ℝ)) ^ b = ∏ i ∈ s, (f i : ℝ) ^ b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi, prod_insert hi, Real.mul_rpow (by positivity) (by positivity), ih]

private lemma cheap (n : ℕ) (hn : Squarefree n) (a : ℝ)
    (hp : ∀ p ∈ n.primeFactors, (4:ℝ) ≤ (p:ℝ)^a) :
    (∑ d ∈ n.divisors, (d:ℝ)) ≤ (n.totient : ℝ) * (n:ℝ)^a := by
  have h0 := hn.ne_zero
  have htau : #n.divisors = 2 ^ #n.primeFactors := by
    rw [Nat.card_divisors h0]
    refine Finset.prod_eq_pow_card fun p hmem ↦ ?_
    have := (Nat.prime_of_mem_primeFactors hmem).factorization_pos_of_dvd h0
      (Nat.dvd_of_mem_primeFactors hmem)
    have := hn.natFactorization_le_one p
    omega
  have hav : n ≤ n.totient * #n.divisors := by
    conv_lhs => rw [← Nat.sum_totient n]
    calc
      _ ≤ ∑ _d ∈ n.divisors, Nat.totient n :=
        Finset.sum_le_sum fun d hd ↦ Nat.le_of_dvd
          (Nat.totient_pos.mpr (Nat.pos_of_ne_zero h0))
          (Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_divisors hd))
      _ = _ := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hc : (#n.divisors : ℝ)^2 ≤ (n:ℝ)^a := by
    calc
      _ = ∏ _p ∈ n.primeFactors, (4:ℝ) := by
        rw [htau, prod_const, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, mul_comm, pow_mul]
        norm_num
      _ ≤ ∏ p ∈ n.primeFactors, (p:ℝ)^a := prod_le_prod (by intros; norm_num) hp
      _ = _ := by rw [← prodpow _ (fun x => x), ← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hn]
  calc
    _ ≤ ∑ _d ∈ n.divisors, (n:ℝ) := sum_le_sum fun d hd => by exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero h0) (Nat.dvd_of_mem_divisors hd)
    _ = (#n.divisors : ℝ) * n := by simp
    _ ≤ (#n.divisors : ℝ) * (n.totient * (#n.divisors : ℝ)) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hav) (by positivity)
    _ = (n.totient : ℝ) * (#n.divisors : ℝ)^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hc (by positivity)

private lemma norm_bd {k N : ℕ} (δ θ ε a M : ℝ) (ha : 0 < a) (hm : 0 ≤ M)
    (F : EuclideanSpace ℝ (Fin k) → ℝ) (hf : ∀ x, |F x| ≤ M)
    (hp : ∀ p : ℕ, D₀ N < p → (4:ℝ) ≤ (p:ℝ)^a) :
    coeffNorm k N δ θ ε F ≤
      M * (∑' n : ℕ, 1 / (n:ℝ)^(1+a))^k * (radius N δ θ ^ (1+ε))^(1+2*a) := by
  classical
  let R := radius N δ θ ^ (1+ε)
  let D := PG246Weights.domain k N δ θ ε
  let P := fun (r : Fin k → ℕ) => ∏ i, (r i : ℝ)
  let H := fun (r : Fin k → ℕ) => ∏ i, ((r i).totient : ℝ)
  let z := fun n : ℕ => 1 / (n:ℝ)^(1+a)
  have hz : Summable z := Real.summable_one_div_nat_rpow.mpr (by linarith)
  have hR : 0 ≤ R := by unfold R radius; positivity
  have row (d : Fin k → ℕ) :
      |lambdaEps k N δ θ ε F d| ≤
        ∑ r ∈ D, if ∀ i, d i ∣ r i then P d * (M / H r) else 0 := by
    unfold lambdaEps
    rw [abs_mul, ← sum_filter, ← mul_sum]
    apply mul_le_mul _ _ (abs_nonneg _) (by unfold P; positivity)
    · rw [Finset.abs_prod]
      refine prod_le_prod (fun _ _ => abs_nonneg _) fun i _ => ?_
      rw [abs_mul, Nat.abs_cast]
      exact mul_le_of_le_one_left (by positivity) (by rw [← Int.cast_abs]; exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d i)))
    · refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun r _ => ?_)
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 / (∏ i, ((r i).totient : ℝ)))]
      exact (mul_le_mul_of_nonneg_left (hf _) (by positivity)).trans_eq (by unfold H; ring)
  have col (r : Fin k → ℕ) (hr : r ∈ D) :
      (∑ d ∈ D, if ∀ i, d i ∣ r i then P d * (M / H r) else 0) ≤
      M * R^(1+2*a) * ∏ i, z (r i) := by
    unfold D PG246Weights.domain tuples at hr
    obtain ⟨hr,hcop,hsq⟩ := mem_filter.mp hr
    obtain ⟨hr,hb⟩ := mem_filter.mp hr
    have pos (i) : 0 < r i := (mem_Icc.mp (Fintype.mem_piFinset.mp hr i)).1
    have hpp : 0 < P r := prod_pos fun i _ => Nat.cast_pos.mpr (pos i)
    have hph : 0 < H r := prod_pos fun i _ => Nat.cast_pos.mpr (Nat.totient_pos.mpr (pos i))
    have hpr : P r ≤ R := by
      unfold P
      rw [← Nat.cast_prod]
      exact (Nat.cast_le.mpr hb).trans (Nat.floor_le hR)
    have sm : (∑ d ∈ D with ∀ i, d i ∣ r i, P d) ≤ H r * (P r)^a := by
      calc
        _ ≤ ∑ d ∈ Fintype.piFinset (fun i => (r i).divisors), P d := by
          apply sum_le_sum_of_subset_of_nonneg
          · exact fun d hd => Fintype.mem_piFinset.mpr fun i => Nat.mem_divisors.mpr ⟨(mem_filter.mp hd).2 i,(pos i).ne'⟩
          · intros; unfold P; positivity
        _ = ∏ i, ∑ j ∈ (r i).divisors, (j:ℝ) :=
          (Finset.prod_univ_sum (fun i => (r i).divisors) (fun _ j => (j:ℝ))).symm
        _ ≤ ∏ i, ((r i).totient : ℝ) * (r i : ℝ)^a := by
          refine prod_le_prod (fun _ _ => by positivity) fun i _ => ?_
          have hdiv := Finset.dvd_prod_of_mem r (mem_univ i)
          refine cheap _ (hsq.squarefree_of_dvd hdiv) a fun p hmem => hp p ?_
          have hprime := Nat.prime_of_mem_primeFactors hmem
          by_contra! hle
          exact hprime.one_lt.ne' ((Nat.Coprime.coprime_dvd_left
            ((Nat.dvd_of_mem_primeFactors hmem).trans hdiv) hcop).eq_one_of_dvd
              (hprime.dvd_W_iff_le_D₀.mpr hle))
        _ = _ := by unfold H P; rw [prod_mul_distrib, prodpow]
    rw [← sum_filter, ← sum_mul]
    calc
      _ ≤ H r * (P r)^a * (M / H r) := mul_le_mul_of_nonneg_right sm (by positivity)
      _ = M * (P r)^(1+2*a) * ∏ i, z (r i) := by
        unfold z
        rw [prod_div_distrib, prod_const_one, ← prodpow _ r]
        change _ = M * (P r)^(1+2*a) * (1 / (P r)^(1+a))
        rw [show 1+2*a = a+(1+a) by ring, Real.rpow_add hpp]
        field_simp
      _ ≤ _ := by unfold z; gcongr
  unfold coeffNorm
  refine (sum_le_sum (s := D) fun d _ => row d).trans ?_
  rw [sum_comm]
  refine (sum_le_sum col).trans ?_
  rw [← mul_sum]
  have hz' : (∑ r ∈ D, ∏ i, z (r i)) ≤ (∑' n, z n)^k := by
    calc
      _ ≤ ∑ r ∈ Fintype.piFinset (fun _ : Fin k => Icc 1 ⌊R⌋₊), ∏ i, z (r i) := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro r hr
          unfold D PG246Weights.domain tuples at hr
          exact (mem_filter.mp (mem_filter.mp hr).1).1
        · intros; unfold z; positivity
      _ = (∑ n ∈ Icc 1 ⌊R⌋₊, z n)^k := by
        rw [← Finset.prod_univ_sum (fun _ : Fin k => Icc 1 ⌊R⌋₊) (fun _ n => z n)]
        simp
      _ ≤ _ := pow_le_pow_left₀ (by unfold z; positivity) (hz.sum_le_tsum _ (fun _ _ => by unfold z; positivity)) _
  exact (mul_le_mul_of_nonneg_left hz' (by positivity : 0 ≤ M * R^(1+2*a))).trans_eq (by unfold R z; ring)

theorem tendsto_pow_log_div_rpow (m : ℕ) (b : ℝ) (hb : 0 < b) :
    Tendsto (fun x : ℝ ↦ (Real.log x) ^ m / x ^ b) atTop (𝓝 0) := by
  have hbase : Tendsto (fun y : ℝ ↦ (Real.log y) ^ m / (1 * y + 0)) atTop (𝓝 0) :=
    Real.tendsto_pow_log_div_mul_add_atTop 1 0 m one_ne_zero
  simp only [one_mul, add_zero] at hbase
  have hcomp : Tendsto (fun x : ℝ ↦ (Real.log (x ^ b)) ^ m / (x ^ b)) atTop (𝓝 0) :=
    hbase.comp (tendsto_rpow_atTop hb)
  have key : Tendsto (fun x : ℝ ↦ b ^ m * ((Real.log x) ^ m / (x ^ b))) atTop (𝓝 0) :=
    hcomp.congr' <| by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      rw [Real.log_rpow hx, mul_pow]
      ring
  have hinv : Tendsto (fun x : ℝ ↦ (b ^ m)⁻¹ * (b ^ m * ((Real.log x) ^ m / (x ^ b))))
      atTop (𝓝 0) := by simpa using key.const_mul ((b ^ m)⁻¹)
  exact hinv.congr fun x ↦ by field_simp

/-- Eventually `(log x) ^ m ≤ x ^ b` for `b > 0`. -/
theorem eventually_pow_log_le_rpow (m : ℕ) (b : ℝ) (hb : 0 < b) :
    ∀ᶠ x : ℝ in atTop, (Real.log x) ^ m ≤ x ^ b := by
  have h1 : ∀ᶠ x : ℝ in atTop, (Real.log x) ^ m / x ^ b < 1 := by
    simpa using (tendsto_pow_log_div_rpow m b hb).eventually
      (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1))
  filter_upwards [h1, eventually_gt_atTop (0 : ℝ)] with x hx hx0
  rw [div_lt_one (Real.rpow_pos_of_pos hx0 b)] at hx
  exact hx.le

/-- Eventually `(log log N) ^ 2 ≤ log N`. -/
theorem eventually_loglog_sq_le_log :
    ∀ᶠ N : ℝ in atTop, (Real.log (Real.log N)) ^ 2 ≤ Real.log N := by
  have hbase : ∀ᶠ x : ℝ in atTop, (Real.log x) ^ 2 ≤ x := by
    filter_upwards [eventually_pow_log_le_rpow 2 1 (by norm_num)] with x hx
    simpa using hx
  exact Real.tendsto_log_atTop.eventually hbase

/-- Eventually `PrimeGaps.D₀ N ≤ log N` (using `log x ≤ x - 1` twice). -/
theorem eventually_D0_le_log : ∀ᶠ N : ℝ in atTop, PrimeGaps.D₀ N ≤ Real.log N := by
  have hv : ∀ᶠ N : ℝ in atTop, (1 : ℝ) ≤ Real.log (Real.log N) :=
    Real.tendsto_log_atTop.eventually (Real.tendsto_log_atTop.eventually_ge_atTop 1)
  filter_upwards [hv, Real.tendsto_log_atTop.eventually_ge_atTop (1 : ℝ)] with N hN hw
  have h1 : Real.log (Real.log (Real.log N)) ≤ Real.log (Real.log N) := by
    linarith [Real.log_le_sub_one_of_pos (lt_of_lt_of_le one_pos hN)]
  have h2 : Real.log (Real.log N) ≤ Real.log N := by
    linarith [Real.log_le_sub_one_of_pos (lt_of_lt_of_le one_pos hw)]
  exact h1.trans h2
namespace EuclideanSpace
open scoped PrimeGaps
open Metric
theorem scaledStdSimplex_subset_closedBall {k : ℕ} {s : ℝ} :
    𝓡(k, s) ⊆ closedBall 0 s := fun x hx ↦ by
  simp_rw [mem_closedBall_zero_iff, norm_eq, Real.norm_eq_abs, abs_of_nonneg (hx.1 _)]
  grw [sum_sq_le_sq_sum_of_nonneg fun i _ ↦ hx.1 i]
  simpa [Real.sqrt_sq_eq_abs, abs_of_nonneg (sum_nonneg fun i _ ↦ hx.1 i)] using hx.2

theorem isClosed_scaledStdSimplex {k : ℕ} {s : ℝ} : IsClosed (𝓡(k, s)) := by
  rw [scaledStdSimplex, Set.ofPred_and, Set.ofPred_forall]
  refine .inter (isClosed_iInter fun _ ↦ isClosed_le ?_ ?_) <| isClosed_le ?_ ?_ <;> fun_prop

theorem isCompact_scaledStdSimplex {k : ℕ} {s : ℝ} : IsCompact (𝓡(k, s)) :=
  isCompact_of_isClosed_isBounded isClosed_scaledStdSimplex <|
    isBounded_closedBall.subset scaledStdSimplex_subset_closedBall

end EuclideanSpace

theorem solution (ε θ δ : ℝ) (he : 0 ≤ ε) (ht : 0 < θ)
    (hr : 1 + ε < 1 / θ) (hd : δ ∈ Set.Ioo (0 : ℝ) (θ / 2))
    (F : EuclideanSpace ℝ (Fin 50) → ℝ) (hf : Continuous F)
    (hs : Function.support F ⊆ enlargedSimplex 50 ε) :
    ∃ B T : ℝ, ∀ N : ℕ, T ≤ (N : ℝ) →
      PG246Weights.coeffNorm 50 N δ θ ε F ^ 2 ≤
        B * PG246Weights.scale 50 N δ θ / D₀ (N : ℝ) := by
  have hc : IsCompact (enlargedSimplex 50 ε) := EuclideanSpace.isCompact_scaledStdSimplex
  obtain ⟨M, hM⟩ := hc.exists_bound_of_continuousOn hf.continuousOn
  have hb : ∀ x, |F x| ≤ |M| := by
    intro x
    by_cases hz : F x = 0
    · simp [hz]
    · simpa only [Real.norm_eq_abs] using (hM x (hs hz)).trans (le_abs_self _)
  let b := (θ/2 - δ)*(1+ε)
  have he' : 0 < 1+ε := by linarith
  have hb0 : 0 < b := mul_pos (sub_pos.mpr hd.2) he'
  have hb1 : 2*b < 1 := by
    have := (lt_div_iff₀ ht).mp hr
    unfold b
    nlinarith [mul_pos hd.1 he']
  let a := (1-2*b)/8
  have ha : 0 < a := by unfold a; linarith
  let c := b*(1+2*a)*2
  have hsmall : 0 < 1-c := by
    unfold c
    have : 8*a = 1-2*b := by unfold a; ring
    nlinarith [mul_lt_mul_of_pos_right hb1 ha]
  let K := |M| * (∑' n : ℕ, 1 / (n:ℝ)^(1+a))^50
  have hlim : Tendsto (fun n : ℕ => D₀ n) atTop atTop :=
    (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp
      Real.tendsto_log_atTop)).comp tendsto_natCast_atTop_atTop
  have hl : Tendsto (fun n : ℕ => Real.log (radius n δ θ)) atTop atTop :=
    Real.tendsto_log_atTop.comp ((tendsto_rpow_atTop (sub_pos.mpr hd.2)).comp tendsto_natCast_atTop_atTop)
  obtain ⟨U,hu⟩ := eventually_atTop.mp ((tendsto_rpow_atTop ha).eventually_ge_atTop (4:ℝ))
  have ev : ∀ᶠ N : ℕ in atTop, coeffNorm 50 N δ θ ε F ^ 2 ≤
      K^2 * scale 50 N δ θ / D₀ N := by
    filter_upwards [hlim.eventually_ge_atTop U, hlim.eventually_gt_atTop 0,
      hl.eventually_ge_atTop 1, (eventually_pow_log_le_rpow 52 (1-c) hsmall).natCast_atTop,
      lem_W_size, eventually_loglog_sq_le_log.natCast_atTop,
      eventually_D0_le_log.natCast_atTop, (eventually_gt_atTop (1:ℝ)).natCast_atTop]
      with N hU hD hL hpoly hw hll hdl hn
    have hn0 := lt_trans zero_lt_one hn
    have hw0 : (0:ℝ) < (W N : ℝ) := by exact_mod_cast PrimeGaps.W_pos
    have hlog : 0 < Real.log N := Real.log_pos hn
    have hmain : (N:ℝ)^c * D₀ N * (W N:ℝ)^51 ≤ (N:ℝ) := by
      calc
        _ ≤ (N:ℝ)^c * Real.log N * (Real.log N)^51 := by have hw' := hw.trans hll; gcongr
        _ = (N:ℝ)^c * (Real.log N)^52 := by rw [mul_assoc, ← pow_succ']
        _ ≤ (N:ℝ)^c * (N:ℝ)^(1-c) := by gcongr
        _ = _ := by rw [← Real.rpow_add hn0, show c+(1-c) = 1 by ring, Real.rpow_one]
    have hest := norm_bd (N := N) δ θ ε a |M| ha (abs_nonneg _) F hb (fun p h => hu _ (hU.trans h.le))
    have hnorm0 : 0 ≤ coeffNorm 50 N δ θ ε F := sum_nonneg fun _ _ => abs_nonneg _
    have hsquare : coeffNorm 50 N δ θ ε F ^ 2 ≤ K^2 * (N:ℝ)^c := by
      refine (pow_le_pow_left₀ hnorm0 hest 2).trans_eq ?_
      rw [mul_pow]
      congr 1
      unfold radius
      rw [← Real.rpow_mul hn0.le, ← Real.rpow_mul hn0.le, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le] <;> simp [c,b,mul_comm]
    refine hsquare.trans ?_
    unfold scale
    rw [le_div_iff₀ hD, ← mul_div_assoc, le_div_iff₀ (pow_pos hw0 _)]
    calc
      _ = K^2 * ((N:ℝ)^c * D₀ N * (W N:ℝ)^51) := by ring
      _ ≤ K^2 * (N:ℝ) := mul_le_mul_of_nonneg_left hmain (sq_nonneg _)
      _ ≤ _ := by
        have h1 := one_le_pow₀ (PrimeGaps.one_le_totient_W (N := N)) (n := 50)
        have h2 := one_le_pow₀ hL (n := 50)
        exact mul_le_mul_of_nonneg_left
          ((le_mul_of_one_le_left hn0.le h1).trans (le_mul_of_one_le_right (by positivity) h2)) (sq_nonneg _)
  obtain ⟨T,ht'⟩ := eventually_atTop.mp ev
  exact ⟨K^2,T,fun N hN => ht' N (by exact_mod_cast hN)⟩
