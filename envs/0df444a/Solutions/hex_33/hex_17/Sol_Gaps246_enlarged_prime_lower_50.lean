-- Prove2me | solution 1 for Gaps246.enlarged_prime_lower_50
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T06:41:44.216411+00:00
-- url     : https://prove2.me/submissions/0a6e0fec-5c1f-4a5d-a19e-029fcfd5d023

import Theorems.hex_63.hex_8d.Thm_Gaps246_prime_pair_comparison
import Theorems.hex_15.hex_26.Thm_Gaps246_partial_coeff_bound
import Theorems.hex_0b.hex_b4.Thm_Gaps246_short_pair_modulus
import Theorems.hex_ca.hex_ee.Thm_Gaps246_prime_pair_distribution_50
import Theorems.hex_86.hex_62.Thm_Gaps246_prime_pair_main_lower_50
import Theorems.hex_a4.hex_ce.Thm_Gaps246_primorial_reciprocal_totient_discrepancy
import Definitions.hex_82.hex_8e.Def_PG246_PrimePairs
import Definitions.hex_26.hex_02.Def_PG246_EnlargedWeights
import Definitions.hex_06.hex_0b.Def_BoundedPrimeGap_definitions_v2
import Definitions.hex_65.hex_9e.Def_PG246_SieveSums
import Definitions.hex_07.hex_95.Def_PG246_Distribution
import Definitions.hex_b6.hex_b1.Def_PG246_Simplex
open PrimeGaps Finset Gaps246 MeasureTheory
open scoped PrimeGaps.sieveModulus
open PG246Weights

open Filter
open scoped Topology PrimeGaps
/- Auxiliary compactness and logarithm estimates adapted from
Axiom Math PrimeGapsLib (Apache 2.0). -/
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
set_option maxHeartbeats 2800000 in
set_option maxRecDepth 4000 in
theorem solution
    (h : Fin 50 → ℕ) (hm : StrictMono h)
    (ha : Finset.Admissible (Finset.image h Finset.univ))
    (ε θ : ℝ) (he : 0 ≤ ε) (he1 : ε ≤ 1) (ht : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hh : θ < 1 / 2) (hr : 1 + ε < 1 / θ)
    (F : EuclideanSpace ℝ (Fin 50) → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) F)
    (hs : Function.support F ⊆ enlargedSimplex 50 ε)
    (δ : ℝ) (hd : δ ∈ Set.Ioo (0 : ℝ) (θ / 2))
    (hLD : Nat.HasLevelOfDistribution Set.univ θ 1) (τ : ℝ) (hτ : 0 < τ) :
    ∃ L B T : ℝ, (θ / 2 - δ) * (∑ m, jEps 50 ε m F) - τ < L ∧
    ∀ N : ℕ, T ≤ (N : ℝ) → ∀ v : ZMod (W N),
      (∀ i, ((v.val : ℤ) + h i).gcd (W N) = 1) →
      PG246Weights.scale 50 N δ θ * L - B * PG246Weights.scale 50 N δ θ / D₀ (N : ℝ) ≤
        S₂ h (PG246Weights.lambdaEps 50 N δ θ ε F) N v := by
  classical
  obtain ⟨L,B,T,hL,hmain⟩ := Gaps246.prime_pair_main_lower_50 ε θ he he1 ht hh hr F hf hs δ hd τ hτ
  obtain ⟨C,T₁,hC,herr⟩ := Gaps246.prime_pair_distribution_50 h hm ha ε θ he he1 ht hh hr δ hd hLD
  obtain ⟨T₂,hmod⟩ := Gaps246.short_pair_modulus (k := 50) δ θ ε hd.1
  have hc : IsCompact (enlargedSimplex 50 ε) := EuclideanSpace.isCompact_scaledStdSimplex
  obtain ⟨M, hM⟩ := hc.exists_bound_of_continuousOn hf.continuous.continuousOn
  have hb : ∀ x, |F x| ≤ |M| := by
    intro x
    by_cases hz : F x = 0
    · simp [hz]
    · simpa only [Real.norm_eq_abs] using (hM x (hs hz)).trans (le_abs_self _)
  let K := |M| * 22^100
  have hK : 0 ≤ K := by unfold K; positivity
  have hlim : Tendsto (fun n : ℕ => D₀ n) atTop atTop :=
    (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop)).comp tendsto_natCast_atTop_atTop
  have hlog : Tendsto (fun n : ℕ => Real.log (radius n δ θ)) atTop atTop :=
    Real.tendsto_log_atTop.comp ((tendsto_rpow_atTop (sub_pos.mpr hd.2)).comp tendsto_natCast_atTop_atTop)
  have hevent : ∀ᶠ N : ℕ in atTop, ∀ v : ZMod (W N),
      (∀ i, ((v.val : ℤ) + h i).gcd (W N) = 1) →
      PG246Weights.scale 50 N δ θ * L - (B+3*K^2*C) * PG246Weights.scale 50 N δ θ / D₀ N ≤
        S₂ h (lambdaEps 50 N δ θ ε F) N v := by
    filter_upwards [hlim.eventually_ge_atTop 2, hlog.eventually_ge_atTop 1,
      (eventually_gt_atTop (1:ℝ)).natCast_atTop,lem_W_size, eventually_loglog_sq_le_log.natCast_atTop,
      eventually_D0_le_log.natCast_atTop,(eventually_ge_atTop T).natCast_atTop,
      (eventually_ge_atTop T₁).natCast_atTop,(eventually_ge_atTop T₂).natCast_atTop]
      with N hD hR hn hw hll hdl ht0 ht1 ht2
    intro v hv
    have hW : (W N:ℝ) ≤ Real.log N := hw.trans hll
    have hW0 : (0:ℝ) < W N := Nat.cast_pos.mpr W_pos
    have hn0 := lt_trans zero_lt_one hn
    have hl := Real.log_pos hn
    have hd0 : 0 < D₀ N := by linarith
    have hr' : ⌊radius N δ θ ^ (1+ε)⌋₊ ≤ N := by
      have h' : (θ/2-δ)*(1+ε) ≤ 1 := by
        have h1 := (lt_div_iff₀ ht.1).mp hr
        nlinarith [mul_pos hd.1 (show 0 < 1+ε by linarith)]
      unfold radius
      rw [← Real.rpow_mul hn0.le]
      have hlt := Real.rpow_le_rpow_of_exponent_le hn.le h'
      rw [Real.rpow_one] at hlt
      exact Nat.floor_le_of_le hlt
    let A := ∑ n ∈ Icc 1 N with n.Coprime (W N), 1 / (n.totient:ℝ)
    have hA0 : 0 ≤ A := by unfold A; positivity
    have hA : A ≤ 22 * Real.log N := by
      let q := ⌊D₀ N⌋₊
      have hq : 2 ≤ q := Nat.le_floor (by norm_num; exact hD)
      have hq' : (2:ℝ) ≤ q := by exact_mod_cast hq
      let V := ((W N).totient:ℝ) / W N * Real.log N
      have hh' : |A - V| ≤ 2*V/q + 20*(W N:ℝ) :=
        Gaps246.primorial_reciprocal_totient_discrepancy q N hq (by exact_mod_cast hn.le)
      have hv' : V ≤ Real.log N := mul_le_of_le_one_left hl.le
        ((div_le_one hW0).mpr (Nat.cast_le.mpr (Nat.totient_le _)))
      have hx : 2*V/q ≤ Real.log N := by
        rw [div_le_iff₀ (by linarith : 0 < (q:ℝ))]
        nlinarith
      linarith [(abs_le.mp hh').2]
    let J := K * (Real.log N)^100
    have hj : 0 ≤ J := by unfold J; positivity
    have aux (U : Finset (Fin 50 → ℕ)) (hu : U ⊆ PG246Weights.domain 50 N δ θ ε)
        (d) (hd' : d ∈ PG246Weights.domain 50 N δ θ ε) :
        |partialCoeff N δ θ F U d| ≤ J := by
      refine (Gaps246.partial_coeff_bound δ θ ε |M| F hb hr' U hu d hd').trans ?_
      change |M| * A^100 ≤ _
      unfold J K
      rw [mul_assoc, ← mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hA0 hA _) (by positivity)
    have coeff (m : Fin 50) (d) (hd' : d ∈ shortDomain N δ θ ε m)
        (e) (he' : e ∈ primeDomain N δ θ ε m) :
        |pairCoeff N δ θ ε m F d e| ≤ 3*K^2 * (Real.log N)^200 := by
      have h1 : |retained N δ θ ε m F d| ≤ J :=
        aux _ (filter_subset _ _) _ (mem_filter.mp (mem_filter.mp hd').1).1
      have h2 : |lambdaEps 50 N δ θ ε F e| ≤ J := aux _ (Subset.refl _) _ (mem_filter.mp he').1
      have h3 : |if e ∈ shortDomain N δ θ ε m then retained N δ θ ε m F e else 0| ≤ J := by
        split
        · exact aux _ (filter_subset _ _) _ (mem_filter.mp he').1
        · simpa using hj
      unfold pairCoeff
      rw [abs_mul]
      refine (mul_le_mul h1 (abs_sub _ _) (abs_nonneg _) hj).trans ?_
      rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
      refine (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left h2 (by norm_num : (0:ℝ) ≤ 2)) h3) hj).trans_eq ?_
      unfold J; ring
    have he' := herr N ht1 (hmod N ht2) v hv
    have hscl : (N:ℝ) / Real.log N ^ 52 ≤ PG246Weights.scale 50 N δ θ / D₀ N := by
      unfold PG246Weights.scale
      rw [div_div]
      have hden : (W N:ℝ)^51 * D₀ N ≤ Real.log N ^ 52 := by
        rw [show (52:ℕ) = 51+1 by rfl, pow_succ (Real.log N) 51]
        exact mul_le_mul (pow_le_pow_left₀ hW0.le hW _) hdl hd0.le (by positivity)
      have hnum : (N:ℝ) ≤ ((W N).totient:ℝ)^50 * N * Real.log (radius N δ θ)^50 := by
        have h1 := one_le_pow₀ (PrimeGaps.one_le_totient_W (N := N)) (n := 50)
        exact (le_mul_of_one_le_left hn0.le h1).trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hR))
      exact (div_le_div_of_nonneg_left hn0.le (by positivity) hden).trans (div_le_div_of_nonneg_right hnum (by positivity))
    have hcost : 3*K^2 * (Real.log N)^200 * primeError h N v δ θ ε ≤
        3*K^2*C * PG246Weights.scale 50 N δ θ / D₀ N := by
      refine (mul_le_mul_of_nonneg_left he' (by positivity : 0 ≤ 3*K^2 * (Real.log N)^200)).trans ?_
      rw [mul_div_assoc (3*K^2*C)]
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hscl (by positivity : 0 ≤ 3*K^2*C))
      field_simp
      <;> ring
    refine le_trans ?_ (Gaps246.prime_pair_comparison h v δ θ ε F hr' _ coeff)
    rw [add_mul,add_div,← sub_sub]
    exact sub_le_sub (hmain N ht0) hcost
  obtain ⟨T',ht'⟩ := eventually_atTop.mp hevent
  exact ⟨L,B+3*K^2*C,T',hL,fun N hN => ht' N (by exact_mod_cast hN)⟩
