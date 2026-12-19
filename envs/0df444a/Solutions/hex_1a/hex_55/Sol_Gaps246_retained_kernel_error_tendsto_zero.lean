-- Prove2me | solution 1 for Gaps246.retained_kernel_error_tendsto_zero
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T07:49:43.887831+00:00
-- url     : https://prove2.me/submissions/d079d6fc-d387-469a-969b-7f1f1fab4e4f

import Theorems.hex_11.hex_cf.Thm_Gaps246_retained_kernel_product_bound
import Theorems.hex_95.hex_e0.Thm_Gaps246_prime_grid_cumulative
import Mathlib
import Definitions.hex_44.hex_f3.Def_PG246_PrimeKernel
import Definitions.hex_51.hex_d9.Def_PG246_PrimeGrid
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
/- Simplex compactness adapted from Axiom Math, PrimeGapsLib (Apache 2.0). -/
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
private lemma prodBound (s : Finset ℕ) (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i)
    (hs : ∑ i ∈ s, f i ≤ 1/2) :
    (∏ i ∈ s, (1+f i))-1 ≤ 2 * ∑ i ∈ s, f i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [sum_insert ha] at hs
    rw [prod_insert ha,sum_insert ha]
    have h := ih (by linarith [hf a])
    have h' : (∏ i ∈ s, (1+f i)) ≤ 2 := by linarith [hf a]
    nlinarith [mul_le_mul_of_nonneg_left h' (hf a)]

private lemma euler (X q : ℕ) (hq : 31212 ≤ q) :
    (∏ p ∈ Icc 1 X with p.Prime ∧ p.Coprime (primorial q),
      (1+3*(((50:ℕ):ℝ)+1)^2/((p:ℝ)-1)^2))-1 ≤ 31212 / (q:ℝ) := by
  have hq0 : 0 < (q:ℝ) := by positivity
  have tel (Y : ℕ) (hy : q ≤ Y) :
      (∑ p ∈ Ioc q Y, (1 / ((p:ℝ)-1) - 1 / (p:ℝ))) = 1 / (q:ℝ) - 1 / (Y:ℝ) := by
    induction Y, hy using Nat.le_induction with
    | base => simp
    | succ y hy ih =>
      rw [show Ioc q (y+1) = insert (y+1) (Ioc q y) by ext; simp; omega, sum_insert (by simp),ih]
      push_cast
      rw [add_sub_cancel_right]
      ring
  have htail : (∑ p ∈ Ioc q X, (1 / ((p:ℝ)-1) - 1 / (p:ℝ))) ≤ 1 / (q:ℝ) := by
    by_cases h : q ≤ X
    · rw [tel X h]; exact sub_le_self _ (by positivity)
    · rw [Ioc_eq_empty_of_le (by omega : X ≤ q), sum_empty]; positivity
  let P := (Icc 1 X).filter (fun p => p.Prime ∧ p.Coprime (primorial q))
  let f := fun p : ℕ => 3*(((50:ℕ):ℝ)+1)^2/((p:ℝ)-1)^2
  have hs : P ⊆ Ioc q X := by
    intro p hp
    obtain ⟨hb,hpr,hc⟩ := mem_filter.mp hp
    exact mem_Ioc.mpr ⟨lt_of_not_ge (fun h => hpr.one_lt.ne' (hc.eq_one_of_dvd (hpr.dvd_primorial_iff.mpr h))), (mem_Icc.mp hb).2⟩
  have hb : ∑ p ∈ P, f p ≤ 15606 / (q:ℝ) := by
    calc
      _ ≤ ∑ p ∈ Ioc q X, f p := sum_le_sum_of_subset_of_nonneg hs (by intros; unfold f; positivity)
      _ ≤ 15606 * ∑ p ∈ Ioc q X, (1 / ((p:ℝ)-1) - 1 / (p:ℝ)) := by
        rw [mul_sum]
        refine sum_le_sum fun p hp => ?_
        have h1 := (mem_Ioc.mp hp).1
        have h2 : (2:ℝ) ≤ p := by exact_mod_cast (show 2 ≤ p by omega)
        have h3 : 0 < (p:ℝ)-1 := by linarith
        have h4 : 0 < (p:ℝ) := by linarith
        unfold f
        push_cast
        field_simp
        nlinarith
      _ ≤ _ := (mul_le_mul_of_nonneg_left htail (by norm_num : (0:ℝ) ≤ 15606)).trans_eq (by ring)
  have hqr : (31212:ℝ) ≤ q := by exact_mod_cast hq
  have hhalf : 15606 / (q:ℝ) ≤ 1/2 := (div_le_iff₀ hq0).mpr (by linarith)
  exact (prodBound P f (fun _ => by unfold f; positivity) (hb.trans hhalf)).trans
    ((mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring))

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2200000 in
theorem solution
    (ε θ : ℝ) (he : 0 ≤ ε) (he1 : ε ≤ 1) (ht : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hh : θ < 1 / 2) (hr : 1 + ε < 1 / θ)
    (F : EuclideanSpace ℝ (Fin 50) → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) F)
    (hs : Function.support F ⊆ enlargedSimplex 50 ε)
    (δ : ℝ) (hd : δ ∈ Set.Ioo (0 : ℝ) (θ / 2))
    : let I := fun (m : Fin 50) (p : ℝ) (x y : Option (Fin 50)) =>
        if stripM m x = stripM m y then
          if stripM m x = none then 1 / (localPhi p x * localPhi p y) else 1 / (p-1)
        else 0
      Tendsto (fun N : ℕ =>
        (primeForm 50 N δ θ ε F - profileForm 50 N δ θ ε F I) / gridScale N δ θ ^ 51)
        atTop (𝓝 0) := by
  classical
  intro I
  have hc : IsCompact (enlargedSimplex 50 ε) := EuclideanSpace.isCompact_scaledStdSimplex
  obtain ⟨M, hM⟩ := hc.exists_bound_of_continuousOn hf.continuous.continuousOn
  have hM' : ∀ x, |F x| ≤ |M| := by
    intro x
    by_cases hz : F x = 0
    · simp [hz]
    · simpa only [Real.norm_eq_abs] using (hM x (hs hz)).trans (le_abs_self _)
  have hlim : Tendsto (fun n : ℕ => D₀ n) atTop atTop :=
    (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp
      Real.tendsto_log_atTop)).comp tendsto_natCast_atTop_atTop
  let S := fun N => ∑ a ∈ gridAxis N δ θ ε, 1 / (a.totient:ℝ)
  let g := fun N => gridScale N δ θ
  have ha : Tendsto (fun N => S N / g N) atTop (𝓝 (1+ε)) :=
    Gaps246.prime_grid_cumulative δ θ (1+ε) (sub_pos.mpr hd.2) (by linarith)
  have hz : Tendsto (fun N : ℕ => 62424 / D₀ N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlim
  have htop : Tendsto (fun N : ℕ => (50:ℝ)*(2*|M|^2*|S N / g N|^51)*(62424 / D₀ N)) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      ((tendsto_const_nhds (x := (50:ℝ))).mul
        ((tendsto_const_nhds (x := 2*|M|^2)).mul (ha.abs.pow 51))).mul hz
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ htop
  filter_upwards [hlim.eventually_ge_atTop 62424] with N hn
  let d := D₀ (N:ℝ)
  let q := ⌊d⌋₊
  let X := ⌊radius N δ θ ^ (1+ε)⌋₊
  have hd' : 62424 ≤ d := hn
  have hd0 : 0 < d := by linarith
  have hq : 31212 ≤ q := Nat.le_floor (by norm_num; linarith)
  have hq0 : 0 < (q:ℝ) := by positivity
  have hq' : d ≤ 2*(q:ℝ) := by
    have hlt : d < (q:ℝ) + 1 := Nat.lt_floor_add_one _
    linarith
  let P := primeSet N δ θ ε
  have eq : P = (Icc 1 X).filter (fun p => p.Prime ∧ p.Coprime (primorial q)) := by
    change ((Icc 1 X).filter (fun p => p.Coprime (primorial q))).filter Nat.Prime = _
    ext; simp [and_comm,and_left_comm,and_assoc]
  have hE : (∏ p : P, (1+3*(((50:ℕ):ℝ)+1)^2/((p.val:ℝ)-1)^2))-1 ≤ 62424/d := by
    rw [Finset.prod_coe_sort P (fun p : ℕ => 1+3*(((50:ℕ):ℝ)+1)^2/((p:ℝ)-1)^2),eq]
    refine (euler X q hq).trans ?_
    rw [div_le_div_iff₀ hq0 hd0]
    linarith
  have hS : 0 ≤ S N := sum_nonneg fun _ _ => by positivity
  have main := Gaps246.retained_kernel_product_bound 50 N δ θ ε |M| F (abs_nonneg _) hM'
  dsimp only at main
  rw [Real.dist_eq,sub_zero,abs_div,abs_pow]
  refine (div_le_div_of_nonneg_right main (by positivity)).trans ?_
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hE
    (show 0 ≤ ((50:ℕ):ℝ)*(2*|M|^2*S N^(50+1)) by positivity)) (by positivity)).trans_eq ?_
  rw [abs_div,abs_of_nonneg hS,div_pow]
  change ((50:ℕ):ℝ)*(2*|M|^2*S N^(50+1))*(62424/d)/|g N|^51 =
    50*(2*|M|^2*(S N^51/|g N|^51))*(62424/d)
  push_cast
  ring
