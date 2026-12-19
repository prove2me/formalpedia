-- Prove2me | solution 1 for Gaps246.partial_coeff_bound
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T06:38:28.694216+00:00
-- url     : https://prove2.me/submissions/3b4d38c4-db08-4485-a11e-77ab84563f51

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
set_option maxHeartbeats 1500000 in
theorem solution {k N : ℕ} (δ θ ε M : ℝ) (F : EuclideanSpace ℝ (Fin k) → ℝ)
    (hf : ∀ x, |F x| ≤ M) (hr : ⌊radius N δ θ ^ (1+ε)⌋₊ ≤ N)
    (U : Finset (Fin k → ℕ)) (hu : U ⊆ PG246Weights.domain k N δ θ ε)
    (d : Fin k → ℕ) (hd : d ∈ PG246Weights.domain k N δ θ ε) :
    |partialCoeff N δ θ F U d| ≤ M *
      (∑ n ∈ Icc 1 N with n.Coprime (W N), 1 / (n.totient : ℝ)) ^ (2*k) := by
  classical
  let T := (Icc 1 N).filter (fun n => n.Coprime (W N))
  let a := fun n : ℕ => 1 / (n.totient:ℝ)
  let A := ∑ n ∈ T, a n
  have ha : 0 ≤ A := by unfold A a; positivity
  have hm := (abs_nonneg _).trans (hf 0)
  have incl (r) (h : r ∈ PG246Weights.domain k N δ θ ε) (i) : r i ∈ T := by
    unfold PG246Weights.domain tuples at h
    obtain ⟨h,hc,_⟩ := mem_filter.mp h
    have hh := mem_Icc.mp (Fintype.mem_piFinset.mp (mem_filter.mp h).1 i)
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hh.1,hh.2.trans hr⟩,hc.coprime_dvd_left (dvd_prod_of_mem _ (mem_univ i))⟩
  have down (m n : ℕ) (hn : n ∈ T) (h : m ∣ n) : m ∈ T := by
    obtain ⟨h1,h2⟩ := mem_filter.mp hn
    obtain ⟨h3,h4⟩ := mem_Icc.mp h1
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos h h3,(Nat.le_of_dvd h3 h).trans h4⟩,h2.coprime_dvd_left h⟩
  have hpos (n) (hn : n ∈ T) : 0 < (n.totient:ℝ) :=
    Nat.cast_pos.mpr (Nat.totient_pos.mpr (mem_Icc.mp (mem_filter.mp hn).1).1)
  have ratio (n) (hn : n ∈ T) : (n:ℝ)/n.totient ≤ A := by
    have ht := hpos n hn
    have hsum : (∑ j ∈ n.divisors, (((n/j).totient):ℝ)) = n := by
      rw [← Nat.cast_sum,Nat.sum_div_divisors,Nat.sum_totient]
    calc
      _ = ∑ j ∈ n.divisors, ((n/j).totient:ℝ)/n.totient := by rw [← sum_div,hsum]
      _ ≤ ∑ j ∈ n.divisors, a j := by
        refine sum_le_sum fun j hj => ?_
        have h := Nat.dvd_of_mem_divisors hj
        have hle := Nat.totient_super_multiplicative (n/j) j
        rw [Nat.div_mul_cancel h] at hle
        unfold a
        rw [div_le_div_iff₀ ht (hpos j (down j n hn h)),one_mul]
        exact_mod_cast hle
      _ ≤ A := sum_le_sum_of_subset_of_nonneg (fun j hj => down j n hn (Nat.dvd_of_mem_divisors hj)) (by intros; unfold a; positivity)
  let E := U.filter (fun r => ∀ i, d i ∣ r i)
  let q := fun r : Fin k → ℕ => fun i => r i / d i
  have hq (r) (h : r ∈ E) (i) : d i * q r i = r i := Nat.mul_div_cancel' ((mem_filter.mp h).2 i)
  have hqt (r) (h : r ∈ E) (i) : q r i ∈ T :=
    down _ _ (incl _ (hu (mem_filter.mp h).1) i) (Nat.div_dvd_of_dvd ((mem_filter.mp h).2 i))
  have hi : Set.InjOn q E := by
    intro x hx y hy he
    funext i
    rw [← hq x hx i, ← hq y hy i, he]
  let P := fun r : Fin k → ℕ => ∏ i, a (r i)
  have hP : (∑ r ∈ E, P (q r)) ≤ A^k := by
    rw [← sum_image hi]
    refine le_trans (b := ∑ r ∈ Fintype.piFinset (fun _ : Fin k => T), P r) ?_ ?_
    · apply sum_le_sum_of_subset_of_nonneg
      · intro x hx
        obtain ⟨r,h,rfl⟩ := mem_image.mp hx
        exact Fintype.mem_piFinset.mpr (hqt r h)
      · intros; unfold P a; positivity
    · unfold P
      rw [← prod_univ_sum (fun _ : Fin k => T) (fun _ n => a n),prod_const,card_univ,Fintype.card_fin]
  have hb (r) (h : r ∈ E) : (∏ i, (d i:ℝ)) * P r ≤ A^k * P (q r) := by
    have hc : A^k = ∏ _i : Fin k, A := by simp
    rw [hc]
    unfold P
    rw [← prod_mul_distrib,← prod_mul_distrib]
    refine prod_le_prod (by intros; unfold a; positivity) fun i _ => ?_
    have ht := Nat.totient_super_multiplicative (d i) (q r i)
    rw [hq r h i] at ht
    have ht1 := hpos _ (incl d hd i)
    have ht2 := hpos _ (hqt r h i)
    unfold a
    calc
      _ ≤ (d i:ℝ) * (1 / ((d i).totient * ((q r i).totient:ℝ))) :=
        mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (mul_pos ht1 ht2) (by exact_mod_cast ht)) (by positivity)
      _ = (d i:ℝ)/(d i).totient * (1/((q r i).totient:ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (ratio _ (incl d hd i)) (by positivity)
  unfold partialCoeff
  rw [abs_mul]
  have hm' : |∏ i, ((ArithmeticFunction.moebius (d i):ℝ) * d i)| ≤ ∏ i, (d i:ℝ) := by
    rw [abs_prod]
    refine prod_le_prod (fun _ _ => abs_nonneg _) fun i _ => ?_
    rw [abs_mul,Nat.abs_cast]
    exact mul_le_of_le_one_left (by positivity) (by rw [← Int.cast_abs]; exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d i)))
  refine (mul_le_mul hm' (abs_sum_le_sum_abs _ _) (abs_nonneg _) (by positivity)).trans ?_
  rw [mul_sum]
  refine le_trans (b := ∑ r ∈ E, M * (A^k * P (q r))) ?_ ?_
  · refine sum_le_sum fun r h => ?_
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 1 / ∏ i, ((r i).totient:ℝ))]
    have hp : (1 / ∏ i, ((r i).totient:ℝ)) = P r := by unfold P a; rw [prod_div_distrib,prod_const_one]
    rw [hp,← mul_assoc,mul_comm _ (|_|)]
    exact mul_le_mul (hf _) (hb r h) (by unfold P a; positivity) hm
  · rw [← mul_sum, ← mul_sum]
    change _ ≤ M * A^(2*k)
    rw [two_mul,pow_add]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hP (by positivity)) hm
