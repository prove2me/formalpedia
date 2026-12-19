-- Prove2me | solution 1 for Gaps246.short_pair_modulus
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T06:38:35.398367+00:00
-- url     : https://prove2.me/submissions/44c8da37-1913-4c3e-a670-feebacbf9d0b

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
theorem solution {k : ℕ} (δ θ ε : ℝ) (hd : 0 < δ) :
    ∃ T : ℝ, ∀ N : ℕ, T ≤ (N:ℝ) → ∀ m : Fin k,
      ∀ d ∈ shortDomain N δ θ ε m, ∀ e ∈ primeDomain N δ θ ε m,
        (pairMod N d e : ℝ) ≤ (N:ℝ)^θ := by
  classical
  have he : ∀ᶠ N : ℕ in Filter.atTop, ∀ m : Fin k,
      ∀ d ∈ shortDomain N δ θ ε m, ∀ e ∈ primeDomain N δ θ ε m,
        (pairMod N d e : ℝ) ≤ (N:ℝ)^θ := by
    have hu := Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
    simp only [one_mul,add_zero] at hu
    have hm := (hu.comp Real.tendsto_log_atTop).eventually (gt_mem_nhds (show (0:ℝ)<2*δ by positivity))
    filter_upwards [lem_W_size,hm.natCast_atTop,(Filter.eventually_gt_atTop (1:ℝ)).natCast_atTop] with N hw hp hn
    have hn0 := lt_trans zero_lt_one hn
    have hl := Real.log_pos hn
    have hw' : (W N:ℝ) ≤ (N:ℝ)^(2*δ) := by
      have hh := (div_lt_iff₀ hl).mp hp
      exact hw.trans (hh.le.trans ((Real.log_rpow hn0 (2*δ)) ▸
        (Real.log_le_self (Real.rpow_nonneg hn0.le (2*δ))) : 2*δ*Real.log N ≤ (N:ℝ)^(2*δ)))
    intro m d hdm e hem
    have hd' := (mem_filter.mp hdm).2
    have he' : (∏ i, (e i:ℝ)) ≤ radius N δ θ ^ (1+ε) := by
      have h := (mem_filter.mp hem).1
      unfold PG246Weights.domain tuples at h
      rw [← Nat.cast_prod]
      exact (Nat.cast_le.mpr (mem_filter.mp (mem_filter.mp h).1).2).trans
        (Nat.floor_le (Real.rpow_nonneg (by unfold radius; positivity) _))
    have hr : 0 < radius N δ θ := by unfold radius; positivity
    unfold pairMod
    rw [Nat.cast_mul,Nat.cast_prod]
    calc
      _ ≤ (N:ℝ)^(2*δ) * ∏ i, (d i:ℝ)*(e i:ℝ) := by
        refine mul_le_mul hw' (prod_le_prod (by intros; positivity) fun i _ => ?_) (by positivity) (by positivity)
        have hh (r : Fin k → ℕ) (h : r ∈ primeDomain N δ θ ε m) : 0 < r i := by
          have h1 := (mem_filter.mp h).1
          unfold PG246Weights.domain tuples at h1
          exact (mem_Icc.mp (Fintype.mem_piFinset.mp (mem_filter.mp (mem_filter.mp h1).1).1 i)).1
        exact_mod_cast Nat.le_of_dvd (Nat.mul_pos (hh d (mem_filter.mp hdm).1) (hh e hem)) (Nat.lcm_dvd_mul _ _)
      _ ≤ (N:ℝ)^(2*δ) * (radius N δ θ ^ (1-ε) * radius N δ θ ^ (1+ε)) := by
        rw [prod_mul_distrib]
        exact mul_le_mul_of_nonneg_left (mul_le_mul hd' he' (by positivity) (by positivity)) (by positivity)
      _ = _ := by
        rw [← Real.rpow_add hr]
        unfold radius
        rw [← Real.rpow_mul hn0.le, ← Real.rpow_add hn0]
        congr 1; ring
  obtain ⟨T,ht⟩ := Filter.eventually_atTop.mp he
  exact ⟨T,fun N hN => ht N (by exact_mod_cast hN)⟩
