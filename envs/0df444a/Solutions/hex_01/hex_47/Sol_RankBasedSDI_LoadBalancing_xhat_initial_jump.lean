-- Prove2me | solution 1 for RankBasedSDI.LoadBalancing.xhat_initial_jump
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T07:40:09.610208+00:00
-- url     : https://prove2.me/submissions/88ee192f-8571-41e2-ad5b-9b6b3e1dccd3

import Mathlib
import Definitions.hex_ce.hex_24.Def_BellWilliams2001_ThresholdPolicy_Paths
import Definitions.hex_00.hex_66.Def_RankBasedSDI_LoadBalancing_Rank
import Definitions.hex_3e.hex_bc.Def_RankBasedSDI_LoadBalancing_PoissonProcess
import Definitions.hex_81.hex_d4.Def_RankBasedSDI_LoadBalancing_StochasticBasis
import Definitions.hex_c5.hex_dc.Def_RankBasedSDI_LoadBalancing_Reflection
import Definitions.hex_3d.hex_fe.Def_RankBasedSDI_LoadBalancing_CTight
import Definitions.hex_5f.hex_c4.Def_RankBasedSDI_LoadBalancing_RankBasedEquations
import Definitions.hex_47.hex_bd.Def_RankBasedSDI_LoadBalancing_Model
import Definitions.hex_4b.hex_aa.Def_RankBasedSDI_LoadBalancing_ScaledProcesses
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
open BellWilliams2001.ThresholdPolicy

namespace Aux_RankBasedSDI_ij
open RankBasedSDI.LoadBalancing

/-- Service times are almost surely nonnegative. -/
theorem Z_nonneg {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (S : LoadBalancingSequence Ω N)
    (n : ℕ) (i : Fin N) : ∀ᵐ ω ∂S.P, ∀ j, 0 ≤ S.Z n i j ω := by
  rw [ae_all_iff]
  intro j
  rcases j with _ | k
  · exact Filter.Eventually.of_forall fun ω => by
      rcases S.initial n i ω with h | h
      · exact h.2.ge
      · exact h.2.le
  · have hlaw := S.Z_law n i k
    have hm : MeasurableSet {x : ℝ | x < 0} := measurableSet_Iio
    have h0 : S.P {ω | S.Z n i (k + 1) ω < 0} = 0 := by
      rw [hlaw.measure_eq hm, Measure.map_apply (f := fun x : ℝ => x / S.mu n i) (by fun_prop) hm]
      have : (fun x : ℝ => x / S.mu n i) ⁻¹' {x | x < 0} = Set.Iio 0 := by
        ext x
        simp only [Set.mem_preimage, Set.mem_setOf_eq, Set.mem_Iio]
        constructor
        · intro h
          by_contra h'
          push Not at h'
          exact absurd h (not_lt.2 (div_nonneg h' (S.mu_pos n i).le))
        · intro h
          exact div_neg_of_neg_of_pos h (S.mu_pos n i)
      rw [this]
      exact S.Φser_nonneg i
    rw [ae_iff]
    simpa only [not_le] using h0


/-- The first service time `Zⁿᵢ(1)` is a.s. positive. -/
theorem Z1_pos {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (S : LoadBalancingSequence Ω N)
    (n : ℕ) (i : Fin N) : ∀ᵐ ω ∂S.P, 0 < S.Z n i 1 ω := by
  have hlaw := S.Z_law n i 0
  have hm : MeasurableSet {x : ℝ | x ≤ 0} := measurableSet_Iic
  have h0 : S.P {ω | S.Z n i (0 + 1) ω ≤ 0} = 0 := by
    rw [hlaw.measure_eq hm, Measure.map_apply (f := fun x : ℝ => x / S.mu n i) (by fun_prop) hm]
    have : (fun x : ℝ => x / S.mu n i) ⁻¹' {x | x ≤ 0} = Set.Iio 0 ∪ {0} := by
      ext x
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_union, Set.mem_Iio,
        Set.mem_singleton_iff]
      rw [div_nonpos_iff]
      have := S.mu_pos n i
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · linarith
        · rcases h1.lt_or_eq with h | h
          · exact Or.inl h
          · exact Or.inr h
      · rintro (h | h)
        · exact Or.inr ⟨h.le, this.le⟩
        · exact Or.inr ⟨h.le, this.le⟩
    rw [this]
    refine le_antisymm ((measure_union_le _ _).trans ?_) zero_le'
    rw [S.Φser_nonneg i, S.Φser_no_atom i, add_zero]
  rw [ae_iff]
  simpa only [not_lt, zero_add] using h0

end Aux_RankBasedSDI_ij

open Aux_RankBasedSDI_ij RankBasedSDI.LoadBalancing in
theorem solution {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (S : LoadBalancingSequence Ω N) (n : ℕ) :
    ∀ᵐ ω ∂S.P, ∀ i : Fin N, |Xhat S n ω 0 i - Xhat0 S n ω i| ≤ (Real.sqrt n)⁻¹ := by
  have hall : ∀ᵐ ω ∂S.P, ∀ i : Fin N,
      (S.X n i ω 0 = (S.X0m n i ω : ℝ) + S.E n i ω 0 + S.A n i ω 0 - S.D n i ω 0) ∧
      (S.T n i ω 0 = ∫ s in (0 : ℝ)..0, if 0 < S.X n i ω s then (1 : ℝ) else 0) ∧
      (∃ k : ℕ, S.S n i ω 0 = k ∧ potentialService (fun j => S.Z n i j ω) 0 = (k : ℕ∞)) ∧
      (S.D n i ω 0 = S.S n i ω (S.T n i ω 0)) ∧
      (S.A n i ω 0 = routedCount (fun j => S.X n j ω) (S.A0 n ω) (fun k => S.θ n k ω) i 0) ∧
      (∀ j, 0 ≤ S.Z n i j ω) ∧ 0 < S.Z n i 1 ω := by
    refine ae_all_iff.2 fun i => ?_
    filter_upwards [S.balance n i, S.busy n i, S.service n i, S.departures n i, S.routing n i,
      Z_nonneg S n i, Z1_pos S n i] with ω h1 h2 h3 h4 h5 h6 h7
    exact ⟨h1 0 le_rfl, h2 0 le_rfl, h3 0 le_rfl, h4 0 le_rfl, h5 0 le_rfl, h6, h7⟩
  filter_upwards [hall] with ω hω i
  obtain ⟨hbal, hT, ⟨k, hSk, hpk⟩, hD, hA, hz, hz1⟩ := hω i
  have hE0 : S.E n i ω 0 = 0 := (S.E_poisson n i).1 ω
  have hA0 : S.A n i ω 0 = 0 := by
    rw [hA]
    unfold routedCount
    rw [(S.A0_poisson n).1 ω]
    simp
  have hT0 : S.T n i ω 0 = 0 := by rw [hT]; simp
  have hk1 : k ≤ 1 := by
    have : potentialService (fun j => S.Z n i j ω) 0 ≤ 1 := by
      unfold potentialService
      refine iSup₂_le fun j hj => ?_
      by_contra hcon
      have hj2 : 2 ≤ j := by
        have : (1 : ℕ∞) < j := lt_of_not_ge hcon
        exact_mod_cast Order.add_one_le_of_lt this
      have hsum : S.Z n i 0 ω + S.Z n i 1 ω ≤ ∑ l ∈ Finset.range j, S.Z n i l ω := by
        have := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hj2)
          (f := fun l => S.Z n i l ω) fun l _ _ => hz l
        simpa [Finset.sum_range_succ] using this
      linarith [hz 0]
    rw [hpk] at this
    exact_mod_cast this
  have hD0 : S.D n i ω 0 = k := by rw [hD, hT0, hSk]
  have hdiff : S.X n i ω 0 - S.X0m n i ω = -(k : ℝ) := by
    rw [hbal, hE0, hA0, hD0]; ring
  have hk' : (k : ℝ) ≤ 1 := by exact_mod_cast hk1
  simp only [Xhat, Xhat0]
  rw [← sub_div, hdiff, abs_div, abs_neg, Nat.abs_cast, abs_of_nonneg (Real.sqrt_nonneg _),
    div_eq_mul_inv]
  calc (k : ℝ) * (Real.sqrt n)⁻¹ ≤ 1 * (Real.sqrt n)⁻¹ :=
        mul_le_mul_of_nonneg_right hk' (inv_nonneg.2 (Real.sqrt_nonneg _))
    _ = (Real.sqrt n)⁻¹ := one_mul _
