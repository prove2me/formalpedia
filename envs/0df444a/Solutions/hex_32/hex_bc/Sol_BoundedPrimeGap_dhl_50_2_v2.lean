-- Prove2me | solution 1 for BoundedPrimeGap.dhl_50_2_v2
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T05:44:24.247008+00:00
-- url     : https://prove2.me/submissions/117a2161-78bf-43c8-a2aa-33c486aa380b

import Theorems.hex_bd.hex_22.Thm_Gaps246_enlarged_mass_upper_50
import Theorems.hex_33.hex_17.Thm_Gaps246_enlarged_prime_lower_50
import Theorems.hex_72.hex_22.Thm_BoundedPrimeGap_dhl_50_2_of_moment_bounds
import Theorems.hex_58.hex_75.Thm_cert246Data_joint_moment_transfer
import Definitions.hex_26.hex_02.Def_PG246_EnlargedWeights
import Definitions.hex_06.hex_0b.Def_BoundedPrimeGap_definitions_v2
import Definitions.hex_65.hex_9e.Def_PG246_SieveSums
import Definitions.hex_07.hex_95.Def_PG246_Distribution
import Definitions.hex_b6.hex_b1.Def_PG246_Simplex
open PrimeGaps Finset Gaps246 MeasureTheory
open scoped PrimeGaps.sieveModulus

theorem solution : BoundedPrimeGap.DHL 50 2 := by
  apply BoundedPrimeGap.dhl_50_2_of_moment_bounds
  intro h hm ha ε θ he he1 ht hh hr hLD F hf hs δ hd _ η hη M
  obtain ⟨A, T₁, hu⟩ := Gaps246.enlarged_mass_upper_50 h hm ha ε θ he he1 ht hh hr F hf hs δ hd
  suffices hj : ∃ T : ℕ, ∀ N : ℕ, T ≤ N → ∀ v : ZMod (W N),
      (∀ i, ((v.val : ℤ) + h i).gcd (W N) = 1) →
      ∃ (l : (Fin 50 → ℕ) → ℝ) (c : ℝ), 0 < c ∧
        S₁ h l N v < c * ((∫ x in enlargedSimplex 50 ε, (F x) ^ 2) + η) ∧
        c * ((θ / 2 - δ) * (∑ m, jEps 50 ε m F) - η) < S₂ h l N v by
    obtain ⟨T, hb⟩ := hj
    refine ⟨max M T, le_max_left _ _, fun v hv => ?_⟩
    obtain ⟨l,c,hc,h₁,h₂⟩ := hb (max M T) (le_max_right _ _) v hv
    exact ⟨l,c,hc,h₁.le,h₂.le⟩
  refine cert246Data.joint_moment_transfer h (∫ x in enlargedSimplex 50 ε, (F x) ^ 2)
    ((θ / 2 - δ) * (∑ m, jEps 50 ε m F)) ?_ η hη
  intro τ hτ
  obtain ⟨L, B, T₂, hl, hdwn⟩ :=
    Gaps246.enlarged_prime_lower_50 h hm ha ε θ he he1 ht hh hr F hf hs δ hd hLD τ hτ
  refine ⟨L, A, B, max (max T₁ T₂) 2, hl, ?_⟩
  intro N hN v hv
  obtain ⟨hT,h2⟩ := max_le_iff.mp hN
  obtain ⟨hT₁,hT₂⟩ := max_le_iff.mp hT
  refine ⟨PG246Weights.lambdaEps 50 N δ θ ε F, PG246Weights.scale 50 N δ θ,
    ?_, hu N hT₁ v hv, hdwn N hT₂ v hv⟩
  have hn : (1 : ℝ) < N := lt_of_lt_of_le (by norm_num : (1:ℝ) < 2) h2
  have hp := lt_trans zero_lt_one hn
  have hw : (0 : ℝ) < (W N : ℝ) := by exact_mod_cast PrimeGaps.W_pos
  have htpos : (0 : ℝ) < ((W N).totient : ℝ) := PrimeGaps.totient_W_pos
  have hlog : 0 < Real.log (PG246Weights.radius N δ θ) := by
    rw [PG246Weights.radius, Real.log_rpow hp]
    exact mul_pos (sub_pos.mpr hd.2) (Real.log_pos hn)
  unfold PG246Weights.scale
  positivity
