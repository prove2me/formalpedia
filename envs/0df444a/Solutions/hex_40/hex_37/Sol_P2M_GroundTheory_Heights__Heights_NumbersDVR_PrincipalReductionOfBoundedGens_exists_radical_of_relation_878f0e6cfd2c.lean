-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NumbersDVR_PrincipalReductionOfBoundedGens_exists_radical_of_relation_878f0e6cfd2c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:09:03.057226+00:00
-- url     : https://prove2.me/submissions/fc090610-bd2a-4b97-bb98-2650bbd06000

import Mathlib
import Definitions.hex_d1.hex_37.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsPowReductionCut
import Definitions.hex_fa.hex_52.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PPrincipalReductionOfBoundedGens
import Theorems.hex_5e.hex_83.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_PrincipalReductionOfBoundedGens_mem_radical_of_relation_f6610160783b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR
universe u
open Polynomial IsLocalRing
open GroundTheory.Heights₂.Heights.NumbersDVR.PrincipalReductionOfBoundedGens
variable {S : Type*} [CommRing S]
namespace GroundTheory.Heights₂.Heights.NumbersDVR.PrincipalReductionOfBoundedGens
theorem _root_.solution (y z : S) : ∀ (D α : ℕ) (c : ℕ → S), (∀ i, IsUnit (c i) ∨ c i = 0) →
    (∃ i ≤ D, IsUnit (c i)) →
    y ^ α * ∑ i ∈ Finset.range (D + 1), c i * y ^ i * z ^ (D - i) = 0 →
    ∃ D' s : ℕ, D' + s = D ∧
      y ∈ (Ideal.span {y ^ (D' + 1) +
        z * ∑ i ∈ Finset.range (D' + 1), c (i + s) * y ^ i * z ^ (D' - i)}).radical ∧
      z ∈ (Ideal.span {y ^ (D' + 1) +
        z * ∑ i ∈ Finset.range (D' + 1), c (i + s) * y ^ i * z ^ (D' - i)}).radical := by
  intro D
  induction D with
  | zero =>
    intro α c _ hex h
    obtain ⟨i, hi, hu⟩ := hex
    obtain rfl : i = 0 := by omega
    exact ⟨0, 0, rfl, mem_radical_of_relation y z α 0 c hu h⟩
  | succ D ih =>
    intro α c hc hex h
    by_cases h0 : IsUnit (c 0)
    · exact ⟨D + 1, 0, rfl, mem_radical_of_relation y z α (D + 1) c h0 h⟩
    · have hc0 : c 0 = 0 := (hc 0).resolve_left h0
      have hex' : ∃ i ≤ D, IsUnit (c (i + 1)) := by
        obtain ⟨i, hi, hu⟩ := hex
        rcases i with _ | i
        · exact absurd hu h0
        · exact ⟨i, by omega, hu⟩
      have h' : y ^ (α + 1) * ∑ i ∈ Finset.range (D + 1), c (i + 1) * y ^ i * z ^ (D - i) = 0 := by
        rw [← h, Finset.sum_range_succ' (fun i => c i * y ^ i * z ^ (D + 1 - i)), hc0, pow_succ, mul_assoc,
          Finset.mul_sum]
        simp only [zero_mul, add_zero]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [show D + 1 - (i + 1) = D - i by omega]
        ring
      obtain ⟨D', s, hD, h1, h2⟩ := ih (α + 1) (fun i => c (i + 1)) (fun i => hc _) hex' h'
      exact ⟨D', s + 1, by omega, h1, h2⟩
end GroundTheory.Heights₂.Heights.NumbersDVR.PrincipalReductionOfBoundedGens
