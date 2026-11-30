-- Prove2me | solution 1 for GlobalTheory.OrbitTerms.binUpper_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T03:15:40.505834+00:00
-- url     : https://prove2.me/submissions/91c54706-bfd0-4a3d-8810-a4304e81ad7e

import Mathlib
import Definitions.hex_65.hex_75.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LFunctionPositiveConductorFourEight
import Definitions.hex_17.hex_19.Def_Formalism_GL3MeanSquares_PrimeCountAsymptoticInProgressions
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_58.hex_ea.Def_Formalism_SharpRestriction_GlobalSchurBounds_MainIn
import Definitions.hex_13.hex_d5.Def_Formalism_SharpRestriction_GlobalSchurBounds_ZetaZeroFreeRegion
import Definitions.hex_43.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ParameterInequalitiesGood
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_c2.hex_cf.Thm_Formalism_MainNotions_G_KapIDef_mem_Icc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.NT Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory Formalism.BasicNotions NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.OrbitTerms
namespace GlobalTheory.OrbitTerms
theorem _root_.solution (G N : ℕ) (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1)
    (hN : 6 * Real.exp 1 * (G : ℝ) * δ ≤ N) :
    Formalism.G0.binUpper G δ N ≤ Real.exp (-(N : ℝ)) := by
  have hd0 : 0 ≤ 1 - δ := by linarith
  set t : ℝ := Real.exp 2 with ht
  have ht1 : 1 ≤ t := Real.one_le_exp (by norm_num)
  have hs : Formalism.G0.binUpper G δ N * t ^ N ≤ (t * δ + (1 - δ)) ^ G := by
    unfold Formalism.G0.binUpper
    rw [add_pow, Finset.sum_mul]
    calc ∑ j ∈ Finset.Icc N G, (G.choose j : ℝ) * δ ^ j * (1 - δ) ^ (G - j) * t ^ N
        ≤ ∑ j ∈ Finset.Icc N G, (t * δ) ^ j * (1 - δ) ^ (G - j) * (G.choose j : ℝ) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hj' := (Finset.mem_Icc.1 hj).1
          have : t ^ N ≤ t ^ j := pow_le_pow_right₀ ht1 hj'
          calc (G.choose j : ℝ) * δ ^ j * (1 - δ) ^ (G - j) * t ^ N
              ≤ (G.choose j : ℝ) * δ ^ j * (1 - δ) ^ (G - j) * t ^ j :=
                mul_le_mul_of_nonneg_left this (by positivity)
            _ = _ := by rw [mul_pow]; ring
      _ ≤ _ := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun j _ _ => by positivity
          intro j hj
          have := (Finset.mem_Icc.1 hj).2
          exact Finset.mem_range.2 (by omega)
  have h2 : (t * δ + (1 - δ)) ^ G ≤ Real.exp (N : ℝ) := by
    have a1 : t * δ + (1 - δ) ≤ Real.exp (t * δ) := by
      have := Real.add_one_le_exp (t * δ)
      linarith
    calc (t * δ + (1 - δ)) ^ G ≤ Real.exp (t * δ) ^ G :=
          pow_le_pow_left₀ (by positivity) a1 _
      _ = Real.exp (G * (t * δ)) := by rw [Real.exp_nat_mul]
      _ ≤ _ := by
          refine Real.exp_le_exp.2 (le_trans ?_ hN)
          have e1 : t = Real.exp 1 * Real.exp 1 := by rw [ht, ← Real.exp_add]; norm_num
          have e2 : Real.exp 1 ≤ 6 := by have := Real.exp_one_lt_d9; linarith
          have e3 : t ≤ 6 * Real.exp 1 := by
            rw [e1]; exact mul_le_mul_of_nonneg_right e2 (Real.exp_pos _).le
          have : (G : ℝ) * δ * t ≤ (G : ℝ) * δ * (6 * Real.exp 1) :=
            mul_le_mul_of_nonneg_left e3 (by positivity)
          linarith
  have h3 : t ^ N = Real.exp (2 * N) := by rw [ht, ← Real.exp_nat_mul]; congr 1; ring
  have h4 : Real.exp (-(N : ℝ)) * t ^ N = Real.exp (N : ℝ) := by
    rw [h3, ← Real.exp_add]; congr 1; ring
  have h5 : Formalism.G0.binUpper G δ N * t ^ N ≤ Real.exp (-(N : ℝ)) * t ^ N := by
    rw [h4]; exact hs.trans h2
  exact le_of_mul_le_mul_right h5 (by positivity)
end GlobalTheory.OrbitTerms
