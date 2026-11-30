-- Prove2me | solution 1 for GlobalTheory.Glue.EvRing.thL_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T11:53:44.870021+00:00
-- url     : https://prove2.me/submissions/bcf71fdc-6191-4425-96b3-88d2a7a61047

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_7b.hex_51.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EvOfFintype
import Theorems.hex_c5.hex_2e.Thm_GlobalTheory_Glue_EvRing_thL_coeff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups
open GlobalTheory.KZ GlobalTheory.Glue GlobalTheory.K5 GlobalTheory.KummerEisensteinGalois
noncomputable section
open GlobalTheory GlobalTheory.Glue GlobalTheory.Glue.EvRing
variable {p : ℕ} [hp : Fact p.Prime] {Ω : Type} [Field Ω] [Algebra (O0 p) Ω]
namespace GlobalTheory.Glue.EvRing
theorem _root_.solution (a b : Lau p) : thL (a * b) = thL a * b + a * thL b := by
  ext r
  have hs : (thL a).support ⊆ a.support := fun i hi h => hi (by simp [thL_coeff, h])
  have ht : (thL b).support ⊆ b.support := fun i hi h => hi (by simp [thL_coeff, h])
  rw [HahnSeries.coeff_add, thL_coeff, HahnSeries.coeff_mul, HahnSeries.coeff_mul_left' a.isPWO_support hs,
    HahnSeries.coeff_mul_right' b.isPWO_support ht, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ij hij => ?_
  rw [Finset.mem_addAntidiagonal] at hij
  rw [thL_coeff, thL_coeff, ← hij.2.2]
  push_cast
  ring
end GlobalTheory.Glue.EvRing
