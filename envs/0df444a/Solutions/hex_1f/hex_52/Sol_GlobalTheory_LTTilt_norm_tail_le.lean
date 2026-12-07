-- Prove2me | solution 1 for GlobalTheory.LTTilt.norm_tail_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:22:34.819+00:00
-- url     : https://prove2.me/submissions/e550e63f-eb1e-4f14-bd0a-3c263eeebd71

import Mathlib
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_99.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqZeroOfInAMul
import Definitions.hex_76.hex_45.Def_GroundTheory_LocalFields_FormalGroups_LubinTateGroup
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_09.hex_e9.Def_Development_AbelianVarietyTheory_CrystallinePeriods_AdicMaps
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_1b.hex_36.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormLtOneOfNotIsUnit
import Theorems.hex_63.hex_63.Thm_GlobalTheory_LTTilt_norm_OC_le_one
import Theorems.hex_ed.hex_32.Thm_GlobalTheory_LTTilt_norm_le_of_hasSum
import Theorems.hex_c3.hex_23.Thm_GlobalTheory_Decompl_Near_sub
import Theorems.hex_d4.hex_c8.Thm_GlobalTheory_ExpImage_Lifts_sub


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Ideal
open GlobalTheory GlobalTheory.LTTilt
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc
open scoped Formalism.Per
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.LTTilt
theorem _root_.solution (a : ℕ → OC l) (y : OC l) (W : ℂ_[l]) (h : HasSum (fun i => ((a i * y ^ i : OC l) : ℂ_[l])) W)
    (M : ℕ) : ‖W - ((∑ i ∈ Finset.range M, a i * y ^ i : OC l) : ℂ_[l])‖ ≤ ‖(y : ℂ_[l])‖ ^ M := by
  classical
  set t : ℕ → ℂ_[l] := fun i => ((a i * y ^ i : OC l) : ℂ_[l]) with ht
  have h2 : HasSum (fun i => if i ∈ Finset.range M then t i else 0)
      (∑ i ∈ Finset.range M, if i ∈ Finset.range M then t i else 0) :=
    hasSum_sum_of_ne_finset_zero fun i hi => if_neg hi
  rw [Finset.sum_ite_mem, Finset.inter_self] at h2
  have h3 := h.sub h2
  have e : ((∑ i ∈ Finset.range M, a i * y ^ i : OC l) : ℂ_[l]) = ∑ i ∈ Finset.range M, t i := by
    rw [ht]
    push_cast
    rfl
  rw [e]
  refine norm_le_of_hasSum h3 fun i => ?_
  have hy1 : ‖(y : ℂ_[l])‖ ≤ 1 := norm_OC_le_one y
  by_cases hi : i ∈ Finset.range M
  · rw [if_pos hi, sub_self, norm_zero]
    positivity
  · rw [if_neg hi, sub_zero, ht]
    rw [Finset.mem_range, not_lt] at hi
    push_cast
    rw [norm_mul, norm_pow]
    exact (mul_le_of_le_one_left (by positivity) (norm_OC_le_one _)).trans
      (pow_le_pow_of_le_one (norm_nonneg _) hy1 hi)
end GlobalTheory.LTTilt
