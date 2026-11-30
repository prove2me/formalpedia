-- Prove2me | solution 1 for GroundTheory.PAdicHodge.exists_root_of_isAlgClosed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:48:50.741237+00:00
-- url     : https://prove2.me/submissions/a6dc84c9-c3d7-44b8-9765-797dee53f18f

import Mathlib
import Definitions.hex_5f.hex_9b.Def_GroundTheory_PAdicHodge_ExtRobbaFrob
import Definitions.hex_ff.hex_13.Def_GroundTheory_PAdicHodge_ExtRobbaDMRankOne
import Theorems.hex_f1.hex_68.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_ofCoeff
import Theorems.hex_cc.hex_81.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_zero_elem
import Theorems.hex_8a.hex_9e.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_coeff___mul_zero_c24e500c7aa0
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coeff_ofCoeff
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coeff_zero_elem
attribute [local simp] P2M_GroundTheory_PAdicHodge_TeichLift_coeff___mul_zero_c24e500c7aa0



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.PAdicHodge
open Polynomial Laurent Filter Topology
variable {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
namespace GroundTheory.PAdicHodge
theorem _root_.solution [IsAlgClosed L] {q : ℕ} (hq : 2 ≤ q) {c : L} (hc : c ≠ 0)
    (b e : L) : ∃ t : L, c * t ^ q - b * t + e = 0 ∧ (e = 0 → b ≠ 0 → t ≠ 0) := by
  by_cases hbe : e = 0 ∧ b ≠ 0
  · obtain ⟨he, hb⟩ := hbe
    have hdeg : (C c * X ^ (q - 1) - C b).degree ≠ 0 := by
      have : (C c * X ^ (q - 1) - C b).natDegree = q - 1 := by
        compute_degree!
        simp [hc, show q - 1 ≠ 0 by omega]
      rw [Polynomial.degree_eq_natDegree]
      · rw [this]; exact_mod_cast (show q - 1 ≠ 0 by omega)
      · intro h0; rw [h0, natDegree_zero] at this; omega
    obtain ⟨t, ht⟩ := IsAlgClosed.exists_root _ hdeg
    simp only [IsRoot, eval_sub, eval_mul, eval_C, eval_pow, eval_X] at ht
    refine ⟨t, ?_, fun _ _ => ?_⟩
    · have : t ^ q = t ^ (q - 1) * t := by rw [← pow_succ]; congr 1; omega
      rw [he, this]; linear_combination t * ht
    · rintro rfl
      rw [zero_pow (by omega), mul_zero, zero_sub, neg_eq_zero] at ht
      exact hb ht
  · have hdeg : (C c * X ^ q - C b * X + C e).degree ≠ 0 := by
      have : (C c * X ^ q - C b * X + C e).natDegree = q := by
        compute_degree!
        all_goals first | omega | simp [hc, show q ≠ 1 by omega, show q ≠ 0 by omega]
      rw [Polynomial.degree_eq_natDegree]
      · rw [this]; exact_mod_cast (show q ≠ 0 by omega)
      · intro h0; rw [h0, natDegree_zero] at this; omega
    obtain ⟨t, ht⟩ := IsAlgClosed.exists_root _ hdeg
    simp only [IsRoot, eval_add, eval_sub, eval_mul, eval_C, eval_pow, eval_X] at ht
    exact ⟨t, ht, fun he hb => absurd ⟨he, hb⟩ hbe⟩
end GroundTheory.PAdicHodge
