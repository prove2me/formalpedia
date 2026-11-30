-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_MonomialNormLowerBound_factorial_le_prod_mul_pow_9a6d3207231b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:46:54.758+00:00
-- url     : https://prove2.me/submissions/8129d72c-d21e-49f0-a37f-09966468d92b

import Mathlib
import Definitions.hex_17.hex_14.Def_GroundTheory_HeightsAndTheta_Heights_FactorialBounds_Statements
import Definitions.hex_06.hex_d5.Def_GroundTheory_HeightsAndTheta_Heights_FactorialBounds_PMonomialNormLowerBound
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open Finset
namespace GroundTheory.Heights₂.Heights
namespace MonomialNormLowerBound
theorem _root_.solution (i : ℕ) (a : Fin i → ℕ) :
    (∑ j, a j).factorial ≤ (∏ j, (a j).factorial) * i ^ (∑ j, a j) := by
  have hsum := Finset.sum_pow_eq_sum_piAntidiag (univ : Finset (Fin i)) (fun _ => (1 : ℕ))
    (∑ j, a j)
  simp only [one_pow, prod_const_one, mul_one, sum_const, card_univ, Fintype.card_fin,
    smul_eq_mul] at hsum
  have hmem : a ∈ piAntidiag (univ : Finset (Fin i)) (∑ j, a j) := by
    rw [mem_piAntidiag]; exact ⟨rfl, fun j _ => mem_univ j⟩
  have hle : Nat.multinomial univ a ≤ i ^ (∑ j, a j) := by
    rw [hsum]
    exact Finset.single_le_sum (f := fun k => Nat.multinomial univ k) (fun _ _ => Nat.zero_le _)
      hmem
  rw [← Nat.multinomial_spec]
  exact Nat.mul_le_mul_left _ hle
end MonomialNormLowerBound
end GroundTheory.Heights₂.Heights
