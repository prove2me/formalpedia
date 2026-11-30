-- Prove2me | solution 1 for GroundTheory.LocalField.FormalGroup.ltEisenstein_monic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T08:53:50.485601+00:00
-- url     : https://prove2.me/submissions/1c7a5bb1-3ed9-4eae-94f9-f8a63b2a6474

import Mathlib
import Definitions.hex_f6.hex_70.Def_GroundTheory_LocalFields_LubinTatePoints
import Definitions.hex_50.hex_55.Def_GroundTheory_LocalFields_Eisenstein
import Definitions.hex_91.hex_14.Def_GroundTheory_LocalFields_LubinTateTorsion
import Theorems.hex_e8.hex_f2.Thm_GroundTheory_LocalField_FormalGroup_ltPolyIter_monic

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.LocalField
open ValuativeRel Polynomial
open GroundTheory.LocalField.FormalGroup
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {π : 𝒪[K]}
namespace GroundTheory.LocalField.FormalGroup
theorem _root_.solution (π : 𝒪[K]) (n : ℕ) : (ltEisenstein π n).Monic ∧
    (ltEisenstein π n).natDegree = (Nat.card 𝓀[K] - 1) * Nat.card 𝓀[K] ^ n := by
  have hq := one_lt_card_residueField' K
  have hm := (ltPolyIter_monic π n).1.pow (Nat.card 𝓀[K] - 1)
  have hd : (ltPolyIter π n ^ (Nat.card 𝓀[K] - 1)).natDegree =
      (Nat.card 𝓀[K] - 1) * Nat.card 𝓀[K] ^ n := by
    rw [natDegree_pow, (ltPolyIter_monic π n).2]
  have hpos : 0 < (ltPolyIter π n ^ (Nat.card 𝓀[K] - 1)).natDegree := by
    rw [hd]
    exact Nat.mul_pos (by omega) (pow_pos (by omega) n)
  have hlt : degree (C π) < degree (ltPolyIter π n ^ (Nat.card 𝓀[K] - 1)) :=
    lt_of_le_of_lt degree_C_le (by rw [degree_eq_natDegree hm.ne_zero]; exact_mod_cast hpos)
  refine ⟨hm.add_of_right hlt, ?_⟩
  rw [ltEisenstein, natDegree_add_eq_right_of_degree_lt hlt, hd]
end GroundTheory.LocalField.FormalGroup
