-- Prove2me | solution 1 for GlobalTheory.EZ.Cone.key
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T19:37:22.324253+00:00
-- url     : https://prove2.me/submissions/9ac6d25f-a7c1-4498-a30e-01672ab4feef

import Mathlib
import Definitions.hex_13.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasTotalBiChains
import Definitions.hex_49.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatHermUnitSectionAvoid
import Theorems.hex_59.hex_ca.Thm_GlobalTheory_EZ_Cone_face_cone_identity_zero
import Theorems.hex_31.hex_1f.Thm_GlobalTheory_EZ_Cone_fcs_cv
import Theorems.hex_35.hex_a7.Thm_GlobalTheory_EZ_Cone_bop_comp
import Theorems.hex_a0.hex_fe.Thm_GlobalTheory_EZ_Cone_cone_bop

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits Opposite AlgebraicTopology GlobalTheory.EZ
universe u v
noncomputable section
set_option backward.isDefEq.respectTransparency false
open GlobalTheory GlobalTheory.EZ GlobalTheory.EZ.Cone
local notation "Δ" n => SimplexCategory.mk n
namespace GlobalTheory.EZ.Cone
theorem _root_.solution {a b n : ℕ} (α : (Δ (n + 1)) ⟶ (Δ a)) (β : (Δ (n + 1)) ⟶ (Δ b)) :
    cone a b (n + 1) (bop α β) ≫ dD (n + 2) (n + 1) = bop α β - cone a b n (bop α β ≫ dD (n + 1) n) := by
  rw [cone_bop]
  unfold dD
  rw [if_pos rfl, if_pos rfl]
  simp only [Preadditive.comp_sum, Preadditive.comp_zsmul, bop_comp, map_sum, map_zsmul, cone_bop]
  rw [Finset.sum_range_succ' _ (n + 2)]
  have h0 : fc (n + 2) (n + 1) 0 ≫ cv α = α := face_cone_identity_zero α
  have h0' : fc (n + 2) (n + 1) 0 ≫ cv β = β := face_cone_identity_zero β
  simp only [h0, h0', fcs_cv, pow_succ, pow_zero, one_smul, mul_neg, mul_one, neg_smul, Finset.sum_neg_distrib]
  abel
end GlobalTheory.EZ.Cone
