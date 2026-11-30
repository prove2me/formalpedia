-- Prove2me | solution 1 for GlobalTheory.EZ.Cone.key0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T19:41:08.7899+00:00
-- url     : https://prove2.me/submissions/1974e714-2d7e-4ba9-8787-e49ab042b0d4

import Mathlib
import Definitions.hex_13.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasTotalBiChains
import Definitions.hex_49.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatHermUnitSectionAvoid
import Theorems.hex_59.hex_ca.Thm_GlobalTheory_EZ_Cone_face_cone_identity_zero
import Theorems.hex_4e.hex_6f.Thm_GlobalTheory_EZ_Cone_face_cone_identity_one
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
theorem _root_.solution {a b : ℕ} (α : (Δ 0) ⟶ (Δ a)) (β : (Δ 0) ⟶ (Δ b)) :
    cone a b 0 (bop α β) ≫ dD 1 0 = bop α β - bop (idc a 0) (idc b 0) := by
  rw [cone_bop]
  unfold dD
  rw [if_pos rfl]
  simp only [Preadditive.comp_sum, Preadditive.comp_zsmul, bop_comp]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, face_cone_identity_one]
  have h0 : fc 1 0 0 ≫ cv α = α := face_cone_identity_zero α
  have h0' : fc 1 0 0 ≫ cv β = β := face_cone_identity_zero β
  simp only [h0, h0', pow_zero, pow_one, one_smul, neg_smul, zero_add]
  abel
end GlobalTheory.EZ.Cone
