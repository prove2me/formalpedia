-- Prove2me | solution 1 for GlobalTheory.EZ.Cone.bop_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T19:25:14.180467+00:00
-- url     : https://prove2.me/submissions/8d49e132-901a-4c33-8c6e-65bf272b365a

import Mathlib
import Definitions.hex_13.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasTotalBiChains
import Definitions.hex_49.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatHermUnitSectionAvoid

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
theorem _root_.solution {n m p q r s : ℕ} (α : (Δ p) ⟶ (Δ n)) (β : (Δ q) ⟶ (Δ m)) (α' : (Δ r) ⟶ (Δ p))
    (β' : (Δ s) ⟶ (Δ q)) : bop α β ≫ bop α' β' = bop (α' ≫ α) (β' ≫ β) := by
  have h := Free.single_comp_single ℤ (SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ)
    (show (op (Δ n), op (Δ m)) ⟶ (op (Δ p), op (Δ q)) from (α.op, β.op))
    (show (op (Δ p), op (Δ q)) ⟶ (op (Δ r), op (Δ s)) from (α'.op, β'.op)) 1 1
  rw [mul_one] at h
  exact h
end GlobalTheory.EZ.Cone
