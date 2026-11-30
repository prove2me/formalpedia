-- Prove2me | Definitions.hex_6b.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPolydiscExistsAt
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPolydiscExistsAt
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T10:15:07.188444+00:00
-- url     : https://prove2.me/theorems/6bc03518-12ba-569f-8c4c-137fd5d3ba1f
-- title:
--   Adapted Polydisc Exists At
-- statement:
--   Definitions and structural lemmas for Adapted Polydisc Exists At, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedPolydiscExistsAt.lean

import Mathlib
import Definitions.hex_56.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ModelDdcForms
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.ModelDdcForms MeasureTheory
open scoped ContDiff Topology
namespace GlobalTheory.AdaptedCover
noncomputable section
def affineHomeo {e : ℕ} (c : Fin e → ℂ) (ε : ℝ) (hε : ε ≠ 0) :
    (Fin e → ℂ) ≃ₜ (Fin e → ℂ) where
  toFun z := ((ε : ℂ)⁻¹) • (z - c)
  invFun z := c + (ε : ℂ) • z
  left_inv z := by
    have h : (ε : ℂ) ≠ 0 := by exact_mod_cast hε
    simp [smul_smul, h]
  right_inv z := by
    have h : (ε : ℂ) ≠ 0 := by exact_mod_cast hε
    show ((ε : ℂ)⁻¹) • (c + (ε : ℂ) • z - c) = z
    rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ h, one_smul]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop
end
end GlobalTheory.AdaptedCover


