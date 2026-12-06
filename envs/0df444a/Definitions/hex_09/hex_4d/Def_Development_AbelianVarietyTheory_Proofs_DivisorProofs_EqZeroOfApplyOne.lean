-- Prove2me | Definitions.hex_09.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfApplyOne
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfApplyOne
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T04:04:34.580483+00:00
-- url     : https://prove2.me/theorems/094d2df5-7394-5356-8d16-ee925339175e
-- title:
--   Eq Zero Of Apply One
-- statement:
--   Definitions and structural lemmas for Eq Zero Of Apply One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqZeroOfApplyOne.lean

import Mathlib
import Definitions.hex_1e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMidJacAt
import Definitions.hex_7d.hex_35.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MatrixMeasurableSpace
import Definitions.hex_8c.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TransposeInvLeviEmb
import Definitions.hex_33.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InductionContragredient
import Definitions.hex_cb.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EventuallyCompSideMulEq
import Definitions.hex_1c.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericGlLocalComponentExponentLeOne
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.PRep
namespace GlobalTheory.DetEqv.Pairing
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
def evOne {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (χ ψ : G →* ℂˣ)
    (h : ∀ g, ψ g = (χ g)⁻¹) : (contra (ofChar χ)).IntertwiningMap (ofChar ψ) where
  toLinearMap :=
    { toFun := fun l => (l : Module.Dual ℂ ℂ) 1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  isIntertwining' g := by
    refine LinearMap.ext fun l => ?_
    show (l : Module.Dual ℂ ℂ) (ofChar χ g⁻¹ 1) = ofChar ψ g ((l : Module.Dual ℂ ℂ) 1)
    rw [ofChar_apply, ofChar_apply, h, mul_one, map_inv]
    have hs := (l : Module.Dual ℂ ℂ).map_smul (((χ g)⁻¹ : ℂˣ) : ℂ) 1
    rw [smul_eq_mul, mul_one] at hs
    rw [hs, smul_eq_mul]
end GlobalTheory.DetEqv.Pairing
namespace GlobalTheory.DetEqv
open GlobalTheory.DetEqv.Pairing
end GlobalTheory.DetEqv


