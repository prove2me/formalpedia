-- Prove2me | solution 2 for GlobalTheory.ThLift.rhoH_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:08:37.738511+00:00
-- url     : https://prove2.me/submissions/6eed754e-e402-47d4-a1c0-3766651ce54a

import Mathlib
import Definitions.hex_6c.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsRootOfIsAlgClosed
import Definitions.hex_ea.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EeProd
import Definitions.hex_d8.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TowerUnitClassModPrimePowProperties
import Definitions.hex_54.hex_22.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsInvariantLift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.KZ GlobalTheory.CyclotomicQExpansion GlobalTheory.Glue
open scoped MatrixGroups
open GlobalTheory GlobalTheory.ThLift
theorem solution {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ} (X : Tower Ω ε) (H : Subgroup SL(2, ℤ)) (γ : H)
    (x : X.K) : rhoH X H γ x = X.sl (ofSL ((γ : SL(2, ℤ))⁻¹)) x := by 
  rfl
