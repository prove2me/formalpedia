-- Prove2me | solution 1 for GlobalTheory.FracPrim.bd_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:58:47.097921+00:00
-- url     : https://prove2.me/submissions/d20f33fa-f572-4b82-8743-fc80ecedf663

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_51.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelUnitJPolynomialBoundedDenominatorsStatement
import Definitions.hex_8a.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PrincipalCongruenceFunctionMemAdjoinJSiegelUnitsStatement
import Definitions.hex_8f.hex_74.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PrimitiveConstMulOfBoundedExpansionStatement
import Definitions.hex_ba.hex_81.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPrimitiveExpansionQuotientLevelOne
import Theorems.hex_15.hex_fc.Thm_GlobalTheory_KZ_Betti_mem_potSub
import Theorems.hex_32.hex_3e.Thm_GlobalTheory_KZ_Betti_mem_trivSub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.KZ.Betti.mem_potSub
attribute [local simp] GlobalTheory.KZ.Betti.mem_trivSub



set_option autoImplicit false
open scoped MatrixGroups
open GlobalTheory.KZ GlobalTheory.Glue GlobalTheory.K5 GlobalTheory.KummerEisensteinGalois
noncomputable section
open GlobalTheory GlobalTheory.FracPrim
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ}
namespace GlobalTheory.FracPrim
theorem _root_.solution (X : Tower Ω ε) : Bd X 1 := by
  refine ⟨∅, 1, one_pos, fun r => ?_⟩
  rw [map_one, HahnSeries.coeff_one]
  split_ifs
  · exact ⟨one_mem _, by simpa using isIntegral_one⟩
  · exact ⟨zero_mem _, by simpa using isIntegral_zero⟩
end GlobalTheory.FracPrim
