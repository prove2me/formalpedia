-- Prove2me | solution 1 for GlobalTheory.FracBd.eps_zeta
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:10:27.401948+00:00
-- url     : https://prove2.me/submissions/e350e6d8-16b7-4ac1-b5f6-c040a2b1673a

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_30.hex_67.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelUnitInTowerAnEqSiegelUnitOnComplex
import Definitions.hex_ce.hex_16.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelUnitQExpansionCoefficientsStatement
import Definitions.hex_27.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelUnitInTowerSlActionRowVectorStatement
import Definitions.hex_20.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasQExpansionOfLevelCoeffAndFunctionUnique
import Definitions.hex_a4.hex_62.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelUnitJPolynomialBoundedDenominators
import Theorems.hex_b3.hex_9b.Thm_GlobalTheory_KZ_SiegelMem_isIntegral_ee
import Theorems.hex_96.hex_91.Thm_GlobalTheory_KZ_SiegelMem_mem_range_of_isIntegral


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped MatrixGroups UpperHalfPlane
open GlobalTheory.KZ GlobalTheory.Glue GlobalTheory.K5 GlobalTheory.KummerEisensteinGalois GlobalTheory.Sieg
open GlobalTheory GlobalTheory.FracBd
open GlobalTheory.QFam
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω]
namespace GlobalTheory.FracBd
theorem _root_.solution [IsAlgClosed Ω] (ε : Ω →+* ℂ) {M : ℕ} (hM : 0 < M) :
    ε (eOm ε (1 / (M : ℚ))) = ee (1 / (M : ℂ)) := by
  have e : Complex.exp (2 * Real.pi * Complex.I * (((1 / (M : ℚ)) : ℚ) : ℂ)) = ee (1 / (M : ℂ)) := by
    unfold ee; push_cast; rfl
  unfold eOm
  rw [e]
  exact Function.invFun_eq (GlobalTheory.KZ.SiegelMem.mem_range_of_isIntegral ε (GlobalTheory.KZ.SiegelMem.isIntegral_ee hM))
end GlobalTheory.FracBd
