-- Prove2me | solution 1 for GlobalTheory.UlCusp.S_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T18:19:59.328405+00:00
-- url     : https://prove2.me/submissions/3d7f1ab1-fe47-48a7-b134-93932c0f3478

import Mathlib
import Definitions.hex_6c.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsRootOfIsAlgClosed
import Definitions.hex_ea.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EeProd
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_50.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MulOfIsPrimitiveIntegralHahnGauss
import Definitions.hex_8b.hex_67.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaDerivationHahnSeriesLeibnizAddConst
import Definitions.hex_b9.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsLogDerivQExpansionModPrimePowUnique
import Definitions.hex_69.hex_66.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLogDerivQExpansionModPrimePowOfTranslationStatement
import Definitions.hex_70.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsAlgClosureOfTower
import Theorems.hex_d8.hex_bd.Thm_GlobalTheory_HasQExpansion_sub
import Theorems.hex_4b.hex_1c.Thm_GlobalTheory_QFam_HasQ_sub


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups
open GlobalTheory.KZ GlobalTheory.CyclotomicQExpansion GlobalTheory.Glue
noncomputable section
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.UlCusp
variable {Ω : Type} [Field Ω]
namespace GlobalTheory.UlCusp
theorem _root_.solution (ε : Ω →+* ℂ) (b : ℚ) {d : ℚ} (hd : 0 < d) (c : Ω) (χ : HahnSeries ℚ Ω) :
    sub ε 1 b d (c • χ) = c • sub ε 1 b d χ := by
  ext r; rw [HahnSeries.coeff_smul, coeff_S ε b hd, coeff_S ε b hd, HahnSeries.coeff_smul, smul_eq_mul, smul_eq_mul]; ring
end GlobalTheory.UlCusp
