-- Prove2me | solution 2 for GlobalTheory.TypeStep.chiP_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:43:31.435054+00:00
-- url     : https://prove2.me/submissions/10e9769b-534b-47e5-852d-6adf64163160

import Mathlib
import Definitions.hex_f6.hex_19.Def_Formalism_LocalToGlobal_Divisibility_QLocTied
import Definitions.hex_03.hex_44.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_HostPins
import Definitions.hex_27.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsUnrM
import Definitions.hex_60.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsNrm
import Definitions.hex_b9.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAddHaarCompletionIntegralMatricesVolOne
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
import Definitions.hex_39.hex_34.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsOpenIsCompactParahoricGLCompletionStatement
import Definitions.hex_c9.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BlockUpperTriangularGLMulDetInvStatement
import Definitions.hex_72.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ParahoricTypeRCMulInvMemStatement
import Definitions.hex_a2.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ParahoricCharacterMulOfTameStatement
import Definitions.hex_45.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTypeDimensionAndLocalIntegralsDegreeOne
import Theorems.hex_92.hex_d7.Thm_GlobalTheory_TypeStep_bAA_mul
import Theorems.hex_ae.hex_10.Thm_GlobalTheory_TypeStep_bDD_mul
import Theorems.hex_88.hex_a7.Thm_GlobalTheory_TypeStep_unitCharExtendedByZero_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix NumberField IsDedekindDomain Formalism.BasicNotions Formalism.DoubleCosetMeasures Formalism.L2.Host Formalism.L2.DIV Formalism.L2.DIV.QLoc GlobalTheory.Mem.HD
noncomputable section
open GlobalTheory GlobalTheory.TypeStep
variable {F : Type} [Field F] {r c : ℕ}
namespace GlobalTheory.TypeStep
theorem _root_.solution (nrm : AbsoluteValue F ℝ) (δ : Fˣ →* ℂˣ) {p q : GL (Fin (r + c)) F}
    (hp : bDA (p : Matrix (Fin (r + c)) (Fin (r + c)) F) = 0)
    (hq : bDA (q : Matrix (Fin (r + c)) (Fin (r + c)) F) = 0) :
    chiP nrm δ (p * q) = chiP nrm δ p * chiP nrm δ q := by
  unfold chiP
  rw [bAA_mul hp hq, bDD_mul hp hq, det_mul, det_mul, map_mul, map_mul, unitCharExtendedByZero_mul,
    Real.mul_rpow (nrm.nonneg _) (nrm.nonneg _), Real.mul_rpow (nrm.nonneg _) (nrm.nonneg _)]
  push_cast
  ring
end GlobalTheory.TypeStep
