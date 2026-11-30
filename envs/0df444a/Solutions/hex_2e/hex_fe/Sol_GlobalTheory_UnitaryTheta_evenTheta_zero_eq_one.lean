-- Prove2me | solution 1 for GlobalTheory.UnitaryTheta.evenTheta_zero_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T06:01:12.215016+00:00
-- url     : https://prove2.me/submissions/235a280d-aab1-4956-8edc-7cddeea12b8d

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_7d.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsAddHaarMeasurePi
import Definitions.hex_8c.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IntMIffInt
import Definitions.hex_d6.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InducedTypeThetaGenusOnePermutes
import Definitions.hex_93.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaTranslationIntertwinerUnitary
import Definitions.hex_06.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AdmissibleCharactersExist
import Definitions.hex_df.hex_30.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaSpaceSelfDualPairAtMostLine
import Definitions.hex_4e.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OddThetaFunctionExistenceUniqueness
import Definitions.hex_e5.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIntegerMapEqHalfOneAddSqrt
import Definitions.hex_49.hex_47.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoordsAlongOrthonormalRealSubfieldBasis
import Definitions.hex_3f.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OrthoProductThetaMemThetaSpaceOfLattice
import Definitions.hex_37.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MeanSquareOrthoProductThetaEqProd
import Definitions.hex_94.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeisenbergReproducingKernelSumSpec
import Definitions.hex_f1.hex_21.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PhDetMulIntegral
import Definitions.hex_5c.hex_79.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegralHeisKerSumDiag
import Definitions.hex_5d.hex_95.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaPullbackConstantSqEqDet
import Theorems.hex_94.hex_67.Thm_GlobalTheory_UnitaryTheta_HalfPeriod_exists_basis_lamOf
import Theorems.hex_f0.hex_92.Thm_GlobalTheory_NormSum_exists_integer_map_eq_w0
import Theorems.hex_aa.hex_ba.Thm_GlobalTheory_OddTheta_sgStar_laws
import Theorems.hex_ae.hex_d5.Thm_GlobalTheory_ThetaInter_lam_mul_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.UnitaryTheta
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum MeasureTheory
open scoped BigOperators
namespace GlobalTheory.UnitaryTheta
theorem _root_.solution (D : D7) (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) (hC : Crv D cc δ) (t0 : ℂ)
    (ht : GL3Theta.IsTwoTorsionPointUnkilled D (lamOf D cc δ) t0) : GL3Theta.th0 (lamOf D cc δ) t0 0 = 1 := by
  have hL := HalfPeriod.exists_basis_lamOf D cc δ hC
  obtain ⟨a, ha⟩ := GlobalTheory.NormSum.exists_integer_map_eq_w0 D
  refine div_self (mul_ne_zero ?_ (Complex.exp_ne_zero _))
  rw [zero_add, Ne, (GlobalTheory.OddTheta.sgStar_laws _ hL).2.1]
  intro h
  have := GlobalTheory.ThetaInter.lam_mul_mem a h
  rw [ha] at this
  exact ht.2.1 this
end GlobalTheory.UnitaryTheta
