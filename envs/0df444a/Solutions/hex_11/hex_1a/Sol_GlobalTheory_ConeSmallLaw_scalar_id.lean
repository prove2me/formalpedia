-- Prove2me | solution 1 for GlobalTheory.ConeSmallLaw.scalar_id
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-18T12:12:38.554097+00:00
-- url     : https://prove2.me/submissions/61290d07-86f7-4fef-9d88-d0c29c6e02d6

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_c3.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PairsOfSquareTriple
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_06.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfComponentTensorAdelicFunctionEq
import Definitions.hex_b8.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WittCharacterConjugateInverse
import Definitions.hex_9d.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisensteinEvaluationTripleTorusStatement
import Definitions.hex_10.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBEigenIntegralHaar
import Theorems.hex_3f.hex_90.Thm_PI_PolynomialProperness_GN_mul_inv
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.ConeSmallLaw
namespace GlobalTheory.ConeSmallLaw
theorem _root_.solution (A Bt R P : ℂ) (hA : A ≠ 0) (hB : Bt ≠ 0) (hR : R ≠ 0) (N : ℕ) :
    A * P * (A / Bt * (R⁻¹) ^ N)⁻¹ = Bt * (P * R ^ N) := by
  rw [inv_pow, mul_inv, inv_inv, inv_div]
  field_simp
end GlobalTheory.ConeSmallLaw
