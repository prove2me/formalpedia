-- Prove2me | Definitions.hex_7a.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBWittConstantNonzero
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBWittConstantNonzero
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-18T13:57:45.354938+00:00
-- url     : https://prove2.me/theorems/7aba1bba-09c0-5a2d-96a1-77bfc4f90924
-- title:
--   Config BWitt Constant Nonzero
-- statement:
--   Definitions and structural lemmas for Config BWitt Constant Nonzero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigBWittConstantNonzero.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_c9.hex_b8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsPairOfIsTriple
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_1c.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocUnifSum
import Definitions.hex_44.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RatStab
import Definitions.hex_5c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SetIntegralEqZeroOfMulRight
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_ef.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondConfigurationTripleCompatible
import Definitions.hex_44.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenIntertwinerRestrictionCharacter
import Definitions.hex_c1.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedEvaluationCompatibleLevi
import Definitions.hex_5d.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedEvaluationSeesaw
import Definitions.hex_f7.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsotropicPhaseAdditive
import Definitions.hex_99.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsotropicPhaseRationalValueStatement
import Definitions.hex_27.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdditiveHomogeneousFunctionalLinearStatement
import Definitions.hex_55.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedMixedModelEvaluationStatement
import Definitions.hex_7d.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedMixedModelIntertwinesStatement
import Definitions.hex_fa.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedMixedModelSupportStatement
import Definitions.hex_ee.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedMixedModelEquivarianceStatement
import Definitions.hex_d2.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedMixedModelVanishingStatement
import Definitions.hex_8a.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenIntertwinerRestrictionRankStatement
import Definitions.hex_e3.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlanePairRestrictionStatement
import Definitions.hex_20.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlanePairLocalFactorStatement
import Definitions.hex_84.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaSumInvariantRationalUnitaryStatement
import Definitions.hex_b2.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSpaceStatement
import Definitions.hex_3f.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGoodSchrodingerModelStatement
import Definitions.hex_34.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeCharactersRestrictionEtaStatement
import Definitions.hex_2a.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaEvaluationZeroConeStatement
import Definitions.hex_60.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentHaarFundamentalDomainUnitStatement
import Definitions.hex_a3.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBTripleEvaluationCompatibleStatement
import Definitions.hex_fc.hex_84.Def_Development_AutomorphicArithmetic_DivisorFrames_SkewFormHermitianTwist
import Definitions.hex_a7.hex_52.Def_Development_AutomorphicArithmetic_DivisorFrames_ExistsWittPartner
import Definitions.hex_dc.hex_71.Def_Development_AutomorphicArithmetic_DivisorFrames_UnipotentCompactFundamentalDomain
import Definitions.hex_22.hex_e8.Def_Development_AutomorphicArithmetic_DivisorFrames_ThetaCountableFunctionalBound
import Definitions.hex_50.hex_95.Def_Development_AutomorphicArithmetic_DivisorFrames_ThetaPairPlaneIntegral
import Definitions.hex_33.hex_27.Def_Development_AutomorphicArithmetic_DivisorFrames_ThetaPairPlaneUnipotent
import Definitions.hex_6b.hex_0d.Def_Development_AutomorphicArithmetic_DivisorFrames_UnipotentPhaseNontrivial
import Definitions.hex_e7.hex_c1.Def_Development_AutomorphicArithmetic_DivisorFrames_PairRestrictsAlongAdaptedPlane
import Definitions.hex_da.hex_ca.Def_Development_AutomorphicArithmetic_DivisorFrames_PairRestrictionCompatibleWithModels
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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
open GlobalTheory.ConeSmallUnf
noncomputable section
namespace GlobalTheory.ConeSmallUnf.CTerm
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {B : Base F E}
  {n d n₁ d₁ : ℕ} {X : Spc F E n} {W : Spc F E d} {X₁ : Spc F E n₁} {W₁ : Spc F E d₁} {M : Model σ X W} {M₂ : Model σ X₁ W}
  {M₃ : Model σ X₁ W₁} {H : Plane E n n₁} {H' : Plane E d d₁} {j₀ j₁ i₀ i₁ : ℕ} {χX χW : Chr F E} {om : Rep σ X W}
  {om₂ : Rep σ X₁ W} {r s r₁ s₁ r' s' : ℕ} {e₁ : Fn F n d →ₗ[ℂ] Fn F n₁ d} {e₀ : Fn F n₁ d →ₗ[ℂ] Fn F n₁ d₁}
local instance borelUA (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) : BorelSpace (UA σ J) := ⟨rfl⟩
end GlobalTheory.ConeSmallUnf.CTerm
end


