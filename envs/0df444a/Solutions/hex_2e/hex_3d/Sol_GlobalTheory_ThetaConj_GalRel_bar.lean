-- Prove2me | solution 1 for GlobalTheory.ThetaConj.GalRel.bar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T06:26:27.160117+00:00
-- url     : https://prove2.me/submissions/0ccf5228-e8e7-4202-9e69-6a8c26e49cd1

import Mathlib
import Definitions.hex_7d.hex_10.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InducedTypeThetaGenusOnePermutesStatement
import Definitions.hex_92.hex_40.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GaloisConjTorsionTranslatesOddThetaProductStatement
import Definitions.hex_fa.hex_24.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CmThetaComplexConjugationCompatibleStatement
import Definitions.hex_9c.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CmThetaTaylorCoeffAlgebraicAndConjugateStatement
import Definitions.hex_8f.hex_44.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaSpaceSelfDualPairAtMostLineStatement
import Definitions.hex_6d.hex_85.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GalStarComplexMultiplicationPointsStatement
import Definitions.hex_4e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GaloisTaylorSeriesCanonicalOddThetaAllStatement
import Definitions.hex_eb.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegralJAndAlgebraicDataStatement
import Definitions.hex_1b.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IdealPeriodLatticeOfCurveDatumStatement
import Definitions.hex_a6.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OddThetaFunctionExistenceUniquenessStatement
import Definitions.hex_fd.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TaylorCoeffConjugateSeriesStatement
import Definitions.hex_f6.hex_64.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaTranslationIntertwinerUnitaryStatement
import Definitions.hex_f1.hex_71.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoordsAlongOrthonormalRealSubfieldBasisStatement
import Definitions.hex_85.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OrthoProductThetaMemThetaSpaceOfLatticeStatement
import Definitions.hex_d5.hex_25.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HalfPeriodThetaDifferentiableAndSignedTranslateIStatement
import Definitions.hex_25.hex_09.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HasSumTaylorCoordinateSpaceEntireStatement
import Definitions.hex_27.hex_87.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ConjProdCompLinearFormsOfCoeffConjStatement
import Definitions.hex_f9.hex_10.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsAlgClosureEmbeddingExtendingOnAlgebraicStatement
import Definitions.hex_30.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsHomLatticeCommensurableOrthonormalStatement
import Definitions.hex_69.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaIntertwinerPairEqSumCorrespondingRepresentaStatement
import Definitions.hex_00.hex_81.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TwistedTranslateClassInvariantOfMemThetaSpaceStatement
import Definitions.hex_29.hex_43.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ConjugateLatticeEqClosureIndependentPairStatement
import Definitions.hex_28.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TorsionTranslateMemThetaPullbackSpanStatement
import Definitions.hex_d6.hex_66.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormalisedThetaPullbackMemTorsionTranslatesSpanAStatement
import Definitions.hex_33.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TorsionMapCarriesTorusLatticesStatement
import Definitions.hex_df.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TorsionTranslatesSpanTaylorCoeffsAlgebraicStatement
import Definitions.hex_e5.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIntegerMapEqHalfOneAddSqrt
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_18.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_PderivIterEqPderivListOfDifferentiableOn
import Definitions.hex_b2.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsTraceCompatibleTorusEmbeddingStandardTorus
import Definitions.hex_d4.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaVacuaConjugatesCmPoints
import Theorems.hex_fc.hex_12.Thm_GlobalTheory_ThetaConj_vBar_invol
import Theorems.hex_1c.hex_d0.Thm_GlobalTheory_ThetaConj_vBar_sub
import Theorems.hex_c4.hex_ec.Thm_GlobalTheory_ThetaConj_vBar_mem
import Theorems.hex_5b.hex_97.Thm_GlobalTheory_ThetaConj_vBar_mem_iff
import Theorems.hex_06.hex_6d.Thm_GlobalTheory_ThetaConj_cBar_aU
import Theorems.hex_6f.hex_87.Thm_GlobalTheory_ThetaConj_CjF_bar

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum GlobalTheory.ThetaConj
open scoped BigOperators
noncomputable section
open GlobalTheory GlobalTheory.ThetaConj
variable {D : D7} {N N' r : ℕ}
namespace GlobalTheory.ThetaConj
namespace GalRel
theorem _root_.solution {T T' : Tor D} {M : IntermediateField ℚ ℂ} {ρ : M →ₐ[ℚ] ℂ}
    {b : Fin r → Matrix (Fin N') (Fin N) D.host.E} {k : ℕ} {F F' : VC D N N' → ℂ}
    (h : GalRel D T T' M ρ b k F F')
    (he : ∀ G : VC D N N' → ℂ, fnConj D M (rhoBar M ρ) G = cBar D (fnConj D M ρ G)) :
    GalRel D T (torBar D T') M (rhoBar M ρ) b k F (cBar D F') := by
  obtain ⟨R, h1, h2⟩ := h
  refine ⟨fun x x' => R x (vBar D x'), fun x x' y y' hx hy => ?_, fun Y hY hK => ?_⟩
  · beta_reduce; rw [vBar_sub]; exact h1 _ _ _ _ hx hy
  obtain ⟨h3, h4, h5, h6⟩ := h2 Y hY hK
  refine ⟨fun x hx => ?_, fun x' hx' => h4 _ (vBar_mem_iff.2 hx'), fun x x' hR => ?_, fun x x' hR hx => ?_⟩
  · obtain ⟨x', hx', hR⟩ := h3 x hx
    exact ⟨vBar D x', vBar_mem hx', by beta_reduce; rwa [vBar_invol]⟩
  · rw [h5 _ _ hR, vBar_mem_iff]
  · rw [← cBar_aU]
    exact (h6 _ _ hR hx).bar (he _)
end GalRel
end GlobalTheory.ThetaConj
