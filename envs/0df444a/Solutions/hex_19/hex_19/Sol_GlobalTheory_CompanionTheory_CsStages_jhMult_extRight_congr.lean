-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CsStages.jhMult_extRight_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T07:38:53.154167+00:00
-- url     : https://prove2.me/submissions/476cec0f-61a6-4168-93bc-5ae614b0c3d4

import Mathlib
import Definitions.hex_0a.hex_c0.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ZelevinskyJacquet_ZelevinskyCosocles_LUnlinkedComm
import Definitions.hex_9f.hex_f1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IrreducibleAdmissibleGL_69e19a0de021488a
import Definitions.hex_a9.hex_15.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSubquotientOfEquiv
import Definitions.hex_68.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_JacquetModuleInStagesRefinedBlocks
import Definitions.hex_ca.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RelativeJacquetPiExteriorTensorEquivNormalized
import Definitions.hex_a9.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSubquotientRelativeJacquetBlockLevi
import Definitions.hex_86.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PiExteriorTensorFlattenedIndexEquivNested
import Definitions.hex_88.hex_27.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ParabolicModulusSqrtCharRefinedBlocksInStages
import Definitions.hex_d3.hex_12.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FinSigmaFinEquivSymmStrictMonoToLex
import Definitions.hex_b7.hex_11.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JordanHolderMultiplicityJacquetEqBorelJacquetOfS
import Definitions.hex_18.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JhMultMulLeOfSteps
import Definitions.hex_74.hex_08.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsIrreducibleSubquotientTwoBlockConstituents
import Definitions.hex_07.hex_45.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsIrreducibleIffOfLinearEquiv
import Definitions.hex_e1.hex_45.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetMultiplicityTransitiveLe
import Theorems.hex_d9.hex_fd.Thm_GlobalTheory_SmGL_MultiIrr_tensorCons_tmul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult Zc Zc.Cos GlobalTheory.JacStages
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CsStages
open GlobalTheory.ParIndExact TensorProduct
open GlobalTheory.SmGL.MultiIrr (tensorCons tensorCons_tmul)
variable {G H V W U V' : Type} [Group G] [Group H] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V'] [Module ℂ V']
namespace GlobalTheory.CompanionTheory.CsStages
theorem _root_.solution {σ : Representation ℂ H V} {ρ : Representation ℂ H V'} (φ : σ.Equiv ρ)
    (A : Representation ℂ G W) (Z : Representation ℂ (G × H) U) :
    jhMult Z (extTensor A σ) = jhMult Z (extTensor A ρ) :=
  jhMult_congr_right Z (Representation.Equiv.mk
    (LinearEquiv.ofBijective (extTensorMapRight A φ.toIntertwiningMap).toLinearMap
      ⟨Module.Flat.lTensor_preserves_injective_linearMap _ φ.injective,
        LinearMap.lTensor_surjective W φ.surjective⟩)
    (extTensorMapRight A φ.toIntertwiningMap).isIntertwining')
end GlobalTheory.CompanionTheory.CsStages
