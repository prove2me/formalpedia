-- Prove2me | Definitions.hex_36.hex_d2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_ExistsLevelAndKTypeVectorForLeviInduction
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_ExistsLevelAndKTypeVectorForLeviInduction
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-19T03:32:03.502427+00:00
-- url     : https://prove2.me/theorems/36d26bd3-9997-53fd-8167-93a26c7da835
-- title:
--   Exists Level And KType Vector For Levi Induction
-- statement:
--   Definitions and structural lemmas for Exists Level And KType Vector For Levi Induction, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/ExistsLevelAndKTypeVectorForLeviInduction.lean

import Definitions.hex_62.hex_1e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_IntegralCompression_LAbove
import Definitions.hex_46.hex_62.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_UnipotentBlockMatrices_ClosedKernelMinors_BlkInvVal
import Definitions.hex_bf.hex_05.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_IntegralCompression_ContinuousEntryCharacters_CoLaws
import Definitions.hex_71.hex_f6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_IntegralCompression_ContinuousEntryCharacters_PiLaws
import Definitions.hex_31.hex_54.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_IntegralCompression_ContinuousEntryCharacters_LongWeylSwapsBlockDiagonal
import Definitions.hex_8b.hex_8c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_MaximalCompactUniqueArchFiniteDecomposition
import Definitions.hex_75.hex_0a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_UnipotentMemMaximalCompactFiniteIntegral
import Definitions.hex_ca.hex_e2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_ExistsLevelIndicatorUnipotentInvariant
import Definitions.hex_9d.hex_65.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_HaarDecompositionNormOneGl2
import Theorems.hex_5e.hex_6f.Thm_Formalism_FourierDecayAlt_P_LEx1_L1
import Theorems.hex_ff.hex_81.Thm_Formalism_FourierDecayAlt_P_LEx2_L1
import Theorems.hex_cf.hex_ee.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_C
import Theorems.hex_b9.hex_57.Thm_ReciprocityTheory_L2DbarEstimates_F_psi

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Filter Topology Matrix
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.CuspidalSpectrum GroundTheory.Automorphic.ArchWhittakerC UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.C UpperTheory.ConvolutionTheory.L1 PositivityTheory.Rg.Tf.Core PositivityTheory.Rg.Tf.Adel
open UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial.E UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial.EA
open scoped ComplexConjugate Classical InnerProductSpace
open scoped NumberField.AdeleRing
section SlopeTestRemainingChoices
variable {K : Type} [Field K] [NumberField K]
end SlopeTestRemainingChoices
section Aux2
variable {K : Type} [Field K] [NumberField K]
noncomputable def psi {m : ℕ} (α : KG K m → archCompact K m) (β : KG K m → AdelicGLn.integralFiniteGL K m)
    (f : archCompact K m → ℂ) (χ : AdelicGLn.integralFiniteGL K m → ℂ) (g : G1 K m) : ℂ :=
  if h : g ∈ KG K m then f (α ⟨g, h⟩) * χ (β ⟨g, h⟩) else 0
end Aux2
section Aux3
variable {K : Type} [Field K] [NumberField K]
end Aux3
section PrimeReciprocalSums
variable {K : Type} [Field K] [NumberField K]
end PrimeReciprocalSums


