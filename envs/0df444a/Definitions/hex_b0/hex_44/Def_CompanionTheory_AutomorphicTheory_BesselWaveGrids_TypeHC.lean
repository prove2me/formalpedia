-- Prove2me | Definitions.hex_b0.hex_44.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_TypeHC
-- name    : CompanionTheory_AutomorphicTheory_BesselWaveGrids_TypeHC
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T18:46:02.972055+00:00
-- url     : https://prove2.me/theorems/b044f285-2e72-5341-becc-7072f8c00676
-- title:
--   Type HC
-- statement:
--   Definitions and structural lemmas for Type HC, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/BesselWaveGrids/TypeHC.lean

import Definitions.hex_8a.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SupExistsOfInterlaced
import Definitions.hex_51.hex_9a.Def_CompanionTheory_AutomorphicTheory_PieriRules_PieriDegreeBounds_ImportsBisTer
import Mathlib
import Definitions.hex_14.hex_ae.Def_CompanionTheory_AutomorphicTheory_PieriRules_PieriDegreeBounds_NumericalFamilyShapeGaps
import Definitions.hex_0d.hex_03.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_TensorDecompositionInjectiveParameters
import Definitions.hex_63.hex_d9.Def_CompanionTheory_AutomorphicTheory_PieriRules_PieriDegreeBounds_DiscreteSeriesUnitarySmoothBasicImports
import Definitions.hex_51.hex_4f.Def_CompanionTheory_AutomorphicTheory_PieriRules_PieriDegreeBounds_IsFRepDualStandardUnitaryRep
import Definitions.hex_89.hex_5b.Def_CompanionTheory_AutomorphicTheory_PieriRules_PieriDegreeBounds_WeilFormulaIntegrableComplexImports
import Definitions.hex_7e.hex_33.Def_CompanionTheory_AutomorphicTheory_PieriRules_PieriDegreeBounds_IsHaarOnIffGroupsUnitaryUnipotentImports
import Definitions.hex_70.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_GapCoefficientBoundStatement
import Definitions.hex_68.hex_01.Def_CompanionTheory_AutomorphicTheory_PieriRules_PieriDegreeBounds_BesselCharacterUnipotentRadicalPropertiesImports
import Definitions.hex_ad.hex_69.Def_CompanionTheory_AutomorphicTheory_PieriRules_PieriDegreeBounds_BesselSubgroupParameterMeasurePreservingImports
import Definitions.hex_85.hex_35.Def_CompanionTheory_HarishChandraModules_NonemptyRepresentations_TypeHW
import Definitions.hex_a0.hex_fc.Def_CompanionTheory_HarishChandraModules_NonemptyRepresentations_IsData
import Definitions.hex_25.hex_09.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ContinuousMulMt
import Definitions.hex_30.hex_ac.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExistsPlaceWithVectors
import Definitions.hex_e8.hex_08.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SettingExistence
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
noncomputable section
namespace CompanionTheory.WaveGrid.TypeHC
section param
open PI.UpqRep PI.HwUniqW GlobalTheory.BesselFrame GlobalTheory.SupNonzero
variable {k r : ℕ} {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {z : Fin (2 * r + k + 1) → ℂ} {π : Mx k r → (W →L[ℂ] W)}
end param
end CompanionTheory.WaveGrid.TypeHC


