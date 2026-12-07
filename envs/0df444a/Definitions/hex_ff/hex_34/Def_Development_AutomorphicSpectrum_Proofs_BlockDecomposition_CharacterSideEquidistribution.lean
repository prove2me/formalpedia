-- Prove2me | Definitions.hex_ff.hex_34.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CharacterSideEquidistribution
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CharacterSideEquidistribution
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T23:19:19.393933+00:00
-- url     : https://prove2.me/theorems/ff34b9c3-1646-52a2-a770-93c8053ce224
-- title:
--   Character Side Equidistribution
-- statement:
--   Definitions and structural lemmas for Character Side Equidistribution, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CharacterSideEquidistribution.lean

import Mathlib
import Definitions.hex_0b.hex_13.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_BaseOneSide_PsiSide
import Definitions.hex_eb.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThPr
import Definitions.hex_fd.hex_93.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MeasurablePureAdelicFunctionStatement
import Definitions.hex_c9.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ModuleRayEqPowDegreeStatement
import Definitions.hex_23.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaSeriesVanishesLargeModuleStatement
import Definitions.hex_01.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaSeriesUniformBoundCompactStatement
import Definitions.hex_19.hex_47.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchimedeanCutoffContinuousCompactSupportStatement
import Definitions.hex_e0.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FinitePlaceCutoffContinuousCompactSupportStatement
import Definitions.hex_66.hex_6b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PureFunctionEnlargeFiniteSetStatement
import Definitions.hex_97.hex_86.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PureFunctionTranslateRayUnitsStatement
import Definitions.hex_45.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PureFunctionThetaSeriesInvarianceStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology Filter
open GroundTheory.Global PositivityTheory.Rg.Base1
open scoped ENNReal NNReal Classical
namespace GlobalTheory.CompanionTheory.BasePsi
variable {F : Type} [Field F] [NumberField F]
end GlobalTheory.CompanionTheory.BasePsi
end


