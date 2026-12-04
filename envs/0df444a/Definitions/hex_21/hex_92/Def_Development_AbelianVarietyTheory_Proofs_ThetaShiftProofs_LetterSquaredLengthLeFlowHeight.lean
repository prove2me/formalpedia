-- Prove2me | Definitions.hex_21.hex_92.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_LetterSquaredLengthLeFlowHeight
-- name    : Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_LetterSquaredLengthLeFlowHeight
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T23:11:47.192862+00:00
-- url     : https://prove2.me/theorems/21925295-adb5-5f50-9ecf-06b74a689821
-- title:
--   Letter Squared Length Le Flow Height
-- statement:
--   Definitions and structural lemmas for Letter Squared Length Le Flow Height, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/LetterSquaredLengthLeFlowHeight.lean

import Mathlib
import Definitions.hex_7a.hex_09.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ModelsAt
import Definitions.hex_a8.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsSubspaceIsometric
import Definitions.hex_67.hex_46.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_AnVecTorusLetter
import Definitions.hex_bc.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TorusExtExponentialDerivativeBijectiveTangent
import Definitions.hex_08.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_HermFormRsmulRight
import Definitions.hex_ef.hex_90.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsLocalRingDual
import Definitions.hex_0e.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsIntegralDiscrMulOfTraceInt
import Definitions.hex_5a.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_CmMetrisedLineLengthsEqSectionLieNorms
import Definitions.hex_87.hex_93.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_SplitBaseChange
import Definitions.hex_c8.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsIsSplit
import Definitions.hex_5f.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsTauCanonicalIffOfIsPullDegTauBimult
import Definitions.hex_09.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_LieCombBaseChange
import Definitions.hex_87.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_LieBasisCoordinatesBijectiveTangent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.FreeQuotientRank
open Formalism.L2.Pj Formalism.L2.PjFree Formalism.L2.Pj.QAt Formalism.L2.LamCM GlobalTheory GlobalTheory.ArcQ GlobalTheory.LamF GlobalTheory.ArcCM
open scoped LaurentSeries
namespace GlobalTheory.LetterLen
section Scale
open ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
variable {A A' : Type} [CommRing A] [IsDomain A] [CommRing A'] [IsDomain A'] {f : A →+* A'} {D₀ : DegPre A}
  {D₁ : DegPre A'} (p : IsPullDeg f D₀ D₁)
end Scale
end GlobalTheory.LetterLen


