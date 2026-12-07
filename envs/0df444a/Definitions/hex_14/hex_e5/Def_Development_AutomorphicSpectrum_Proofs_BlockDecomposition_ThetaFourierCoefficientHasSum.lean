-- Prove2me | Definitions.hex_14.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaFourierCoefficientHasSum
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaFourierCoefficientHasSum
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-07T02:28:36.522481+00:00
-- url     : https://prove2.me/theorems/14e59d63-6117-534e-b9b5-bcf245c4ef21
-- title:
--   Theta Fourier Coefficient Has Sum
-- statement:
--   Definitions and structural lemmas for Theta Fourier Coefficient Has Sum, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ThetaFourierCoefficientHasSum.lean

import Mathlib
import Definitions.hex_65.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsReps
import Definitions.hex_50.hex_6b.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_PureThetaTransfer_ConstantTermModerateGrowth
import Definitions.hex_35.hex_8d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RealWeilActionLocalBoundContinuousStatement
import Definitions.hex_3e.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SummableInverseQuarticOverLatticeStatement
import Definitions.hex_91.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitMeasureFiniteCompactSupportStatement
import Definitions.hex_d8.hex_09.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistedCoefficientMeasurableBoundedStatement
import Definitions.hex_d6.hex_17.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProductThetaLocallyConstantBoundedStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 Ad3.K.QuadraticBaseChangeGL3.Th
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open Ad3.R (G2 Jd md KA LInv IsLoc2 pt pri dia2)
open scoped NumberField.AdeleRing ValuativeRel
open GroundTheory.Global.AdicLiesOver
open GlobalTheory.CompanionTheory.FexTheta
noncomputable section
namespace GlobalTheory.CompanionTheory.FexTheta
end GlobalTheory.CompanionTheory.FexTheta


