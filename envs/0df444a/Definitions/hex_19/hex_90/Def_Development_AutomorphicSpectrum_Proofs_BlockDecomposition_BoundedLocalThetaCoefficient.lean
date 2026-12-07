-- Prove2me | Definitions.hex_19.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BoundedLocalThetaCoefficient
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BoundedLocalThetaCoefficient
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-07T00:32:25.424733+00:00
-- url     : https://prove2.me/theorems/1990fe6c-41cb-5c92-bbe5-ae18ece78581
-- title:
--   Bounded Local Theta Coefficient
-- statement:
--   Definitions and structural lemmas for Bounded Local Theta Coefficient, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/BoundedLocalThetaCoefficient.lean

import Mathlib
import Definitions.hex_65.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsReps
import Definitions.hex_bc.hex_be.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistedCoefficientMeasurableBounded
import Definitions.hex_11.hex_28.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistedLocalThetaBoundedIntegral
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
namespace GlobalTheory.CompanionTheory.FexBound
end GlobalTheory.CompanionTheory.FexBound


