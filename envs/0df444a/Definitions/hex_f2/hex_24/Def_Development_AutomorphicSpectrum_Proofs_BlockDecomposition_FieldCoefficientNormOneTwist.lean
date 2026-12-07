-- Prove2me | Definitions.hex_f2.hex_24.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FieldCoefficientNormOneTwist
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FieldCoefficientNormOneTwist
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T23:40:14.391625+00:00
-- url     : https://prove2.me/theorems/f22405d4-d0c7-5e54-8bd3-44216362f099
-- title:
--   Field Coefficient Norm One Twist
-- statement:
--   Definitions and structural lemmas for Field Coefficient Norm One Twist, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FieldCoefficientNormOneTwist.lean

import Mathlib
import Definitions.hex_65.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsReps
import Definitions.hex_74.hex_69.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalNormAtInertPlaceStatement
import Definitions.hex_2d.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilInducedRepresentationHypothesis
import Definitions.hex_f7.hex_15.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalThetaCentralCharacter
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
namespace GlobalTheory.CompanionTheory.FexTheta.FieldNormOne
open Ad3.K.GL2LocalData
end GlobalTheory.CompanionTheory.FexTheta.FieldNormOne


