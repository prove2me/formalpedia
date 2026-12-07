-- Prove2me | Definitions.hex_93.hex_96.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedStandardValuesAtIntegralStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedStandardValuesAtIntegralStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T19:42:44.211548+00:00
-- url     : https://prove2.me/theorems/9396c37d-96fe-566f-83cc-abbbdb690828
-- title:
--   Unramified Standard Values At Integral Statement
-- statement:
--   Definitions and structural lemmas for Unramified Standard Values At Integral Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnramifiedStandardValuesAtIntegralStatement.lean

import Mathlib
import Definitions.hex_3a.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedStandardValuesAtIntegral
import Definitions.hex_50.hex_6b.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_PureThetaTransfer_ConstantTermModerateGrowth
import Definitions.hex_6b.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OmR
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
open GlobalTheory.CompanionTheory.CenTheta


