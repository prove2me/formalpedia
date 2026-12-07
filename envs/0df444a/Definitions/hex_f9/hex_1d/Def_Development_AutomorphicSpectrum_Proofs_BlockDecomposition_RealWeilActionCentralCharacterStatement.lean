-- Prove2me | Definitions.hex_f9.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RealWeilActionCentralCharacterStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RealWeilActionCentralCharacterStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T18:19:51.667484+00:00
-- url     : https://prove2.me/theorems/f91da87b-c23a-56b5-91cf-67197b9c0d4d
-- title:
--   Real Weil Action Central Character Statement
-- statement:
--   Definitions and structural lemmas for Real Weil Action Central Character Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RealWeilActionCentralCharacterStatement.lean

import Mathlib
import Definitions.hex_07.hex_63.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RealWeilActionCentralCharacter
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


