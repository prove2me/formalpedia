-- Prove2me | Definitions.hex_c6.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormRealCentralCharacterEqOne
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormRealCentralCharacterEqOne
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T17:36:39.528194+00:00
-- url     : https://prove2.me/theorems/c6cc46e7-a553-5c9a-8b93-047367ce00fe
-- title:
--   Norm Real Central Character Eq One
-- statement:
--   Definitions and structural lemmas for Norm Real Central Character Eq One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormRealCentralCharacterEqOne.lean

import Mathlib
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
namespace GlobalTheory.CompanionTheory.CenTheta
end GlobalTheory.CompanionTheory.CenTheta


