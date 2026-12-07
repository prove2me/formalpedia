-- Prove2me | Definitions.hex_df.hex_18.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormLocalCentralScalarsEqOneStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormLocalCentralScalarsEqOneStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T18:27:08.239422+00:00
-- url     : https://prove2.me/theorems/df18d775-6796-540a-b435-76b577e7dddf
-- title:
--   Norm Local Central Scalars Eq One Statement
-- statement:
--   Definitions and structural lemmas for Norm Local Central Scalars Eq One Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormLocalCentralScalarsEqOneStatement.lean

import Mathlib
import Definitions.hex_43.hex_61.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormLocalCentralScalarsEqOne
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


