-- Prove2me | Definitions.hex_ab.hex_32.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormGlobalCentralScalarEqOneStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormGlobalCentralScalarEqOneStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T20:13:53.773218+00:00
-- url     : https://prove2.me/theorems/ab32d0bb-db2a-57db-8411-f62d2f8b7f19
-- title:
--   Norm Global Central Scalar Eq One Statement
-- statement:
--   Definitions and structural lemmas for Norm Global Central Scalar Eq One Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormGlobalCentralScalarEqOneStatement.lean

import Mathlib
import Definitions.hex_c5.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormGlobalCentralScalarEqOne
import Definitions.hex_50.hex_6b.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_PureThetaTransfer_ConstantTermModerateGrowth
import Definitions.hex_6b.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OmR
import Definitions.hex_7d.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TorusAverageIdentity
import Definitions.hex_01.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsFinsetFinAtMemIntegralGL
import Definitions.hex_51.hex_29.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormRealCentralCharacterEqOneStatement
import Definitions.hex_df.hex_18.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormLocalCentralScalarsEqOneStatement
import Definitions.hex_2c.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedCentralScalarsTrivialStatement
import Definitions.hex_d1.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdelicRealPartPropertiesStatement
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


