-- Prove2me | Definitions.hex_64.hex_7c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaCentralCharacterAtZeroStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaCentralCharacterAtZeroStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T22:01:06.290499+00:00
-- url     : https://prove2.me/theorems/647c77ac-5886-5ea0-9210-066ed0b83751
-- title:
--   Theta Central Character At Zero Statement
-- statement:
--   Definitions and structural lemmas for Theta Central Character At Zero Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ThetaCentralCharacterAtZeroStatement.lean

import Mathlib
import Definitions.hex_21.hex_be.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaCentralCharacterAtZero
import Definitions.hex_50.hex_6b.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_PureThetaTransfer_ConstantTermModerateGrowth
import Definitions.hex_6b.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OmR
import Definitions.hex_7d.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TorusAverageIdentity
import Definitions.hex_01.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsFinsetFinAtMemIntegralGL
import Definitions.hex_f9.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RealWeilActionCentralCharacterStatement
import Definitions.hex_e0.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalThetaCentralCharacterStatement
import Definitions.hex_7a.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SpecialDatumCentralCharacterAtZeroStatement
import Definitions.hex_2c.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedCentralScalarsTrivialStatement
import Definitions.hex_93.hex_96.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedStandardValuesAtIntegralStatement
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


