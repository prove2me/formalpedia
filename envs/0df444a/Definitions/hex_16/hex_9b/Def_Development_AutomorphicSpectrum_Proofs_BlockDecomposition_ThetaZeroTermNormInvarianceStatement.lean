-- Prove2me | Definitions.hex_16.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaZeroTermNormInvarianceStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaZeroTermNormInvarianceStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T21:58:16.00622+00:00
-- url     : https://prove2.me/theorems/169b9195-c864-5411-81ef-9fb01f3242d5
-- title:
--   Theta Zero Term Norm Invariance Statement
-- statement:
--   Definitions and structural lemmas for Theta Zero Term Norm Invariance Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ThetaZeroTermNormInvarianceStatement.lean

import Mathlib
import Definitions.hex_74.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaZeroTermNormInvariance
import Mathlib
import Definitions.hex_65.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsReps
import Definitions.hex_2d.hex_f1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitValueZeroDiagonalNormStatement
import Definitions.hex_21.hex_41.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FieldValueZeroDiagonalNormStatement
import Definitions.hex_fb.hex_79.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RealWeilActionDiagonalStatement
import Definitions.hex_ad.hex_9d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProductFormulaGlobalCharacterStatement
import Definitions.hex_8b.hex_22.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProductFormulaModulusRationalStatement
import Definitions.hex_4a.hex_31.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormEqualsComplexAbsSqStatement
import Definitions.hex_6c.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalComponentRationalIdeleStatement
import Definitions.hex_2d.hex_bd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitPlaceEmbeddingPropertiesStatement
import Definitions.hex_d1.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdelicRealPartPropertiesStatement
import Definitions.hex_93.hex_96.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedStandardValuesAtIntegralStatement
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


