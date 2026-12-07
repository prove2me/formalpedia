-- Prove2me | Definitions.hex_ef.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StandardLocalCoefficientValuesStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StandardLocalCoefficientValuesStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T20:04:09.362861+00:00
-- url     : https://prove2.me/theorems/ef8ed3a8-0c16-5b58-b17b-9038bcb0d061
-- title:
--   Standard Local Coefficient Values Statement
-- statement:
--   Definitions and structural lemmas for Standard Local Coefficient Values Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/StandardLocalCoefficientValuesStatement.lean

import Mathlib
import Definitions.hex_64.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StandardLocalCoefficientValues
import Mathlib
import Definitions.hex_65.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsReps
import Definitions.hex_2d.hex_bd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitPlaceEmbeddingPropertiesStatement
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


