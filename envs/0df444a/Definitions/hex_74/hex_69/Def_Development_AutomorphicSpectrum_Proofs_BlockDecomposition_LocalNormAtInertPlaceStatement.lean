-- Prove2me | Definitions.hex_74.hex_69.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalNormAtInertPlaceStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalNormAtInertPlaceStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T18:54:47.031383+00:00
-- url     : https://prove2.me/theorems/74699cee-2481-5ed9-9470-98466bc69d88
-- title:
--   Local Norm At Inert Place Statement
-- statement:
--   Definitions and structural lemmas for Local Norm At Inert Place Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalNormAtInertPlaceStatement.lean

import Mathlib
import Definitions.hex_fc.hex_eb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalNormAtInertPlace
import Mathlib
import Definitions.hex_65.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsReps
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


