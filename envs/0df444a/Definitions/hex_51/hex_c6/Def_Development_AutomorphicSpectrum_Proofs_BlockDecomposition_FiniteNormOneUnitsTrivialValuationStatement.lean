-- Prove2me | Definitions.hex_51.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteNormOneUnitsTrivialValuationStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteNormOneUnitsTrivialValuationStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T19:48:55.20851+00:00
-- url     : https://prove2.me/theorems/51c60c64-c20a-5b99-8b20-43214bd3e5ed
-- title:
--   Finite Norm One Units Trivial Valuation Statement
-- statement:
--   Definitions and structural lemmas for Finite Norm One Units Trivial Valuation Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteNormOneUnitsTrivialValuationStatement.lean

import Mathlib
import Definitions.hex_3c.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteNormOneUnitsTrivialValuation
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


