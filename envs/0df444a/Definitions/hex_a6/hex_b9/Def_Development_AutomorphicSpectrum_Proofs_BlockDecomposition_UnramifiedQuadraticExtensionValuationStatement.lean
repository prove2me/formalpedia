-- Prove2me | Definitions.hex_a6.hex_b9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedQuadraticExtensionValuationStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedQuadraticExtensionValuationStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T17:36:42.895478+00:00
-- url     : https://prove2.me/theorems/a6b9d991-9b2a-5ee6-9760-c05d6c5f0483
-- title:
--   Unramified Quadratic Extension Valuation Statement
-- statement:
--   Definitions and structural lemmas for Unramified Quadratic Extension Valuation Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnramifiedQuadraticExtensionValuationStatement.lean

import Mathlib
import Definitions.hex_c0.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedQuadraticExtensionValuation
import Definitions.hex_cb.hex_cd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_RationalPrimesBelowPlaces
import Definitions.hex_df.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntInd
import Definitions.hex_66.hex_80.Def_GroundTheory_LocalFields_QuadraticAbelian_WeilRepQuadratic
import Definitions.hex_4d.hex_0d.Def_GroundTheory_AutomorphicForms_MacdonaldWhittaker
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Global.AdicLiesOver
open Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 GlobalTheory.CompanionTheory.SphTheta
open scoped NumberField.AdeleRing ValuativeRel


