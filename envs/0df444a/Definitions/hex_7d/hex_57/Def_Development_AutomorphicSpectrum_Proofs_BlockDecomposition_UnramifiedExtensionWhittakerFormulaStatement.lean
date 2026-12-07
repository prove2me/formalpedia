-- Prove2me | Definitions.hex_7d.hex_57.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedExtensionWhittakerFormulaStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedExtensionWhittakerFormulaStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T18:00:46.684738+00:00
-- url     : https://prove2.me/theorems/7d579826-6c24-5c38-b7c4-8051a55f9601
-- title:
--   Unramified Extension Whittaker Formula Statement
-- statement:
--   Definitions and structural lemmas for Unramified Extension Whittaker Formula Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnramifiedExtensionWhittakerFormulaStatement.lean

import Mathlib
import Definitions.hex_4c.hex_3d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedExtensionWhittakerFormula
import Definitions.hex_cb.hex_cd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_RationalPrimesBelowPlaces
import Definitions.hex_df.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntInd
import Definitions.hex_66.hex_80.Def_GroundTheory_LocalFields_QuadraticAbelian_WeilRepQuadratic
import Definitions.hex_4d.hex_0d.Def_GroundTheory_AutomorphicForms_MacdonaldWhittaker
import Definitions.hex_ae.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OrdEqZeroOfModulusEqOne
import Definitions.hex_d3.hex_99.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocallyConstantSeparatingSubalgebraStatement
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


