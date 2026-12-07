-- Prove2me | Definitions.hex_b5.hex_59.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuadraticExtensionTestVectorBound
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuadraticExtensionTestVectorBound
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T14:34:17.401492+00:00
-- url     : https://prove2.me/theorems/b559f113-8a24-5cba-a0d8-67268261d10b
-- title:
--   Quadratic Extension Test Vector Bound
-- statement:
--   Definitions and structural lemmas for Quadratic Extension Test Vector Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/QuadraticExtensionTestVectorBound.lean

import Mathlib
import Definitions.hex_cb.hex_cd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_RationalPrimesBelowPlaces
import Definitions.hex_66.hex_80.Def_GroundTheory_LocalFields_QuadraticAbelian_WeilRepQuadratic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Topology GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Global.AdicLiesOver
open scoped ValuativeRel
noncomputable section
namespace GlobalTheory.CompanionTheory.LanglandsConstant
section Tate
variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [MeasurableSpace K] [BorelSpace K]
end Tate
end GlobalTheory.CompanionTheory.LanglandsConstant


