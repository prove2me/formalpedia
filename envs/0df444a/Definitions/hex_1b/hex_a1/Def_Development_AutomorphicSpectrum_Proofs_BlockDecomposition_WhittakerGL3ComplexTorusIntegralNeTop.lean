-- Prove2me | Definitions.hex_1b.hex_a1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerGL3ComplexTorusIntegralNeTop
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerGL3ComplexTorusIntegralNeTop
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T14:31:14.222605+00:00
-- url     : https://prove2.me/theorems/1ba1fd1d-d3b6-5736-8965-d6a06c219f71
-- title:
--   Whittaker GL3 Complex Torus Integral Ne Top
-- statement:
--   Definitions and structural lemmas for Whittaker GL3 Complex Torus Integral Ne Top, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerGL3ComplexTorusIntegralNeTop.lean

import Mathlib
import Definitions.hex_be.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TauL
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
open GroundTheory.Automorphic.GodementSection
open scoped NumberField.AdeleRing ValuativeRel ENNReal
open Ad3 Ad3.K Ad3.K.GPK GlobalTheory.CompanionTheory.GPKIntB
noncomputable section
namespace GlobalTheory.CompanionTheory.GPKIntB.Compl
end GlobalTheory.CompanionTheory.GPKIntB.Compl


