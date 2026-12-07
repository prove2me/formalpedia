-- Prove2me | Definitions.hex_54.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerGaugeBound
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerGaugeBound
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T07:59:26.417921+00:00
-- url     : https://prove2.me/theorems/54e232ef-a4b0-5442-a712-40890c3f706c
-- title:
--   Whittaker Gauge Bound
-- statement:
--   Definitions and structural lemmas for Whittaker Gauge Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerGaugeBound.lean

import Mathlib
import Definitions.hex_34.hex_06.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_SquareIntegrable_WhittakerModelGL2
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3
open scoped ValuativeRel NNReal ENNReal
namespace GlobalTheory.CompanionTheory.DampedWhittakerGauge
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
end GlobalTheory.CompanionTheory.DampedWhittakerGauge


