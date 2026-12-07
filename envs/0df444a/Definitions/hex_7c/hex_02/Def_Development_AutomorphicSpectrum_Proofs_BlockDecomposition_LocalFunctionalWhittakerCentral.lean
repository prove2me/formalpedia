-- Prove2me | Definitions.hex_7c.hex_02.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalFunctionalWhittakerCentral
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalFunctionalWhittakerCentral
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T08:02:31.947477+00:00
-- url     : https://prove2.me/theorems/7c02d67c-2e91-5a88-992f-9cf8a5567c65
-- title:
--   Local Functional Whittaker Central
-- statement:
--   Definitions and structural lemmas for Local Functional Whittaker Central, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalFunctionalWhittakerCentral.lean

import Mathlib
import Definitions.hex_20.hex_73.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_GaugeTopology_SSmoothW
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic
open scoped ValuativeRel
namespace GlobalTheory.CompanionTheory.LFCen
open Ad3 Ad3.LFS
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
end GlobalTheory.CompanionTheory.LFCen


