-- Prove2me | Definitions.hex_6e.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalTorusReduction
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalTorusReduction
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T08:05:56.047716+00:00
-- url     : https://prove2.me/theorems/6ee5e515-6cf7-5a73-8d7b-94d977a5d87d
-- title:
--   Local Torus Reduction
-- statement:
--   Definitions and structural lemmas for Local Torus Reduction, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalTorusReduction.lean

import Mathlib
import Definitions.hex_10.hex_91.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_GaugeTopology_GTorus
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
namespace GlobalTheory.CompanionTheory.LFTor
open Ad3 Ad3.LFS
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
end GlobalTheory.CompanionTheory.LFTor


