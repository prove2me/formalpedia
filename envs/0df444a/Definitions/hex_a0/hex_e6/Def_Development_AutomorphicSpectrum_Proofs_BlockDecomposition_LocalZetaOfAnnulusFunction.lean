-- Prove2me | Definitions.hex_a0.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalZetaOfAnnulusFunction
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalZetaOfAnnulusFunction
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T08:10:46.361889+00:00
-- url     : https://prove2.me/theorems/a0e66f87-a60a-5775-8939-08735687c24e
-- title:
--   Local Zeta Of Annulus Function
-- statement:
--   Definitions and structural lemmas for Local Zeta Of Annulus Function, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalZetaOfAnnulusFunction.lean

import Mathlib
import Definitions.hex_5f.hex_9c.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_GaugeTopology_FComb
import Definitions.hex_8a.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SigmaFinitePlaneMeasure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Filter Topology
open scoped ValuativeRel
open Ad3 Ad3.LFS GlobalTheory.CompanionTheory.LFDual
noncomputable section
namespace GlobalTheory.CompanionTheory.LFDual.ZRho
section Compact
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
end Compact
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
end GlobalTheory.CompanionTheory.LFDual.ZRho


