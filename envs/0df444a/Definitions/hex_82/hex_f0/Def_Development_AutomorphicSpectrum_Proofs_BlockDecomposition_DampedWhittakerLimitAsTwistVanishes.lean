-- Prove2me | Definitions.hex_82.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DampedWhittakerLimitAsTwistVanishes
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DampedWhittakerLimitAsTwistVanishes
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T14:05:22.400622+00:00
-- url     : https://prove2.me/theorems/82f08867-3e7a-5308-931e-3c31853741c9
-- title:
--   Damped Whittaker Limit As Twist Vanishes
-- statement:
--   Definitions and structural lemmas for Damped Whittaker Limit As Twist Vanishes, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DampedWhittakerLimitAsTwistVanishes.lean

import Mathlib
import Definitions.hex_8f.hex_d6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WhittakerFunctionalEquationAdditive
import Definitions.hex_54.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerGaugeBound
import Definitions.hex_f1.hex_e8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerLinearity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData
open scoped ValuativeRel
namespace GlobalTheory.CompanionTheory.DampedWhittakerLimit
section
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
end
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
end GlobalTheory.CompanionTheory.DampedWhittakerLimit


