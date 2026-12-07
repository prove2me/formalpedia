-- Prove2me | Definitions.hex_c7.hex_39.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousOuterZetaIntegrand
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousOuterZetaIntegrand
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T14:52:25.520489+00:00
-- url     : https://prove2.me/theorems/c7394dee-e502-5cfd-a244-9068b79e7943
-- title:
--   Continuous Outer Zeta Integrand
-- statement:
--   Definitions and structural lemmas for Continuous Outer Zeta Integrand, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousOuterZetaIntegrand.lean

import Mathlib
import Definitions.hex_8f.hex_d6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WhittakerFunctionalEquationAdditive
import Definitions.hex_ee.hex_47.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Aq
import Definitions.hex_51.hex_44.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableIwasawaPullback
import Definitions.hex_82.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DampedWhittakerLimitAsTwistVanishes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData GlobalTheory.CompanionTheory.DampedZetaMajorant GlobalTheory.CompanionTheory.GL2Unfolding GlobalTheory.CompanionTheory.GJTwo
open scoped ValuativeRel
noncomputable section
namespace GlobalTheory.CompanionTheory.GL2Unfolding.AqCont
section D
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
end D
end GlobalTheory.CompanionTheory.GL2Unfolding.AqCont


