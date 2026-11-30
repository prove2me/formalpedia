-- Prove2me | Definitions.hex_e2.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeakApproximationIntegral
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeakApproximationIntegral
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T12:59:00.435087+00:00
-- url     : https://prove2.me/theorems/e24a299c-e08e-5872-9e29-30f16bba38dd
-- title:
--   Weak Approximation Integral
-- statement:
--   Definitions and structural lemmas for Weak Approximation Integral, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WeakApproximationIntegral.lean

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_4d.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianPlaneStrongApprox
import Definitions.hex_07.hex_c1.Def_GroundTheory_GlobalFields_Adele_Compact
import Definitions.hex_0d.hex_81.Def_GroundTheory_AutomorphicForms_StrongApproximationSLDense
import Definitions.hex_76.hex_fb.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsSupported
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published GlobalTheory.CompanionTheory.PlaneSA Topology NumberField.mixedEmbedding
open scoped NNReal
namespace GlobalTheory.CompanionTheory.PlaneSA.Additive
variable {F : Type} [Field F] [NumberField F]
end GlobalTheory.CompanionTheory.PlaneSA.Additive


