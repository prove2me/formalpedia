-- Prove2me | Definitions.hex_be.hex_5b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuaternionNormOneConjClosure
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuaternionNormOneConjClosure
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-02T18:20:27.12371+00:00
-- url     : https://prove2.me/theorems/be5b6554-7ebf-5813-a136-d823f1b88cc4
-- title:
--   Quaternion Norm One Conj Closure
-- statement:
--   Definitions and structural lemmas for Quaternion Norm One Conj Closure, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/QuaternionNormOneConjClosure.lean

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_4d.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianPlaneStrongApprox
import Definitions.hex_0d.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuaternionConjugateApproximationStatement
import Definitions.hex_80.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuaternionClassNumberFiniteStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published GlobalTheory.CompanionTheory.PlaneSA Topology
open scoped TensorProduct Quaternion
noncomputable section
namespace GlobalTheory.CompanionTheory.PlaneSA.ConjStep
variable {F : Type} [Field F] [NumberField F] {d β : F}
end GlobalTheory.CompanionTheory.PlaneSA.ConjStep


