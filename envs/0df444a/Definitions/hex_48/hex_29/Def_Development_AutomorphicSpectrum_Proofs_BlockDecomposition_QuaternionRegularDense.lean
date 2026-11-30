-- Prove2me | Definitions.hex_48.hex_29.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuaternionRegularDense
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuaternionRegularDense
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T12:55:48.043668+00:00
-- url     : https://prove2.me/theorems/4829abfe-c923-5329-8fe0-b478d563b63e
-- title:
--   Quaternion Regular Dense
-- statement:
--   Definitions and structural lemmas for Quaternion Regular Dense, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/QuaternionRegularDense.lean

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_4d.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianPlaneStrongApprox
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
namespace GlobalTheory.CompanionTheory.PlaneSA.RegDense
open scoped Polynomial
noncomputable def cay {F K : Type} [Field F] [Field K] [Algebra F K] (d β : F) (p q r n e : K) : Q d β K :=
  ⟨(1 + e ^ 2 * n) / (1 - e ^ 2 * n), 2 * e * p / (1 - e ^ 2 * n), 2 * e * q / (1 - e ^ 2 * n),
    2 * e * r / (1 - e ^ 2 * n)⟩
noncomputable def quartic {K : Type} [Field K] (A B D : K) : K[X] :=
  Polynomial.C (A ^ 2 - 1) + Polynomial.C (4 * A * B) * Polynomial.X
    + Polynomial.C (4 * B ^ 2 + 2 * A ^ 2 * D + 2 * D) * Polynomial.X ^ 2
    + Polynomial.C (4 * A * B * D) * Polynomial.X ^ 3
    + Polynomial.C (D ^ 2 * (A ^ 2 - 1)) * Polynomial.X ^ 4
end GlobalTheory.CompanionTheory.PlaneSA.RegDense


