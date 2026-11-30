-- Prove2me | Definitions.hex_d6.hex_66.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SupportClosureRegularTrace
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SupportClosureRegularTrace
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T13:05:07.10677+00:00
-- url     : https://prove2.me/theorems/d6667fc6-e526-5af5-98ab-6fe5701de05d
-- title:
--   Support Closure Regular Trace
-- statement:
--   Definitions and structural lemmas for Support Closure Regular Trace, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SupportClosureRegularTrace.lean

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_4d.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianPlaneStrongApprox
import Definitions.hex_48.hex_29.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuaternionRegularDense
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
namespace GlobalTheory.CompanionTheory.PlaneSA.RegClosure
variable {F : Type} [Field F] [NumberField F] {d β : F}
def psi (w : Pl F) (e : Q d β (Kp w)) : Q d β (AF F) :=
  ⟨1 + inc w (e.re - 1), inc w e.imI, inc w e.imJ, inc w e.imK⟩
end GlobalTheory.CompanionTheory.PlaneSA.RegClosure


