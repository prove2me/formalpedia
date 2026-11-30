-- Prove2me | Definitions.hex_5d.hex_96.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdelicQuaternionLocalUnits
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdelicQuaternionLocalUnits
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T12:56:10.590545+00:00
-- url     : https://prove2.me/theorems/5d96b84e-3662-5446-94ad-b9b2dfcb0de7
-- title:
--   Adelic Quaternion Local Units
-- statement:
--   Definitions and structural lemmas for Adelic Quaternion Local Units, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AdelicQuaternionLocalUnits.lean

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
noncomputable section
namespace GlobalTheory.CompanionTheory.PlaneSA.LocalUnit
variable {F : Type} [Field F] [NumberField F] {d β : F}
def glue (T : Finset (Pl F)) (y : (u : Pl F) → Q d β (Kp u)) : Q d β (AF F) :=
  ⟨1 + ∑ t ∈ T, inc t ((y t).re - 1), ∑ t ∈ T, inc t (y t).imI, ∑ t ∈ T, inc t (y t).imJ,
    ∑ t ∈ T, inc t (y t).imK⟩
end GlobalTheory.CompanionTheory.PlaneSA.LocalUnit


