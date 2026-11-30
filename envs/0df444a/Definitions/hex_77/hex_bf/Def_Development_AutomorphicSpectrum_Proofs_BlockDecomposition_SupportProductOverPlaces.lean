-- Prove2me | Definitions.hex_77.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SupportProductOverPlaces
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SupportProductOverPlaces
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T12:55:00.694419+00:00
-- url     : https://prove2.me/theorems/77bfc35d-c07b-5459-afde-699e6e7ec8d2
-- title:
--   Support Product Over Places
-- statement:
--   Definitions and structural lemmas for Support Product Over Places, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SupportProductOverPlaces.lean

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
noncomputable section
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published GlobalTheory.CompanionTheory.PlaneSA Topology
open scoped TensorProduct Quaternion
namespace GlobalTheory.CompanionTheory.PlaneSA.ProdSupp
variable {F : Type} [Field F] [NumberField F] {d β : F}
def place (u : Pl F) (x : Q d β (Kp u)) : Q d β (AF F) :=
  ⟨inc u x.re, inc u x.imI, inc u x.imJ, inc u x.imK⟩
def atPlace (u : Pl F) (y : Q d β (Kp u)) : Q d β (AF F) := 1 + place u (y - 1)
end GlobalTheory.CompanionTheory.PlaneSA.ProdSupp


