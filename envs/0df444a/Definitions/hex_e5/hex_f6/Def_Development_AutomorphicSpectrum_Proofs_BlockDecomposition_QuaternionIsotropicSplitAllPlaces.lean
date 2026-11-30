-- Prove2me | Definitions.hex_e5.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuaternionIsotropicSplitAllPlaces
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuaternionIsotropicSplitAllPlaces
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T13:09:46.487053+00:00
-- url     : https://prove2.me/theorems/e5f6dacd-832f-5b2f-a3ae-5ee729662fff
-- title:
--   Quaternion Isotropic Split All Places
-- statement:
--   Definitions and structural lemmas for Quaternion Isotropic Split All Places, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/QuaternionIsotropicSplitAllPlaces.lean

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_4d.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianPlaneStrongApprox
import Definitions.hex_e2.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeakApproximationIntegral
import Definitions.hex_09.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StrongApproxClosureMul
import Definitions.hex_77.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SupportProductOverPlaces
import Definitions.hex_6e.hex_d1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdelicQuaternionNeighbourhood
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
namespace GlobalTheory.CompanionTheory.PlaneSA.Split
section Elementary
variable {K : Type*} [Field K]
def nP (D A C B : K) : ℍ[K, D, 0, B] := ⟨0, (2 * D)⁻¹, -C / (2 * B), -A / (2 * D * B)⟩
def nM (D A C B : K) : ℍ[K, D, 0, B] := ⟨0, 2⁻¹, D * C / (2 * B), A / (2 * B)⟩
def toM (D A C B : K) (x : ℍ[K, D, 0, B]) : Matrix (Fin 2) (Fin 2) K :=
  !![x.re + A * x.imJ - D * C * x.imK, D * x.imI + D * C * x.imJ - D * A * x.imK;
     x.imI - C * x.imJ + A * x.imK, x.re - A * x.imJ + D * C * x.imK]
variable {D A C B : K}
end Elementary
section Adelic
variable {F : Type} [Field F] {d β : F} {R R' : Type} [CommRing R] [Algebra F R] [CommRing R']
  [Algebra F R']
def un (n : Q d β F) (c : R) : Q d β R := 1 + c • rat n
end Adelic
section Lift
variable {F : Type} [Field F] [NumberField F] {d β : F}
def lift (u : Pl F) (x : Q d β (Kp u)) : Q d β (AF F) :=
  ⟨1 + inc u (x.re - 1), inc u x.imI, inc u x.imJ, inc u x.imK⟩
end Lift
end GlobalTheory.CompanionTheory.PlaneSA.Split


