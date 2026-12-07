-- Prove2me | Definitions.hex_82.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecSet
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecSet
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T14:30:20.266374+00:00
-- url     : https://prove2.me/theorems/82f20b6d-0dbd-5cad-bbed-dd11bb3d8b32
-- title:
--   Sec Set
-- statement:
--   Definitions and structural lemmas for Sec Set, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SecSet.lean

import Mathlib
import Definitions.hex_cb.hex_cd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_RationalPrimesBelowPlaces
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Topology GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Global.AdicLiesOver
open scoped ValuativeRel
noncomputable section
namespace GlobalTheory.CompanionTheory.SmallSec
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
variable (F) in

def secSet (m : ℕ) : Set (Matrix (Fin 2) (Fin 3) F) :=
  {X | X 0 0 - 1 ∈ valBall F (m : ℤ) ∧ X 0 1 ∈ valBall F (m : ℤ) ∧ X 1 0 ∈ valBall F (m : ℤ) ∧
    X 1 1 - 1 ∈ valBall F (m : ℤ) ∧ X 0 2 ∈ valBall F (-(m : ℤ)) ∧ X 1 2 ∈ valBall F (-(m : ℤ))}
def secFun (ψ : AddChar F Circle) (m : ℕ) : Matrix (Fin 2) (Fin 3) F → ℂ :=
  (secSet F m).indicator fun X => (ψ (X 1 2) : ℂ)
variable (F) in

def torF (n : ℕ) : F → ℂ := ({x : F | x - 1 ∈ valBall F (n : ℤ)} : Set F).indicator 1
def torG (ψ : AddChar F Circle) (n : ℕ) : F → ℂ :=
  (valBall F (-(n : ℤ)) : Set F).indicator fun r => (ψ r : ℂ)
end GlobalTheory.CompanionTheory.SmallSec


