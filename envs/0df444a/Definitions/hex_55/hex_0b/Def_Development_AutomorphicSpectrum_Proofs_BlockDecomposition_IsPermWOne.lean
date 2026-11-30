-- Prove2me | Definitions.hex_55.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsPermWOne
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsPermWOne
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T15:08:12.332639+00:00
-- url     : https://prove2.me/theorems/550b8ecb-ebf8-5c3c-9513-6752a393d16c
-- title:
--   Is Perm WOne
-- statement:
--   Definitions and structural lemmas for Is Perm WOne, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsPermWOne.lean

import Mathlib
import Definitions.hex_6f.hex_9f.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_UnitaryExtremality_SatPowNonvan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep Formalism.UG GlobalTheory.LFun PositivityTheory.SphericalProduct
noncomputable section
namespace GlobalTheory.CompanionTheory.SatPow
section U
variable {L : Type} [Field L] {σ : L →+* L} {n : ℕ}
def IsPermW (w : GU σ n) (π : Equiv.Perm (Fin n)) : Prop :=
  ∀ a c : Fin n, ((w : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) a c = if c = π a then 1 else 0
variable [Valued L (WithZero (Multiplicative ℤ))]
def permWt (t : GU σ n) (π : Equiv.Perm (Fin n)) : ℤ :=
  ∑ a : Fin n, ((a.val : ℤ) + 1) * ordL (((t : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) (π a) (π a))
end U
def aOp {G : Type} [Group G] (R : Finset G) (t : G) (φ : G → ℂ) : G → ℂ :=
  fun g => ∑ r ∈ R, φ (g * r * t)
end GlobalTheory.CompanionTheory.SatPow
end


