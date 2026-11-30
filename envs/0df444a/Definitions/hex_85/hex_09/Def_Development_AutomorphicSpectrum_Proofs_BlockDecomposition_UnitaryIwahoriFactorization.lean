-- Prove2me | Definitions.hex_85.hex_09.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryIwahoriFactorization
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryIwahoriFactorization
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T15:29:54.779937+00:00
-- url     : https://prove2.me/theorems/8509e766-06a9-428a-8c73-ce23a0ee838c
-- title:
--   Unitary Iwahori Factorization
-- statement:
--   Definitions and structural lemmas for Unitary Iwahori Factorization, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitaryIwahoriFactorization.lean

import Mathlib
import Definitions.hex_6f.hex_9f.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_UnitaryExtremality_SatPowNonvan
import Definitions.hex_c5.hex_04.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsStrictDom
import Definitions.hex_55.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsPermWOne
import Definitions.hex_42.hex_4f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemIwUIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep Formalism.UG GlobalTheory.LFun PositivityTheory.SphericalProduct GlobalTheory.CompanionTheory.SatPow
noncomputable section
namespace GlobalTheory.CompanionTheory.SatPow.IwFact
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))] {n : ℕ}
def UpI (W : Matrix (Fin n) (Fin n) L) : Prop :=
  (∀ a b, b < a → W a b = 0) ∧ (∀ a, W a a = 1) ∧ ∀ a b, Valued.v (W a b) ≤ 1
def IwM (N : Matrix (Fin n) (Fin n) L) : Prop :=
  (∀ a b, Valued.v (N a b) ≤ 1) ∧ (∀ a b, b < a → Valued.v (N a b) < 1) ∧ ∀ a, Valued.v (N a a) = 1
def tau (σ : L →+* L) (A : Matrix (Fin n) (Fin n) L) : Matrix (Fin n) (Fin n) L :=
  fun a b => σ (A b.rev a.rev)
end GlobalTheory.CompanionTheory.SatPow.IwFact
end


