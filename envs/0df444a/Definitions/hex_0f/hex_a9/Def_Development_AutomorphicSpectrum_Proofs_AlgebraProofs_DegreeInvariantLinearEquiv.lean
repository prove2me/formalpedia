-- Prove2me | Definitions.hex_0f.hex_a9.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DegreeInvariantLinearEquiv
-- name    : Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DegreeInvariantLinearEquiv
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T10:15:46.305193+00:00
-- url     : https://prove2.me/theorems/0fa9d48a-9810-53da-9b26-42201f7a9dff
-- title:
--   Degree Invariant Linear Equiv
-- statement:
--   Definitions and structural lemmas for Degree Invariant Linear Equiv, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/DegreeInvariantLinearEquiv.lean

import Mathlib
import Definitions.hex_47.hex_28.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsSplitGaussChars
import Definitions.hex_08.hex_4a.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_GapCondExample
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.Crv.DegEquiv
open GlobalTheory.CompanionTheory.Ar.Crv
variable {K : Type} [Field K] (C : ACurve K) {V : Type} [AddCommGroup V] [Module K V]
  {V' : Type} [AddCommGroup V'] [Module K V']
def tr (e : V ≃ₗ[K] V') (b : Module.Basis (Fin (Module.finrank K V)) K V) :
    Module.Basis (Fin (Module.finrank K V')) K V' :=
  (b.map e).reindex (finCongr e.finrank_eq)
end GlobalTheory.CompanionTheory.Ar.Crv.DegEquiv


