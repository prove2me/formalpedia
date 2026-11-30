-- Prove2me | Definitions.hex_05.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormCentralizerIdentification
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormCentralizerIdentification
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T11:06:37.85991+00:00
-- url     : https://prove2.me/theorems/05506e3b-eb6f-4678-9ace-edd34aab9c5a
-- title:
--   Norm Centralizer Identification
-- statement:
--   Definitions and structural lemmas for Norm Centralizer Identification, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormCentralizerIdentification.lean

import Mathlib
import Definitions.hex_ca.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_IntegralUnitBaseChange_Development
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open PositivityTheory.Rg.Tf.Loc
namespace GlobalTheory.CompanionTheory.CyclicCocycle
variable {k E : Type*} [Field k] [Field E] [Algebra k E] {n : ℕ}
def cMat (σ : E ≃ₐ[k] E) (u : GL (Fin n) E) (i : ℕ) : Matrix (Fin n) (Fin n) E :=
  ((twNorm (sigmaGL σ) i u : GL (Fin n) E) : Matrix (Fin n) (Fin n) E)
def res (σ : E ≃ₐ[k] E) (ℓ : ℕ) (u : GL (Fin n) E) (s : E) : Matrix (Fin n) (Fin n) E :=
  ∑ i ∈ Finset.range ℓ, ((σ ^ i) s) • cMat σ u i
end GlobalTheory.CompanionTheory.CyclicCocycle


