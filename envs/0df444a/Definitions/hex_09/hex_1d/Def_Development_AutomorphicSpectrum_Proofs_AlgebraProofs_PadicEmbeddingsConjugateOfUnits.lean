-- Prove2me | Definitions.hex_09.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_PadicEmbeddingsConjugateOfUnits
-- name    : Development_AutomorphicSpectrum_Proofs_AlgebraProofs_PadicEmbeddingsConjugateOfUnits
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-27T09:39:50.09923+00:00
-- url     : https://prove2.me/theorems/091d5ed3-c1c2-4d13-916d-19e6b70252c1
-- title:
--   Padic Embeddings Conjugate Of Units
-- statement:
--   Definitions and structural lemmas for Padic Embeddings Conjugate Of Units, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/PadicEmbeddingsConjugateOfUnits.lean

import Mathlib
import Definitions.hex_92.hex_85.Def_Development_AutomorphicSpectrum_Definitions_AdelicLattices_FactPrimes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CompanionTheory.Ar.Fl
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.Br.Conj
open UniformSpace Polynomial
variable {p : ℕ} [Fact p.Prime]
end GlobalTheory.CompanionTheory.Ar.Br.Conj


