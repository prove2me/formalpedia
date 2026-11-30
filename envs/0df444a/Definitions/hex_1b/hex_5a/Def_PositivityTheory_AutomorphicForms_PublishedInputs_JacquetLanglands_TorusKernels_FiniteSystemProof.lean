-- Prove2me | Definitions.hex_1b.hex_5a.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_FiniteSystemProof
-- name    : PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_FiniteSystemProof
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T10:59:30.004024+00:00
-- url     : https://prove2.me/theorems/1b5a6b4c-d213-5206-af26-c7b6925e2306
-- title:
--   Finite System Proof
-- statement:
--   Definitions and structural lemmas for Finite System Proof, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/FiniteSystemProof.lean

import Definitions.hex_b5.hex_8d.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_ComplexMinusRealLineMeasureCoordinates
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped NNReal
namespace UpperTheory.Esk.Fin0Aux
def lam {J : Type} (S : Finset (J → ℂ)) (a : (J → ℂ) → ℂ) : ((J → ℂ) → ℂ) →ₗ[ℂ] ℂ :=
  ∑ s ∈ S, a s • (LinearMap.proj s : ((J → ℂ) → ℂ) →ₗ[ℂ] ℂ)
end UpperTheory.Esk.Fin0Aux


