-- Prove2me | Definitions.hex_9a.hex_64.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSubOfMemSpan
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSubOfMemSpan
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T10:31:38.522995+00:00
-- url     : https://prove2.me/theorems/9a641ead-5c19-5ef1-a4a2-fd1bf0d31eef
-- title:
--   Exists Sub Of Mem Span
-- statement:
--   Definitions and structural lemmas for Exists Sub Of Mem Span, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsSubOfMemSpan.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct
namespace GlobalTheory.EtaleSub
section Fixed
variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] (φ : R →+* R) (Φ : M →+ M)
def fixIn (U : Submodule R M) : Set M := {x | x ∈ U ∧ Φ x = x}
end Fixed
end GlobalTheory.EtaleSub


