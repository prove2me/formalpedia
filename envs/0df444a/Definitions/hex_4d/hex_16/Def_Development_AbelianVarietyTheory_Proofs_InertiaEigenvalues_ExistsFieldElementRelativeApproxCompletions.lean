-- Prove2me | Definitions.hex_4d.hex_16.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFieldElementRelativeApproxCompletions
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFieldElementRelativeApproxCompletions
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T00:08:57.191996+00:00
-- url     : https://prove2.me/theorems/4d166155-446d-5a2e-b3f7-e4bb0ea9b3af
-- title:
--   Exists Field Element Relative Approx Completions
-- statement:
--   Definitions and structural lemmas for Exists Field Element Relative Approx Completions, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsFieldElementRelativeApproxCompletions.lean

import Mathlib
import Definitions.hex_c5.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteIdeleExistsLocalApprox
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
namespace GlobalTheory.WeakApprox
variable {L : Type} [Field L] [NumberField L]
end GlobalTheory.WeakApprox


