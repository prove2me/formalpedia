-- Prove2me | Definitions.hex_14.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WhittakerLawUpperTriangularUnipotentAdelic
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WhittakerLawUpperTriangularUnipotentAdelic
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T23:18:39.315284+00:00
-- url     : https://prove2.me/theorems/145fbadf-50f9-50d5-8624-1a189cfeaed5
-- title:
--   Whittaker Law Upper Triangular Unipotent Adelic
-- statement:
--   Definitions and structural lemmas for Whittaker Law Upper Triangular Unipotent Adelic, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WhittakerLawUpperTriangularUnipotentAdelic.lean

import Mathlib
import Definitions.hex_60.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnipotentBlockColumnIndex
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix GlobalTheory.CuspRep GlobalTheory.CuspGeneric
namespace GlobalTheory.CuspGeneric
section Entries
variable {R : Type} [CommRing R] {a : ℕ}
end Entries
variable {E : Type} [Field E] [NumberField E] {a : ℕ}
end GlobalTheory.CuspGeneric


