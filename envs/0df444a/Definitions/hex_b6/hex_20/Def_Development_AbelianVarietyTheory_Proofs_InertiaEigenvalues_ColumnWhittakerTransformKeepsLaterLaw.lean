-- Prove2me | Definitions.hex_b6.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ColumnWhittakerTransformKeepsLaterLaw
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ColumnWhittakerTransformKeepsLaterLaw
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T23:17:53.214769+00:00
-- url     : https://prove2.me/theorems/b620d0c5-8d82-51c1-a3ef-2477a2d7939c
-- title:
--   Column Whittaker Transform Keeps Later Law
-- statement:
--   Definitions and structural lemmas for Column Whittaker Transform Keeps Later Law, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ColumnWhittakerTransformKeepsLaterLaw.lean

import Definitions.hex_60.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnipotentBlockColumnIndex
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix GlobalTheory.CuspRep GlobalTheory.CuspGeneric
noncomputable section
namespace GlobalTheory.CuspGeneric
section Mat
variable {R : Type} [CommRing R] {a : ℕ}
end Mat
variable {E : Type} [Field E] [NumberField E] {a : ℕ}
end GlobalTheory.CuspGeneric


