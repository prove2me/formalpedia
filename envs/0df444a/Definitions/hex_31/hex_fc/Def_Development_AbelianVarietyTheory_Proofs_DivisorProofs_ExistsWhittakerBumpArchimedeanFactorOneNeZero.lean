-- Prove2me | Definitions.hex_31.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsWhittakerBumpArchimedeanFactorOneNeZero
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsWhittakerBumpArchimedeanFactorOneNeZero
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T22:45:57.5319+00:00
-- url     : https://prove2.me/theorems/31fcf0cf-6e20-5ade-939d-ae3dedf42484
-- title:
--   Exists Whittaker Bump Archimedean Factor One Ne Zero
-- statement:
--   Definitions and structural lemmas for Exists Whittaker Bump Archimedean Factor One Ne Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsWhittakerBumpArchimedeanFactorOneNeZero.lean

import Definitions.hex_ee.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperDiagEqSdM
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CuspRep Matrix MeasureTheory GlobalTheory.WhitBump
open scoped ContDiff
noncomputable section
namespace GlobalTheory.WhitBump
variable (E : Type) [Field E] [NumberField E] [IsTotallyComplex E]
variable {E} {n : ℕ}
end GlobalTheory.WhitBump


