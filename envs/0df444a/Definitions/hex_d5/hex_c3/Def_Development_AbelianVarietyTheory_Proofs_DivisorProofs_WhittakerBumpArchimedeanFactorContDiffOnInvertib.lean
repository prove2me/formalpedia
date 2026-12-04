-- Prove2me | Definitions.hex_d5.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WhittakerBumpArchimedeanFactorContDiffOnInvertib
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_WhittakerBumpArchimedeanFactorContDiffOnInvertib
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T22:42:35.841789+00:00
-- url     : https://prove2.me/theorems/d5c33a67-cf43-58e9-b6b7-16144b10bdd6
-- title:
--   Whittaker Bump Archimedean Factor Cont Diff On Invertib
-- statement:
--   Definitions and structural lemmas for Whittaker Bump Archimedean Factor Cont Diff On Invertib, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WhittakerBumpArchimedeanFactorContDiffOnInvertib.lean

import Mathlib
import Definitions.hex_ee.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperDiagEqSdM
import Definitions.hex_5d.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermAutomorphicFormIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CuspRep Matrix MeasureTheory GlobalTheory.WhitBump Metric Set
open scoped ContDiff
namespace GlobalTheory.WhitBump
variable {E : Type} [Field E] [NumberField E] {n : ℕ}
variable [IsTotallyComplex E]
end GlobalTheory.WhitBump


