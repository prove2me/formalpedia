-- Prove2me | Definitions.hex_f2.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DilationDifferenceMemSpan
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DilationDifferenceMemSpan
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T09:46:44.304908+00:00
-- url     : https://prove2.me/theorems/f2952ecf-26e4-46a1-8acd-027cc2c15ec0
-- title:
--   Dilation Difference Mem Span
-- statement:
--   Definitions and structural lemmas for Dilation Difference Mem Span, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DilationDifferenceMemSpan.lean

import Mathlib
import Definitions.hex_76.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WEMulNUMulTD
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel MeasureTheory
open scoped Pointwise
namespace GlobalTheory.PrinTwo.Dilation
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
def ind (t : kˣ) : k → ℂ := (ball (0 : k) t).indicator 1
end GlobalTheory.PrinTwo.Dilation
namespace GlobalTheory.PrinTwo
open Dilation
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
end GlobalTheory.PrinTwo


