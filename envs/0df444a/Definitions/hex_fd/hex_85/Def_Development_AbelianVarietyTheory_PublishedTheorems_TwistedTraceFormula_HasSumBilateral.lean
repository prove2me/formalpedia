-- Prove2me | Definitions.hex_fd.hex_85.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasSumBilateral
-- name    : Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasSumBilateral
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T13:33:30.469657+00:00
-- url     : https://prove2.me/theorems/fd85881a-72d0-5832-9f2b-6f11240c0daa
-- title:
--   Has Sum Bilateral
-- statement:
--   Definitions and structural lemmas for Has Sum Bilateral, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/HasSumBilateral.lean

import Mathlib
import Definitions.hex_19.hex_d0.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_PairwiseDisjointCell
import Definitions.hex_8f.hex_b8.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_NotInSupportOfSubsingleton
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory ValuativeRel Matrix GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.Doubling Formalism.UG GlobalTheory.GLDoubling
open scoped NNReal Pointwise
namespace GlobalTheory.GLDoubling.Model
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {V : Type} [AddCommGroup V] [Module ℂ V]
end GlobalTheory.GLDoubling.Model


