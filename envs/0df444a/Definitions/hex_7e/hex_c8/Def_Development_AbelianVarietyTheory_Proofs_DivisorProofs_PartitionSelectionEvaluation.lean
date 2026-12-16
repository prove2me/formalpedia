-- Prove2me | Definitions.hex_7e.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PartitionSelectionEvaluation
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PartitionSelectionEvaluation
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T02:53:12.774652+00:00
-- url     : https://prove2.me/theorems/7ec80b53-b817-5c1d-be8d-4ea5420fc898
-- title:
--   Partition Selection Evaluation
-- statement:
--   Definitions and structural lemmas for Partition Selection Evaluation, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PartitionSelectionEvaluation.lean

import Mathlib
import Definitions.hex_09.hex_06.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_CountsIrreducibilityConstants
import Definitions.hex_ff.hex_51.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MapBaseTiedSel
import Definitions.hex_c8.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_WorkingClassesFrozen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem.Top GlobalTheory.Fc
namespace GlobalTheory.Fc.RowsParts
variable {Bd : BdT} {𝒜 : FamClass} {σ : RawSel Bd 𝒜} {eps : ℝ} {Fm : FamP eps} {hc : 𝒜 Fm}
end GlobalTheory.Fc.RowsParts
namespace GlobalTheory.Fc
open RowsParts
end GlobalTheory.Fc


