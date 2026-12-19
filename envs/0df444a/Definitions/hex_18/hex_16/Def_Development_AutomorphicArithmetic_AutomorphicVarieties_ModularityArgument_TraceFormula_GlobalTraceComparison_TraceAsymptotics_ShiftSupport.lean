-- Prove2me | Definitions.hex_18.hex_16.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GlobalTraceComparison_TraceAsymptotics_ShiftSupport
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GlobalTraceComparison_TraceAsymptotics_ShiftSupport
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-19T01:07:51.22212+00:00
-- url     : https://prove2.me/theorems/18169498-54a7-5b74-8a57-b4a50e647658
-- title:
--   Shift Support
-- statement:
--   Definitions and structural lemmas for Shift Support, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/TraceFormula/GlobalTraceComparison/TraceAsymptotics/ShiftSupport.lean

import Definitions.hex_54.hex_0e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GlobalTraceComparison_TraceAsymptotics_FinprodSplitAlt
import Definitions.hex_c2.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SupportOutFinite
import Definitions.hex_1f.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevOpMemFixed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.BCT GlobalTheory.LFun
open scoped Classical
namespace UpperTheory.V.Z.Tf.GlobalTraceComparison.Asm
section
variable {G : Type} [Group G]
variable {V : Type} [AddCommGroup V] [Module ℂ V]
end
end UpperTheory.V.Z.Tf.GlobalTraceComparison.Asm


