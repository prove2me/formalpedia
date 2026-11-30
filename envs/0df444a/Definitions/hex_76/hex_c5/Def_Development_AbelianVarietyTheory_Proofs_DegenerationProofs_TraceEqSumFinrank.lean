-- Prove2me | Definitions.hex_76.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TraceEqSumFinrank
-- name    : Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TraceEqSumFinrank
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T12:08:35.21725+00:00
-- url     : https://prove2.me/theorems/76c587c0-1d18-5031-a04f-ea3611977f77
-- title:
--   Trace Eq Sum Finrank
-- statement:
--   Definitions and structural lemmas for Trace Eq Sum Finrank, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/TraceEqSumFinrank.lean

import Mathlib
import Definitions.hex_8e.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ReframeSt
import Definitions.hex_ca.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TraceEqFinrankMulSum
import Definitions.hex_9a.hex_24.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsUniformisationOfPoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor
noncomputable section
namespace GlobalTheory.Ex.Arch
variable {E : Type} [Field E] [NumberField E]
end GlobalTheory.Ex.Arch
end


