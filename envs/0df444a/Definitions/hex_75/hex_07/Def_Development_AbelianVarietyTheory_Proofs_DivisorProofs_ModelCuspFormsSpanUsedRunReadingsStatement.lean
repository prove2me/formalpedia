-- Prove2me | Definitions.hex_75.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelCuspFormsSpanUsedRunReadingsStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelCuspFormsSpanUsedRunReadingsStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-10T15:07:08.571369+00:00
-- url     : https://prove2.me/theorems/75078dc8-714a-5dfa-bf31-a315c3f166ae
-- title:
--   Model Cusp Forms Span Used Run Readings Statement
-- statement:
--   Definitions and structural lemmas for Model Cusp Forms Span Used Run Readings Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ModelCuspFormsSpanUsedRunReadingsStatement.lean

import Mathlib
import Definitions.hex_2d.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelCuspFormsSpan
import Definitions.hex_f9.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsExtEmbedding
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.IndefiniteRowSideFullHecke.FrameWeightGapBounds Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links GlobalTheory.BigTop GlobalTheory.BigOn GlobalTheory.CovTop Formalism.L2.Pj GlobalTheory.FormTies GlobalTheory.Shares GlobalTheory.ShareOn GlobalTheory.ShareOn.Reading


