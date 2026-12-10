-- Prove2me | Definitions.hex_17.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UsedRunCuspFormReadingLinearIndependentStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_UsedRunCuspFormReadingLinearIndependentStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-10T15:39:11.304561+00:00
-- url     : https://prove2.me/theorems/17f350ec-bf2f-597c-abac-116553a49bc3
-- title:
--   Used Run Cusp Form Reading Linear Independent Statement
-- statement:
--   Definitions and structural lemmas for Used Run Cusp Form Reading Linear Independent Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UsedRunCuspFormReadingLinearIndependentStatement.lean

import Mathlib
import Definitions.hex_16.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UsedRunCuspFormReadingLinearIndependent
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


