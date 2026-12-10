-- Prove2me | Definitions.hex_2d.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelCuspFormsSpan
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelCuspFormsSpan
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-10T13:17:49.117106+00:00
-- url     : https://prove2.me/theorems/2dfb0bde-e0c9-58cc-b29b-88cd1439f918
-- title:
--   Model Cusp Forms Span
-- statement:
--   Definitions and structural lemmas for Model Cusp Forms Span, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ModelCuspFormsSpan.lean

import Mathlib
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
set_option autoImplicit false
namespace GlobalTheory.ShareOn.Reading
section Onto
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
end Onto
end GlobalTheory.ShareOn.Reading


