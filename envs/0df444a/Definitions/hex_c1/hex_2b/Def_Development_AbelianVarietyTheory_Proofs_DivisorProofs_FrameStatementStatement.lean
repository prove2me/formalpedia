-- Prove2me | Definitions.hex_c1.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameStatementStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameStatementStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T07:37:42.816708+00:00
-- url     : https://prove2.me/theorems/c12b3f1a-9047-5bfe-8803-360e9af1dee3
-- title:
--   Frame Statement Statement
-- statement:
--   Definitions and structural lemmas for Frame Statement Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrameStatementStatement.lean

import Mathlib
import Definitions.hex_f5.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameStatement
import Definitions.hex_47.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LiftFrameEmbeddingBase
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
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Pj GlobalTheory.BigTop GlobalTheory.BigOn GlobalTheory.ExpTie GlobalTheory.ExpFrame Formalism.CohomologicalDescent.DepthNonnegative Formalism.CohomologicalDescent.LogSmallConstantBounds Formalism.CohomologicalDescent.ShortWeightBounds Formalism.CohomologicalDescent.LD Formalism.RankGapBounds.FormsTensorLocalization


