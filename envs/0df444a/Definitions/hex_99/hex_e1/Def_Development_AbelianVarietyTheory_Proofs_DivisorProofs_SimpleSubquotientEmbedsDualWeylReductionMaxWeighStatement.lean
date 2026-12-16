-- Prove2me | Definitions.hex_99.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SimpleSubquotientEmbedsDualWeylReductionMaxWeighStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SimpleSubquotientEmbedsDualWeylReductionMaxWeighStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T03:03:00.582097+00:00
-- url     : https://prove2.me/theorems/99e16e09-b84d-580f-bef3-c8c6b6307bde
-- title:
--   Simple Subquotient Embeds Dual Weyl Reduction Max Weigh Statement
-- statement:
--   Definitions and structural lemmas for Simple Subquotient Embeds Dual Weyl Reduction Max Weigh Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SimpleSubquotientEmbedsDualWeylReductionMaxWeighStatement.lean

import Mathlib
import Definitions.hex_a5.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SimpleSubquotientEmbedsDualWeylReductionMaxWeigh
import Mathlib
import Definitions.hex_76.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseChange
import Definitions.hex_f1.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueDualWeylWeightProjectorStatement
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


