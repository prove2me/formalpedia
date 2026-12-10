-- Prove2me | Definitions.hex_1f.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HighestWeightBaseChangeStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HighestWeightBaseChangeStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-10T11:50:54.605215+00:00
-- url     : https://prove2.me/theorems/1fe1fe3f-2df6-5bae-99bf-dccb7bfc7945
-- title:
--   Highest Weight Base Change Statement
-- statement:
--   Definitions and structural lemmas for Highest Weight Base Change Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HighestWeightBaseChangeStatement.lean

import Mathlib
import Definitions.hex_07.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HighestWeightBaseChange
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


