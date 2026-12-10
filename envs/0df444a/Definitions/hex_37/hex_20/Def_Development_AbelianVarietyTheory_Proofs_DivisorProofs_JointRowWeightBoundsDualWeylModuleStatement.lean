-- Prove2me | Definitions.hex_37.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JointRowWeightBoundsDualWeylModuleStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_JointRowWeightBoundsDualWeylModuleStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-10T11:50:58.40179+00:00
-- url     : https://prove2.me/theorems/3720e744-ca43-5835-b3d4-1197809e7b5d
-- title:
--   Joint Row Weight Bounds Dual Weyl Module Statement
-- statement:
--   Definitions and structural lemmas for Joint Row Weight Bounds Dual Weyl Module Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JointRowWeightBoundsDualWeylModuleStatement.lean

import Mathlib
import Definitions.hex_76.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JointRowWeightBoundsDualWeylModule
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


