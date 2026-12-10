-- Prove2me | Definitions.hex_b1.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualWeylTensorReductionIntertwinesGroupActionStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualWeylTensorReductionIntertwinesGroupActionStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-10T14:10:01.625482+00:00
-- url     : https://prove2.me/theorems/b1c4c411-fff7-53e9-b467-244cbd3188df
-- title:
--   Dual Weyl Tensor Reduction Intertwines Group Action Statement
-- statement:
--   Definitions and structural lemmas for Dual Weyl Tensor Reduction Intertwines Group Action Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualWeylTensorReductionIntertwinesGroupActionStatement.lean

import Mathlib
import Definitions.hex_26.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualWeylTensorReductionIntertwinesGroupAction
import Mathlib
import Definitions.hex_75.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockSub
import Definitions.hex_0f.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueDualWeylWeightProjector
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
open MvPolynomial Formalism.GradedWeylDivisibility GlobalTheory.HighWtEmb


