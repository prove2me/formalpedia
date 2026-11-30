-- Prove2me | solution 1 for PI.StdCharTRWork.continuous_Lre
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T14:46:21.401138+00:00
-- url     : https://prove2.me/submissions/c0c41ddd-629d-4653-94b5-2c9c6237381e

import Mathlib
import Definitions.hex_cc.hex_58.Def_Formalism_PeriodIntegrals_StdCharTR
import Definitions.hex_e2.hex_64.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IntegerSubgroupIntersection_IntInter
import Definitions.hex_60.hex_70.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IntegerSubgroupIntersection_Imports
import Definitions.hex_a5.hex_2a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IntegerSubgroupIntersection_IntInterAlt
import Definitions.hex_f9.hex_bf.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IntegerSubgroupIntersection_IsOpenIntSub
import Definitions.hex_9b.hex_4e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StandardCharacterTrace_SumEmbeddingEqTrace

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes InfinitePlace.Completion
open PI PI.StdCharTRWork
variable (F : Type) [Field F] [NumberField F]
namespace PI.StdCharTRWork
theorem _root_.solution : Continuous (Lre F) := by
  show Continuous (fun a : Ainf F => ∑ w : InfinitePlace F, (extensionEmbedding w (a w)).re)
  exact continuous_finset_sum _ fun w _ =>
    Complex.continuous_re.comp ((isometry_extensionEmbedding w).continuous.comp (continuous_apply w))
end PI.StdCharTRWork
