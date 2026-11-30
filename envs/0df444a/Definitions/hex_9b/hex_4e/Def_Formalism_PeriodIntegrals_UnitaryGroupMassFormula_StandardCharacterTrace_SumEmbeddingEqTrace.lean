-- Prove2me | Definitions.hex_9b.hex_4e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StandardCharacterTrace_SumEmbeddingEqTrace
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StandardCharacterTrace_SumEmbeddingEqTrace
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T14:26:25.593466+00:00
-- url     : https://prove2.me/theorems/9b4eed11-bf42-5418-a3d4-3cb4969254b7
-- title:
--   Sum Embedding Eq Trace
-- statement:
--   Definitions and structural lemmas for Sum Embedding Eq Trace, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StandardCharacterTrace/SumEmbeddingEqTrace.lean

import Mathlib
import Definitions.hex_cc.hex_58.Def_Formalism_PeriodIntegrals_StdCharTR
import Definitions.hex_e2.hex_64.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IntegerSubgroupIntersection_IntInter
import Definitions.hex_60.hex_70.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IntegerSubgroupIntersection_Imports
import Definitions.hex_a5.hex_2a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IntegerSubgroupIntersection_IntInterAlt
import Definitions.hex_f9.hex_bf.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IntegerSubgroupIntersection_IsOpenIntSub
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
namespace PI.StdCharTRWork
variable (F : Type) [Field F] [NumberField F]
def Lre : Ainf F →+ ℝ where
  toFun a := ∑ w : InfinitePlace F, (extensionEmbedding w (a w)).re
  map_zero' := by
    show ∑ w : InfinitePlace F, (extensionEmbedding w ((0 : ∀ v : InfinitePlace F, v.Completion) w)).re = 0
    simp
  map_add' a b :=
    (Finset.sum_congr rfl fun w _ => (congrArg Complex.re (map_add (extensionEmbedding w) (a w) (b w))).trans
      (Complex.add_re _ _)).trans Finset.sum_add_distrib
end PI.StdCharTRWork


