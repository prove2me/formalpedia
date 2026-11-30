-- Prove2me | Definitions.hex_b8.hex_d5.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_NumFieldHosCountable
-- name    : Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_NumFieldHosCountable
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T12:40:32.695551+00:00
-- url     : https://prove2.me/theorems/b8d5b2ff-61f1-5396-a82d-5dce81c6a7b5
-- title:
--   Num Field Hos Countable
-- statement:
--   Definitions and structural lemmas for Num Field Hos Countable, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/NumFieldHosCountable.lean

import Definitions.hex_a7.hex_aa.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_BaseSt
import Definitions.hex_96.hex_bc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdicIntegersCompact_IsCompactAdicCompletionIntegers
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct ENNReal RestrictedProduct
open MeasureTheory NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Topology Filter
noncomputable section
namespace Formalism.IndefR.Eqv.G5
section Count
variable (F : Type) [Field F] [NumberField F]
end Count
section Local
variable {F : Type} [Field F] [NumberField F]
end Local
section Fin
variable {F : Type} [Field F] [NumberField F]
end Fin
section Tens
variable {F E : Type} [Field F] [Field E] [Algebra F E]
end Tens
section Grp
variable {F E : Type} [Field F] [Field E] [Algebra F E]
end Grp
end Formalism.IndefR.Eqv.G5


