-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.mul_notMem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T08:15:27.167133+00:00
-- url     : https://prove2.me/submissions/e351454b-d85b-43b9-a253-e7737ddc1016

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_28.hex_18.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalModelPeriodLattices
import Definitions.hex_67.hex_16.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_GlobalConditionOfLocalAgreement

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open NumberField IsDedekindDomain ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.Loc
open scoped nonZeroDivisors
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {p : HeightOneSpectrum (𝓞 F)}
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution {a b : 𝓞 F} (ha : a ∉ p.asIdeal) (hb : b ∉ p.asIdeal) : a * b ∉ p.asIdeal :=
  fun h => (p.isPrime.mem_or_mem h).elim ha hb
end Formalism.MainNotions.BridgeLemma
