-- Prove2me | solution 1 for PI.SqPairLocal.Mdl.sigO_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T00:28:45.749686+00:00
-- url     : https://prove2.me/submissions/dfed8407-130a-483f-944c-ffac07d73fee

import Definitions.hex_d7.hex_04.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SquarePairLocal_PowerSeriesExpansionImageDenseWithDenominator
import Definitions.hex_b6.hex_42.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SquarePairLocal_DetectIdeal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain HeightOneSpectrum WithZero IsLocalRing Topology Filter
open PI PI.SqPairLocal PI.SqPairLocal.Mdl
open PI.SqPairLocal Formalism.BasicNotions.Examples₂
variable {E : Type} [Field E] [NumberField E] [StarRing E] (v : HeightOneSpectrum (𝓞 E))
variable (hv : v.asIdeal.comap (cj E) = v.asIdeal)
namespace PI.SqPairLocal.Mdl
theorem _root_.solution (x : v.adicCompletionIntegers E) : sigO v hv x = sigR v hv x := rfl
end PI.SqPairLocal.Mdl
