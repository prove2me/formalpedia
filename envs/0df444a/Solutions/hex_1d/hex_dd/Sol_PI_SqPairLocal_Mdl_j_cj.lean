-- Prove2me | solution 1 for PI.SqPairLocal.Mdl.j_cj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T00:48:10.945033+00:00
-- url     : https://prove2.me/submissions/6e7c9986-7874-4aed-be37-af3af8a15975

import Definitions.hex_d7.hex_04.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SquarePairLocal_PowerSeriesExpansionImageDenseWithDenominator
import Definitions.hex_b6.hex_42.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SquarePairLocal_DetectIdeal
import Theorems.hex_6b.hex_a3.Thm_PI_SqPairLocal_Mdl_coe_j
import Theorems.hex_02.hex_b9.Thm_PI_SqPairLocal_Mdl_sigO_apply
import Theorems.hex_98.hex_87.Thm_PI_SqPairLocal_Mdl_sigK_int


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
theorem _root_.solution (x : 𝓞 E) :
    algebraMap (𝓞 E) (v.adicCompletionIntegers E) (cj E x) =
      sigO v hv (algebraMap (𝓞 E) (v.adicCompletionIntegers E) x) :=
  Subtype.ext (by rw [sigO_apply, sigR_coe, coe_j, coe_j, sigK_int v hv])
end PI.SqPairLocal.Mdl
