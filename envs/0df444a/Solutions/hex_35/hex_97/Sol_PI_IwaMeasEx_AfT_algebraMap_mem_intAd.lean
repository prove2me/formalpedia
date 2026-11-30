-- Prove2me | solution 1 for PI.IwaMeasEx.AfT.algebraMap_mem_intAd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:16:28.087438+00:00
-- url     : https://prove2.me/submissions/13cd810b-a751-42d1-989b-60db9cd7fb6c

import Definitions.hex_9c.hex_99.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_SecondCountableOfOpenSubgroups
import Definitions.hex_96.hex_7e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_T2SpaceFiniteAdelesExt
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.IwaMeasEx PI.IwaMeasEx.AfT
open NumberField IsDedekindDomain Matrix Topology Filter
open scoped TensorProduct
open Formalism.MainNotions.S
variable (I : AutInst)
namespace PI.IwaMeasEx.AfT
theorem _root_.solution (r : 𝓞 I.F) :
    algebraMap I.F (Af I.F) (algebraMap (𝓞 I.F) I.F r) ∈ Formalism.UG.intAd I.F := by
  intro v
  exact HeightOneSpectrum.coe_algebraMap_mem (𝓞 I.F) I.F v r
end PI.IwaMeasEx.AfT
