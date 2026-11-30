-- Prove2me | solution 1 for PI.VolSemiDirect.W.Cj.conjStep_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T04:23:00.516836+00:00
-- url     : https://prove2.me/submissions/f06f17e9-5080-43bf-bebd-4a827b19764b

import Mathlib
import Definitions.hex_36.hex_54.Def_Formalism_PeriodIntegrals_VolSemiDirect
import Definitions.hex_5c.hex_57.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_ClosedStep
import Definitions.hex_fd.hex_6e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_SubgroupLocallyCompactHolds
import Definitions.hex_a7.hex_b9.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_LocallyCompactAdelicUnitary
import Definitions.hex_ec.hex_b5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_DiscAll
import Definitions.hex_a5.hex_e2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_ConjInvOfExists
import Theorems.hex_13.hex_65.Thm_PI_VolSemiDirect_W_Cj_conjInv_of_exists
import Theorems.hex_5c.hex_d2.Thm_PI_VolSemiDirect_W_Lc_locally_compact_adelic_unitary
import Theorems.hex_8c.hex_3c.Thm_PI_VolSemiDirect_W_closed_subgroup_holds
import Theorems.hex_3a.hex_d7.Thm_PI_VolSemiDirect_W_discrete_adelic_unitary
import Theorems.hex_18.hex_4d.Thm_PI_VolSemiDirect_W_subgroup_locally_compact_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.VolSemiDirect PI.VolSemiDirect.W PI.VolSemiDirect.W.Cj
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub NumberField IsDedekindDomain MeasureTheory
open scoped TensorProduct
namespace PI.VolSemiDirect.W.Cj
theorem _root_.solution (hM : ModOne) : ConjStep := by
  intro F E _ _ _ _ _ σ hCM M J hJ r P T hr hP
  have : BorelSpace (HA (AF F) σ J) := ⟨rfl⟩
  have hX := Lc.locally_compact_adelic_unitary F E σ hCM M J hJ
  obtain ⟨-, cN, -⟩ := closed_subgroup_holds F E σ hCM M J hJ r P T hr hP
  obtain ⟨hcnt, hdisc⟩ := discrete_adelic_unitary F E σ hCM M J hJ
  obtain ⟨lN, -⟩ := subgroup_locally_compact_holds (HA (AF F) σ J) (HFinIn (AF F) σ J) _ hX cN
    hcnt hdisc
  exact conjInv_of_exists _ _ lN (hM F E σ hCM M J hJ r P T hr hP)
end PI.VolSemiDirect.W.Cj
