-- Prove2me | solution 1 for PI.VolStabS.muInvV_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T14:04:58.800376+00:00
-- url     : https://prove2.me/submissions/0326768c-78c4-4085-a640-0d4bf48281be

import Mathlib
import Definitions.hex_5b.hex_16.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_TopoFibInv
import Definitions.hex_a9.hex_48.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_TopoMuInv
import Theorems.hex_62.hex_c6.Thm_PI_VolStabS_TopoMuInv_selfDual_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.VolStabS
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub NumberField IsDedekindDomain MeasureTheory PI.VolFromSW
open scoped TensorProduct
namespace PI.VolStabS
theorem _root_.solution (hU : SdUniq) : MuInvV := by
  intro F E _ _ _ _ _ σ hCM M J hJ ha hc a ha1 ha2 X0 hT hdet ψ hψ v μv hμ h
  have : FiniteDimensional F E := Module.finite_of_finrank_pos (by rw [hCM.2.2.1]; norm_num)
  exact ((hU F E σ hCM M J hJ ha hc a ha1 ha2 X0 hT hdet ψ hψ).2.2 v).1 _ _
    (TopoMuInv.selfDual_map (Fv F v) σ J (psiV F ψ v) μv hμ h) hμ
end PI.VolStabS
