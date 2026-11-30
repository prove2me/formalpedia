-- Prove2me | solution 1 for PI.VolStabS.nuNeZero_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:39:16.090134+00:00
-- url     : https://prove2.me/submissions/240140bc-d87f-4f37-950a-aff2a9aab955

import Definitions.hex_0a.hex_dd.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_ExStabSt
import Definitions.hex_1a.hex_fd.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_ExStabNu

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
open scoped TensorProduct ENNReal
namespace PI.VolStabS
theorem _root_.solution (hS : SWeqOm) (hP : ThetaPos) : NuNeZero := by
  intro F E _ _ _ _ _ σ hCM M J hJ ha hc a ha1 ha2 X0 hT hdet ψ hψ νX hν h0
  obtain ⟨μ, hμ⟩ := ha.1
  obtain ⟨𝓕, h𝓕⟩ := (ha.2 μ hμ).1
  obtain ⟨φ, -, hadm, hne⟩ := hP F E σ hCM M J hJ ha hc a ha1 ha2 X0 hT hdet μ hμ 𝓕 h𝓕
  have e := hS F E σ hCM M J hJ ha hc a ha1 ha2 X0 hT hdet ψ hψ μ hμ 𝓕 h𝓕 νX hν _ hadm
  rw [e, h0, integral_zero_measure] at hne
  exact hne rfl
end PI.VolStabS
