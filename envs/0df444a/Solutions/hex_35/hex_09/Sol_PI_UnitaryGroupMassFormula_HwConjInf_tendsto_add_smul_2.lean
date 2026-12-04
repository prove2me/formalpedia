-- Prove2me | solution 2 for PI.UnitaryGroupMassFormula.HwConjInf.tendsto_add_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T15:31:12.218149+00:00
-- url     : https://prove2.me/submissions/215e0036-e7c7-4171-b5f1-be42c80198a4

import Definitions.hex_58.hex_d0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightConjugacy_DetLowUni
import Definitions.hex_7e.hex_cc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightConjugacy_GLDense

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Filter Topology
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.HwConjInf
namespace PI.UnitaryGroupMassFormula.HwConjInf
theorem _root_.solution {n : ℕ} (g : Matrix (Fin n) (Fin n) ℂ) :
    Tendsto (fun x : ℂ => g + x • (1 : Matrix (Fin n) (Fin n) ℂ)) (𝓝[≠] 0) (𝓝 g) := by
  have h : Tendsto (fun x : ℂ => g + x • (1 : Matrix (Fin n) (Fin n) ℂ)) (𝓝 0)
      (𝓝 (g + (0 : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ))) :=
    tendsto_const_nhds.add (tendsto_id.smul_const _)
  rw [zero_smul, add_zero] at h
  exact h.mono_left nhdsWithin_le_nhds
end PI.UnitaryGroupMassFormula.HwConjInf
