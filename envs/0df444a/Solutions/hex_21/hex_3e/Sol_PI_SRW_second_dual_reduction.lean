-- Prove2me | solution 1 for PI.SRW.second_dual_reduction
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T15:32:33.297057+00:00
-- url     : https://prove2.me/submissions/49f07b9c-45b7-4066-bf98-b843bce1a273

import Mathlib
import Definitions.hex_e0.hex_92.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SesquilinearRowSplitting_CoreStepOf
import Definitions.hex_89.hex_bf.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SesquilinearRowSplitting_SecondDualReduction
import Theorems.hex_35.hex_4e.Thm_P2M_PI_SRW_mem_dual_iff__cfc80ae26255

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
open PI PI.SRW
namespace PI.SRW
theorem _root_.solution : DualFStep := by
  intro E _ _ _ S r T aa F0 Λ hC f hF b y hy
  obtain ⟨_, hU, _, _, _, hne, hst, _⟩ := hC
  have hU' := hU
  unfold Formalism.HermitianLatticesTheory.IsUnimodular at hU'
  rw [← hU', mem_dual_iff']
  intro l hl
  have h1 : S.hT (f b) l ∈ aa b := hF.2.2 b l hl
  have h2 := (FractionalIdeal.mem_inv_iff (hne b)).1 hy _ (hst b _ h1)
  rw [FractionalIdeal.mem_one_iff] at h2
  obtain ⟨o, ho⟩ := h2
  refine ⟨o, ?_⟩
  rw [ho, map_smul, smul_eq_mul, ← LinearMap.isSymm_def.1 S.herm (f b) l, starRingEnd_apply]
end PI.SRW
