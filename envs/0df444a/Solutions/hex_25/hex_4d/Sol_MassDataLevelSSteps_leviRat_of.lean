-- Prove2me | solution 1 for MassDataLevelSSteps.leviRat_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T08:17:00.110724+00:00
-- url     : https://prove2.me/submissions/0824fe78-9a59-414a-bcb6-1b01fff7a108

import Mathlib
import Definitions.hex_8c.hex_c5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_StabilizerPreservesComplement
import Definitions.hex_ff.hex_e4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_LeviRat
import Theorems.hex_e3.hex_3b.Thm_MassDataLevelSSteps_mul_inv_mem_Nsub_of_same_perp_action

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MassDataLevelSSteps
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.TypedSets MeasureTheory NumberField
  IsDedekindDomain Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge
open scoped TensorProduct
namespace MassDataLevelSSteps
theorem _root_.solution (hc : LeviComp) : LeviRat := by
  intro D X w p s hs
  obtain ⟨h, hh, hsh⟩ := hc X w p s hs
  exact ⟨s * h⁻¹, h, mul_inv_mem_Nsub_of_same_perp_action (frameOf X w) hs hh hsh, hh, by group⟩
end MassDataLevelSSteps
