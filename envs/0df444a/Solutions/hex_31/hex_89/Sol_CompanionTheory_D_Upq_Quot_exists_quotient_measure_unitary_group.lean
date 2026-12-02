-- Prove2me | solution 1 for CompanionTheory.D.Upq.Quot.exists_quotient_measure_unitary_group
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T18:06:11.90312+00:00
-- url     : https://prove2.me/submissions/aca40b3b-30f2-44d5-965e-84dcc4d0123a

import Mathlib
import Definitions.hex_66.hex_59.Def_CompanionTheory_HarishChandraModules_BesselParameterIntegrals_SecondCountableQuotients_QuotientMeasureUnitaryGroup
import Definitions.hex_75.hex_a5.Def_CompanionTheory_HarishChandraModules_BesselParameterIntegrals_SigmaFiniteQuotients_ExistsQuotientMeasureUnitaryGroup
import Theorems.hex_e8.hex_48.Thm_CompanionTheory_D_Upq_Quot_exists_isHaarOnM
import Theorems.hex_8d.hex_93.Thm_CompanionTheory_D_Upq_Quot_quotient_measure_self
import Theorems.hex_f0.hex_b5.Thm_CompanionTheory_D_Upq_Quot_quotient_measure_trivial_subgroup
import Theorems.hex_d0.hex_40.Thm_CompanionTheory_D_Upq_ModEx_exists_modular_function
import Theorems.hex_89.hex_19.Thm_CompanionTheory_D_Upq_unitary_group_modular_function_trivial
import Theorems.hex_94.hex_8b.Thm_PI_QuotSetU_UnitaryGroupMassFormula_unitary_hermitian_group


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory MeasureTheory.Measure Matrix
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.Upq CompanionTheory.D.Upq.Quot
open PI PI.QuotSetU PI.QuotSetU.UnitaryGroupMassFormula CompanionTheory.D.Upq.ModEx
variable {m : ℕ}
namespace CompanionTheory.D.Upq.Quot
theorem _root_.solution (k r : ℕ) : ∃ μ : Measure (MtM (2 * r + k + 1)),
    QuotientSetting (UH (Hpk k r)) (UH (Hpk k r)) μ μ (dirac (oneM _)) ∧
    QuotientSetting (UH (Hpk k r)) {1} μ (dirac (oneM _)) μ := by
  have hG := unitary_hermitian_group k r
  obtain ⟨μ, hμ⟩ := exists_isHaarOnM hG
  obtain ⟨D, hD, hR⟩ := exists_modular_function _ _ hG
  have hr := hR (CompanionTheory.D.Upq.unitary_group_modular_function_trivial k r D hD) μ hμ
  exact ⟨μ, quotient_measure_self hG hμ hr, quotient_measure_trivial_subgroup hG hμ hr⟩
end CompanionTheory.D.Upq.Quot
