-- Prove2me | solution 1 for Formalism.EigenvalueLevelCeiling.three_forms_sum
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T18:41:20.721432+00:00
-- url     : https://prove2.me/submissions/01c7b712-de36-436a-b8cc-cce1614ac27b

import Definitions.hex_2b.hex_64.Def_Formalism_MirabolicMackeyTheory_StatementL
import Definitions.hex_3c.hex_e5.Def_Formalism_MirabolicMackeyTheory_MirabolicMackeyProofs_IdxRules
import Definitions.hex_8b.hex_79.Def_Formalism_HermitianLattices_HermitianLatticesProofs_LocBasic
import Definitions.hex_78.hex_6c.Def_Formalism_HermitianLattices_HermitianLatticesProofs_IndexBasic
import Definitions.hex_45.hex_e0.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ImageLcv
import Definitions.hex_a8.hex_2b.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_IdxChange
import Definitions.hex_25.hex_fe.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ValBasic
import Definitions.hex_4d.hex_56.Def_Formalism_MirabolicMackeyTheory_MirabolicMackeyProofs_ThreeForms
import Theorems.hex_1e.hex_8b.Thm_Formalism_EigenvalueLevelCeiling_ThreeFormsAlt_qlen_congr
import Theorems.hex_5a.hex_8d.Thm_Formalism_EigenvalueLevelCeiling_ThreeFormsAlt_qlen_mono_left
import Theorems.hex_5f.hex_12.Thm_Formalism_EigenvalueLevelCeiling_ThreeFormsAlt_qlen_le_of_sup
import Theorems.hex_0c.hex_57.Thm_Formalism_EigenvalueLevelCeiling_ThreeFormsAlt_qlen_map
import Theorems.hex_aa.hex_52.Thm_Formalism_EigenvalueLevelCeiling_ThreeFormsAlt_lidx_of_le
import Theorems.hex_a1.hex_37.Thm_Formalism_EigenvalueLevelCeiling_ThreeFormsAlt_sc_eq_map
import Theorems.hex_f5.hex_5d.Thm_Formalism_EigenvalueLevelCeiling_ThreeFormsAlt_sc_sc_inv
import Theorems.hex_f7.hex_77.Thm_Formalism_EigenvalueLevelCeiling_ThreeFormsAlt_localization_sc
import Theorems.hex_7b.hex_ee.Thm_Formalism_EigenvalueLevelCeiling_ThreeFormsAlt_localization_inf
import Theorems.hex_97.hex_44.Thm_Formalism_EigenvalueLevelCeiling_ThreeFormsAlt_localization_sup_eq_localization_dnN

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Formalism.HermitianLatticesTheory
noncomputable section
open Formalism Formalism.EigenvalueLevelCeiling
open Formalism.DivisionValues
open ThreeFormsAlt
namespace Formalism.EigenvalueLevelCeiling
theorem _root_.solution : ThreeFormsSum := by
  intro K _ _ _ Z _ _ _ _ _ w A B _ _ _ a ha _
  unfold lix
  rw [lidx_of_le _ (le_sup_right : B ≤ sc a A ⊔ B),
    lidx_of_le _ (inf_le_left : A ⊓ sc a⁻¹ B ≤ A), localization_sup_eq_localization_dnN, localization_sc _ ha, localization_inf,
    localization_sc _ (inv_ne_zero ha)]
  set A' := localization₂ w.asIdeal A
  set B' := localization₂ w.asIdeal B
  have h1 : qlen (sc a A' ⊔ B') B' = qlen (sc a A') B' :=
    le_antisymm (qlen_le_of_sup le_sup_left (sup_le_sup_left (le_inf le_sup_right le_rfl) _))
      (qlen_mono_left le_sup_left _)
  have h2 : qlen (sc a A') B' = qlen A' (sc a⁻¹ B') := by
    conv_lhs => rw [← sc_sc_inv ha B']
    rw [sc_eq_map a ha, sc_eq_map a ha, qlen_map]
  have h3 : qlen A' (A' ⊓ sc a⁻¹ B') = qlen A' (sc a⁻¹ B') :=
    qlen_congr A' (fun x hx => ⟨fun h => h.2, fun h => ⟨hx, h⟩⟩)
  rw [h1, h2, h3]
end Formalism.EigenvalueLevelCeiling
