-- Prove2me | solution 1 for Formalism.L2.S.S7.ZsCovInf.map_conj_muG
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T19:59:22.834532+00:00
-- url     : https://prove2.me/submissions/2971714c-8889-4726-a663-86b7100fbf38

import Definitions.hex_36.hex_24.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_MeasLev
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_19.hex_44.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirVolumeRatios_VolumeClassRepresentatives_ZsCovInf
import Theorems.hex_be.hex_ec.Thm_Formalism_IndefR_Eqv_uJ_rightInv
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_fb.hex_fe.Thm_Reformulated_AutPerF_AcrisZero_map_map
import Theorems.hex_80.hex_66.Thm_Reformulated_AutPerF_Acris_map_map
import Theorems.hex_05.hex_9b.Thm_Reformulated_AutPerF_AinfInv_map_map
import Theorems.hex_8e.hex_96.Thm_Reformulated_AutPerF_Ainf_map_map
import Theorems.hex_0e.hex_c4.Thm_Reformulated_AutPerF_BcrisPlus_map_map
import Theorems.hex_79.hex_f6.Thm_Reformulated_AutPerF_Bcris_map_map
import Theorems.hex_fb.hex_8f.Thm_Reformulated_AutPerF_BdR_map_map
import Theorems.hex_93.hex_55.Thm_Reformulated_AutPerF_Bst_map_map
import Theorems.hex_3c.hex_9b.Thm_Reformulated_AutPerF_PFlat_map_map
import Theorems.hex_82.hex_bd.Thm_Reformulated_AutPerF_Tilt_map_map
import Theorems.hex_d8.hex_d6.Thm_Reformulated_AutPerF_tateModule_map_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Matrix Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta
open Formalism Formalism.L2 Formalism.L2.S Formalism.L2.S.S7 Formalism.L2.S.S7.ZsCovInf
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {n : ℕ} (ε : Fin n → Bool)
namespace Formalism.L2.S.S7.ZsCovInf
theorem _root_.solution (c : Formalism.REAL.UJ ε) : (Formalism.REAL.muG ε).map (fun g => c * g * c⁻¹) = Formalism.REAL.muG ε := by
  have : (Formalism.REAL.muG ε).IsMulRightInvariant := Formalism.IndefR.Eqv.uJ_rightInv ε _ inferInstance
  have h1 : (fun g : Formalism.REAL.UJ ε => c * g * c⁻¹) = (fun g => g * c⁻¹) ∘ (fun g => c * g) := rfl
  have hm1 : Measurable (fun g : Formalism.REAL.UJ ε => c * g) := measurable_const_mul c
  have hm2 : Measurable (fun g : Formalism.REAL.UJ ε => g * c⁻¹) := measurable_mul_const c⁻¹
  rw [h1, ← Measure.map_map hm2 hm1, map_mul_left_eq_self, map_mul_right_eq_self]
end Formalism.L2.S.S7.ZsCovInf
