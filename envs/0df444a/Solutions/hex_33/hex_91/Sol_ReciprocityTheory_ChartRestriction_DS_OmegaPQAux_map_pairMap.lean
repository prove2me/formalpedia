-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.OmegaPQAux.map_pairMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T15:04:35.799922+00:00
-- url     : https://prove2.me/submissions/e63a852d-6e6c-4fd7-b0d5-7f7310b62ec1

import Definitions.hex_40.hex_6c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_DensOn
import Definitions.hex_81.hex_8d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_OmegaPQA
import Theorems.hex_a3.hex_48.Thm_ReciprocityTheory_ChartRestriction_DS_OmegaPQAux_mp_Fmap
import Theorems.hex_35.hex_94.Thm_ReciprocityTheory_ChartRestriction_DS_OmegaPQAux_det_Gl
import Theorems.hex_5a.hex_5a.Thm_ReciprocityTheory_ChartRestriction_DS_OmegaPQAux_mp_Amap
import Theorems.hex_d4.hex_00.Thm_ReciprocityTheory_ChartRestriction_DS_OmegaPQAux_pairMap_eq
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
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
open Finset Matrix MeasureTheory
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.OmegaPQAux
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7
variable {n : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS.OmegaPQAux
theorem _root_.solution (ε : Fin n → Bool) :
    Measure.map (pairMap ε) volume = ENNReal.ofReal ((4 : ℝ) ^ (n * (n - 1) / 2))⁻¹ • volume := by
  have hdet : LinearMap.det (Gl ε) ≠ 0 := by
    rw [det_Gl]
    positivity
  have hF := mp_Fmap ε
  have hA := mp_Amap ε
  have hGm : Measurable (Gl ε) := (Gl ε).continuous_of_finiteDimensional.measurable
  haveI i1 : (volume : Measure (Fin n → ℂ)).IsAddHaarMeasure := inferInstance
  haveI i2 : (volume : Measure (Fin 2 → ℂ)).IsAddHaarMeasure := inferInstance
  haveI i3 : (volume : Measure (Qp ε → Fin 2 → ℂ)).IsAddHaarMeasure :=
    Measure.pi.isAddHaarMeasure (fun _ : Qp ε => (volume : Measure (Fin 2 → ℂ)))
  haveI i4 : (volume : Measure (XC ε)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure (Fin n → ℂ))
      (volume : Measure (Qp ε → Fin 2 → ℂ))
  rw [pairMap_eq, ← Measure.map_map hA.measurable (hGm.comp hF.measurable),
    ← Measure.map_map hGm hF.measurable, hF.map_eq,
    Measure.map_linearMap_addHaar_eq_smul_addHaar _ hdet, Measure.map_smul, hA.map_eq, det_Gl]
  congr 2
  exact abs_of_pos (by positivity)
end ReciprocityTheory.ChartRestriction.DS.OmegaPQAux
