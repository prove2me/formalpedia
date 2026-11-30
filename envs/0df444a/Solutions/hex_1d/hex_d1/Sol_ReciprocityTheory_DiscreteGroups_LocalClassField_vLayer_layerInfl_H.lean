-- Prove2me | solution 1 for ReciprocityTheory.DiscreteGroups.LocalClassField.vLayer_layerInfl_H
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:16:17.509775+00:00
-- url     : https://prove2.me/submissions/3249006f-c08b-438a-9a03-a64f723d72a6

import Mathlib
import Definitions.hex_ad.hex_83.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ExistsIntEKMulVbar
import Definitions.hex_29.hex_fb.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_GalBasic
import Definitions.hex_34.hex_e6.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ExistsDvdQKPowSubOne
import Definitions.hex_c7.hex_ab.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_HSubsingletonOfUniquelyDivisible
import Definitions.hex_7e.hex_72.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_UnitsCT
import Definitions.hex_cd.hex_a9.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_BrUnrA
import Definitions.hex_cb.hex_4d.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_InflationH2InjectiveOfSameRamification
import Theorems.hex_e5.hex_ee.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_vLayerMap_layerInfl
import Theorems.hex_ab.hex_b1.Thm_ReciprocityTheory_Coh_Cx_Hom_H_cls
import Theorems.hex_a7.hex_90.Thm_ReciprocityTheory_Coh_Cx_cls_congr
import Theorems.hex_7d.hex_39.Thm_ReciprocityTheory_Coh_Cx_exists_cls
import Theorems.hex_93.hex_ce.Thm_ReciprocityTheory_Coh_LongExactSequenceMaps_H_cls
import Theorems.hex_9f.hex_ec.Thm_ReciprocityTheory_Coh_LongExactSequenceMaps_cls_congr
import Theorems.hex_35.hex_2b.Thm_ReciprocityTheory_Coh_ProjectiveLinePlaces_H_cls
import Theorems.hex_01.hex_e2.Thm_ReciprocityTheory_Coh_ProjectiveLinePlaces_cls_congr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.H_cls



set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.DiscreteGroups ReciprocityTheory.DiscreteGroups.LocalClassField
open _root_.Neutral.B1 ReciprocityTheory.Coh Function
variable (p : ℕ) [Fact p.Prime] (K L : IntermediateField ℚ_[p] (PadicAlgCl p))
variable {p K}
namespace ReciprocityTheory.DiscreteGroups.LocalClassField
theorem _root_.solution {L L' : IntermediateField ℚ_[p] (PadicAlgCl p)} (hL : K ≤ L) (h : L ≤ L')
    [(subG p K L).Normal] [(subG p K L').Normal] (he : eK p L' = eK p L) (i : ℕ) (c : (layer p K L).H i) :
    (vLayer p K L').hom.H i ((layerInfl (K := K) h).hom.H i c) =
      (trivInfl (layerInfl (K := K) h).φ (layerInfl (K := K) h).φ_cont ℤ).hom.H i
        ((vLayer p K L).hom.H i c) := by
  obtain ⟨x, hx, rfl⟩ := Cx.exists_cls c
  rw [Cx.Hom.H_cls, Cx.Hom.H_cls, Cx.Hom.H_cls, Cx.Hom.H_cls]
  apply Cx.cls_congr
  apply Subtype.ext
  funext g
  exact vLayerMap_layerInfl hL h he _
end ReciprocityTheory.DiscreteGroups.LocalClassField
