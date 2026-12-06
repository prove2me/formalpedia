-- Prove2me | solution 1 for ReciprocityTheory.DiscreteGroups.LocalClassField.pairK_unit_unr
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:58:45.996403+00:00
-- url     : https://prove2.me/submissions/0bda0a7d-3d14-4af6-9c1a-03517198aa6d

import Mathlib
import Definitions.hex_dc.hex_0e.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecPairDefs
import Definitions.hex_65.hex_06.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecPair
import Definitions.hex_cb.hex_4d.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_InflationH2InjectiveOfSameRamification
import Definitions.hex_34.hex_e6.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ExistsDvdQKPowSubOne
import Definitions.hex_a6.hex_6f.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecUnr
import Theorems.hex_61.hex_95.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_exists_ur_cocycle
import Theorems.hex_44.hex_15.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_le_Kur
import Theorems.hex_13.hex_45.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_urOfK_val
import Theorems.hex_9a.hex_2c.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_vLayerMap_spec
import Theorems.hex_58.hex_df.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_valuation_unramified_closure_h2_bijective
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
namespace ReciprocityTheory.Coh
open Cx Function
universe u
namespace LongExactSequenceMaps
variable {R : Type u} [CommRing R] {A B C : Cx R}
end LongExactSequenceMaps
end ReciprocityTheory.Coh
end
section
namespace ReciprocityTheory.DiscreteGroups.LocalClassField
open _root_.Neutral.B1 ReciprocityTheory.Coh
noncomputable section
variable (p : ℕ) [Fact p.Prime] (K L : IntermediateField ℚ_[p] (PadicAlgCl p))
end
end ReciprocityTheory.DiscreteGroups.LocalClassField
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.DiscreteGroups ReciprocityTheory.DiscreteGroups.LocalClassField
open _root_.Neutral.B1 ReciprocityTheory.Coh Function
variable (p : ℕ) [Fact p.Prime] (K L : IntermediateField ℚ_[p] (PadicAlgCl p))
variable {p K L}
theorem solution (hK : FiniteDimensional ℚ_[p] K) (a : Kˣ) (ha : a ∈ UK p K) (χ : charGrp (GK p K))
    (hχ : TrivOn p K (MaximalUnramifiedExtension p K) χ) : pairK p K a χ = 0 := by
  obtain ⟨t, m, z, hz, -, -, -, hzm, h⟩ := exists_ur_cocycle a χ hχ
  have hv : vLayerMap p K (MaximalUnramifiedExtension p K) (urOfK p K a) = 0 := by
    apply Int.cast_injective (α := ℝ)
    rw [vLayerMap_spec p le_Kur, urOfK_val, vbar_apply]
    have ha' : ‖((a : K) : PadicAlgCl p)‖ = 1 := ha
    show (eK p (MaximalUnramifiedExtension p K) : ℝ) * - Real.logb p ‖((a : K) : PadicAlgCl p)‖ = _
    rw [ha']
    simp
  have hf0 : (vLayer p K (MaximalUnramifiedExtension p K)).hom.f 2 z = 0 := by
    apply Subtype.ext
    funext g
    show vLayerMap p K (MaximalUnramifiedExtension p K) (z.1 fun i => g i) = 0
    rw [hzm, map_zsmul, hv, smul_zero]
  have hc : (urT p K).coch.cls 2 z hz = 0 := by
    apply (valuation_unramified_closure_h2_bijective hK).1
    rw [map_zero]
    show (trivRep (GalLK p K (MaximalUnramifiedExtension p K)) ℤ).coch.cls 2 ((vLayer p K (MaximalUnramifiedExtension p K)).hom.f 2 z) _ = 0
    refine (LongExactSequenceMaps.cls_eq_zero _ 2 _ _).2 ?_
    rw [hf0]
    exact Submodule.zero_mem _
  unfold pairK
  rw [h, hc, map_zero, map_zero]
