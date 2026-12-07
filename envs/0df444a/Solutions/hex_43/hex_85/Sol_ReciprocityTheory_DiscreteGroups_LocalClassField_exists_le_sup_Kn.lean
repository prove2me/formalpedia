-- Prove2me | solution 1 for ReciprocityTheory.DiscreteGroups.LocalClassField.exists_le_sup_Kn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T22:43:59.885378+00:00
-- url     : https://prove2.me/submissions/451a8c00-9619-452f-b075-5ba2f1a84441

import Mathlib
import Definitions.hex_dc.hex_0e.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecPairDefs
import Definitions.hex_07.hex_57.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_PairKEqZeroOfMemNormGrp
import Definitions.hex_ba.hex_d3.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_Existence
import Definitions.hex_02.hex_a8.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_GabLim
import Definitions.hex_81.hex_ee.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_NormOpen
import Definitions.hex_34.hex_e6.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ExistsDvdQKPowSubOne
import Definitions.hex_9d.hex_29.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecArtin
import Theorems.hex_10.hex_34.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_dvd_vK_of_mem_normGrp_Kn
import Theorems.hex_16.hex_1f.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_IsAbLK_sup
import Theorems.hex_b5.hex_a7.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_degLK_pos
import Theorems.hex_b1.hex_5c.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_existence
import Theorems.hex_34.hex_3e.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_finiteIndex_normGrp
import Theorems.hex_23.hex_5a.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_isAbLK_Kn
import Theorems.hex_c7.hex_57.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_normGrp_le_iff
import Theorems.hex_e7.hex_14.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_normGrp_sup
import Theorems.hex_57.hex_05.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_pow_degLK_mem_normGrp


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
namespace ReciprocityTheory.DiscreteGroups.LocalClassField
theorem _root_.solution (hK : FiniteDimensional ℚ_[p] K) (hL : IsAbLK p K L) (π : Kˣ) (hπ : vK p K π = 1) :
    ∃ (L' : IntermediateField ℚ_[p] (PadicAlgCl p)) (n : ℕ), IsAbLK p K L' ∧ 0 < n ∧ π ∈ normGrp p K L' ∧
      L ≤ L' ⊔ Kn p K n := by
  let φ : Kˣ →* Kˣ := MonoidHom.mk' (fun x => x * (π ^ vK p K x)⁻¹) fun x y => by
    rw [vK_mul, zpow_add, mul_inv, mul_mul_mul_comm]
  have hfi : (normGrp p K L).FiniteIndex := finiteIndex_normGrp hK hL.fin hL.le
  obtain ⟨L', hL', hN⟩ := existence hK ((normGrp p K L).comap φ)
    ⟨by rw [Subgroup.index_comap]
        exact ne_zero_of_dvd_ne_zero hfi.index_ne_zero (Subgroup.relIndex_dvd_index_of_normal _ _)⟩
  have hn : 0 < degLK p K L := degLK_pos hL.fin
  refine ⟨L', degLK p K L, hL', hn, ?_, ?_⟩
  · rw [hN, Subgroup.mem_comap]
    show π * (π ^ vK p K π)⁻¹ ∈ normGrp p K L
    rw [hπ, zpow_one, mul_inv_cancel]
    exact one_mem _
  · rw [← normGrp_le_iff hK hL (hL'.sup (isAbLK_Kn hK hn)), normGrp_sup hK hL' (isAbLK_Kn hK hn), hN]
    rintro x ⟨hx1, hx2⟩
    obtain ⟨k, hk⟩ := dvd_vK_of_mem_normGrp_Kn hK hn x hx2
    have h1 : x * (π ^ vK p K x)⁻¹ ∈ normGrp p K L := hx1
    have h2 : π ^ vK p K x ∈ normGrp p K L := by
      rw [hk, zpow_mul, zpow_natCast]
      exact zpow_mem (pow_degLK_mem_normGrp hL.le π) k
    have h3 := mul_mem h1 h2
    rwa [inv_mul_cancel_right] at h3
end ReciprocityTheory.DiscreteGroups.LocalClassField
