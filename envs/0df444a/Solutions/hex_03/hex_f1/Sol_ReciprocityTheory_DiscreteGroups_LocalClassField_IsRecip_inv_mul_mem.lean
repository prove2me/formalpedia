-- Prove2me | solution 1 for ReciprocityTheory.DiscreteGroups.LocalClassField.IsRecip.inv_mul_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:56:10.588598+00:00
-- url     : https://prove2.me/submissions/7f2e5098-9cff-467a-b0e2-380589ca45ef

import Mathlib
import Definitions.hex_dc.hex_0e.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecPairDefs
import Definitions.hex_07.hex_57.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_PairKEqZeroOfMemNormGrp
import Definitions.hex_ba.hex_d3.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_Existence
import Definitions.hex_02.hex_a8.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_GabLim
import Definitions.hex_81.hex_ee.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_NormOpen
import Definitions.hex_34.hex_e6.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ExistsDvdQKPowSubOne
import Definitions.hex_9d.hex_29.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecArtin
import Theorems.hex_20.hex_e4.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_IsInv_unique
import Theorems.hex_0d.hex_6d.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_IsPairClass_unique
import Theorems.hex_e7.hex_7c.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_IsRecip_mem_subG_iff
import Theorems.hex_fc.hex_73.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_IsRecip_unique
import Theorems.hex_a9.hex_5d.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_exists_isRecip
import Theorems.hex_5f.hex_f9.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_mem_subG_iff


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
namespace IsRecip
theorem _root_.solution (hK : FiniteDimensional ℚ_[p] K) (hL : IsAbLK p K L) {a b : Kˣ} {g g' : GK p K}
    (h : IsRecip p K L a g) (h' : IsRecip p K L b g') : g⁻¹ * g' ∈ subG p K L ↔ a⁻¹ * b ∈ normGrp p K L := by
  obtain ⟨k, hk⟩ := exists_isRecip hL (a⁻¹ * b)
  have h1 : IsRecip p K L b (g * k) := by
    have := h.mul hk
    rwa [mul_inv_cancel_left] at this
  have h2 : (g * k)⁻¹ * g' ∈ subG p K L := IsRecip.unique hL h1 h'
  rw [← hk.mem_subG_iff hK hL]
  have h3 : g⁻¹ * g' = k * ((g * k)⁻¹ * g') := by group
  rw [h3]
  exact Subgroup.mul_mem_cancel_right _ h2
end IsRecip
end ReciprocityTheory.DiscreteGroups.LocalClassField
