-- Prove2me | solution 1 for ReciprocityTheory.DiscreteGroups.LocalClassField.finiteIndex_normGrp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T23:54:19.789107+00:00
-- url     : https://prove2.me/submissions/eacbafdc-2cff-4c4e-8d7f-dff8437a1435

import Mathlib
import Definitions.hex_f8.hex_1b.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecDefs
import Definitions.hex_29.hex_fb.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_GalBasic
import Definitions.hex_81.hex_60.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_NormOpenA
import Definitions.hex_ec.hex_dc.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_NormOpenB
import Definitions.hex_81.hex_ee.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_NormOpen
import Theorems.hex_57.hex_05.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_pow_degLK_mem_normGrp
import Theorems.hex_4b.hex_1f.Thm_P2M_ReciprocityTheory_DiscreteGroups_LocalClassField_finiteIndex_range_pow__b421cc9a338e
import Theorems.hex_b5.hex_a7.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_degLK_pos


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
theorem _root_.solution (hK : FiniteDimensional ℚ_[p] K) (hL : FiniteDimensional ℚ_[p] L) (h : K ≤ L) :
    (normGrp p K L).FiniteIndex := by
  have := finiteIndex_range_pow' hK (degLK_pos (K := K) hL)
  exact Subgroup.finiteIndex_of_le (H := (powMonoidHom (degLK p K L) : Kˣ →* Kˣ).range)
    (by rintro _ ⟨x, rfl⟩; exact pow_degLK_mem_normGrp h x)
end ReciprocityTheory.DiscreteGroups.LocalClassField
