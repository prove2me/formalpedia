-- Prove2me | solution 1 for ReciprocityTheory.DiscreteGroups.LocalClassField.isInv_invUr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T06:40:10.411197+00:00
-- url     : https://prove2.me/submissions/5257ffcb-f5e9-4eae-b666-bb62d7b75eb9

import Mathlib
import Definitions.hex_ad.hex_83.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ExistsIntEKMulVbar
import Definitions.hex_29.hex_fb.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_GalBasic
import Definitions.hex_34.hex_e6.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ExistsDvdQKPowSubOne
import Definitions.hex_c7.hex_ab.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_HSubsingletonOfUniquelyDivisible
import Definitions.hex_7e.hex_72.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_UnitsCT
import Definitions.hex_cd.hex_a9.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_BrUnrA
import Definitions.hex_cb.hex_4d.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_InflationH2InjectiveOfSameRamification
import Theorems.hex_ac.hex_41.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_exists_isInv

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
variable {p K}
namespace ReciprocityTheory.DiscreteGroups.LocalClassField
theorem _root_.solution (hK : FiniteDimensional ℚ_[p] K) : IsInv p K (invUr p K) := by
  obtain ⟨f, hf⟩ := exists_isInv hK
  have h : ∃ f, IsInv p K f := ⟨_, hf⟩
  unfold invUr
  rw [dif_pos h]
  exact h.choose_spec
end ReciprocityTheory.DiscreteGroups.LocalClassField
