-- Prove2me | solution 1 for ReciprocityTheory.DiscreteGroups.LocalClassField.eK_Kn_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T15:36:42.679341+00:00
-- url     : https://prove2.me/submissions/ef5354f0-b942-4243-8e2b-fc7160bfbfc6

import Mathlib
import Definitions.hex_ad.hex_83.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ExistsIntEKMulVbar
import Definitions.hex_29.hex_fb.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_GalBasic
import Definitions.hex_34.hex_e6.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ExistsDvdQKPowSubOne
import Definitions.hex_c7.hex_ab.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_HSubsingletonOfUniquelyDivisible
import Definitions.hex_7e.hex_72.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_UnitsCT
import Definitions.hex_cd.hex_a9.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_BrUnrA
import Definitions.hex_cb.hex_4d.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_InflationH2InjectiveOfSameRamification
import Theorems.hex_c1.hex_67.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_eK_Kn
import Theorems.hex_cd.hex_42.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_eK_pos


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
theorem _root_.solution (hK : FiniteDimensional ℚ_[p] K) {n : ℕ} (hn : 0 < n) : 0 < eK p (Kn p K n) := by
  rw [eK_Kn p hK hn]; exact eK_pos p K hK
end ReciprocityTheory.DiscreteGroups.LocalClassField
