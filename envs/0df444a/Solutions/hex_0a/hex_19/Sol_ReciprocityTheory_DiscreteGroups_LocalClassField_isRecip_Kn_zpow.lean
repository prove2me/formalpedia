-- Prove2me | solution 1 for ReciprocityTheory.DiscreteGroups.LocalClassField.isRecip_Kn_zpow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:43:47.988676+00:00
-- url     : https://prove2.me/submissions/52419240-4a86-4540-a8c1-b10c0a026bf0

import Mathlib
import Definitions.hex_dc.hex_0e.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecPairDefs
import Definitions.hex_07.hex_57.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_PairKEqZeroOfMemNormGrp
import Definitions.hex_ba.hex_d3.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_Existence
import Definitions.hex_02.hex_a8.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_GabLim
import Definitions.hex_81.hex_ee.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_NormOpen
import Definitions.hex_34.hex_e6.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ExistsDvdQKPowSubOne
import Definitions.hex_9d.hex_29.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecArtin
import Theorems.hex_b5.hex_b8.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_IsAbLK_of_le
import Theorems.hex_d3.hex_a0.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_IsRecip_of_le
import Theorems.hex_46.hex_0b.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_Kn_le_Kur
import Theorems.hex_c5.hex_1f.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_TrivOn_of_le
import Theorems.hex_49.hex_0c.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_pairK_unr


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
theorem _root_.solution (hK : FiniteDimensional ℚ_[p] K) {n : ℕ} (hn : 0 < n) (a : Kˣ) :
    IsRecip p K (Kn p K n) a (frobK p K ^ vK p K a) := by
  intro χ hχ
  rw [pairK_unr hK a χ (hχ.of_le (Kn_le_Kur hn)), ofMul_zpow, map_zsmul]
end ReciprocityTheory.DiscreteGroups.LocalClassField
