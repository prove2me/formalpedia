-- Prove2me | solution 1 for ReciprocityTheory.DiscreteGroups.LocalClassField.dvd_vK_of_mem_normGrp_Kn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:56:13.229158+00:00
-- url     : https://prove2.me/submissions/ac0a12c1-0094-4e82-8f25-ff7a729aaf8a

import Mathlib
import Definitions.hex_dc.hex_0e.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecPairDefs
import Definitions.hex_07.hex_57.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_PairKEqZeroOfMemNormGrp
import Definitions.hex_ba.hex_d3.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_Existence
import Definitions.hex_02.hex_a8.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_GabLim
import Definitions.hex_81.hex_ee.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_NormOpen
import Definitions.hex_34.hex_e6.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ExistsDvdQKPowSubOne
import Definitions.hex_9d.hex_29.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecArtin
import Theorems.hex_0a.hex_19.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_isRecip_Kn_zpow
import Theorems.hex_a3.hex_9b.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_IsAbLK_normal
import Theorems.hex_e7.hex_7c.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_IsRecip_mem_subG_iff
import Theorems.hex_23.hex_5a.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_isAbLK_Kn
import Theorems.hex_5f.hex_f9.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_mem_subG_iff
import Theorems.hex_7e.hex_c0.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_orderOf_frobLK_Kn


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
theorem _root_.solution (hK : FiniteDimensional ℚ_[p] K) {n : ℕ} (hn : 0 < n) (a : Kˣ)
    (ha : a ∈ normGrp p K (Kn p K n)) : (n : ℤ) ∣ vK p K a := by
  have hab := isAbLK_Kn hK hn
  have := hab.normal
  have h1 : frobK p K ^ vK p K a ∈ subG p K (Kn p K n) := ((isRecip_Kn_zpow hK hn a).mem_subG_iff hK hab).2 ha
  have h2 : frobLK p K (Kn p K n) ^ vK p K a = 1 := (QuotientGroup.eq_one_iff _).2 h1
  rw [← orderOf_frobLK_Kn hK hn]
  exact orderOf_dvd_iff_zpow_eq_one.2 h2
end ReciprocityTheory.DiscreteGroups.LocalClassField
